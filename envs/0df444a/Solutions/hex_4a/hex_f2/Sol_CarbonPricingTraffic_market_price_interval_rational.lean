-- Prove2me | solution 1 for CarbonPricingTraffic.market_price_interval_rational
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:52:15.630533+00:00
-- url     : https://prove2.me/submissions/48bfcdc8-e6e2-49a4-adea-1ec415b88e6d

import Mathlib
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly
import Definitions.hex_09.hex_ca.Def_CarbonPricingTraffic_Computation
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_42.hex_3a.Thm_PLCMarkets_Rationality_LP_exists_rat_point_bitSize
import Theorems.hex_cc.hex_48.Thm_CarbonPricingTraffic_lemma_5_3
import Theorems.hex_3d.hex_15.Thm_CarbonPricingTraffic_minimal_price_rational
import Theorems.hex_6f.hex_33.Thm_CarbonPricingTraffic_lemma_5_6


namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

/-- linear functionals are continuous -/
lemma continuous_lin {N : Inst} (c : N.Flow) : Continuous fun x : N.Flow => ∑ ip, c ip * x ip :=
  continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)

/-- a pairing of converging sequences converges -/
lemma tendsto_pair {κ : Type} [Fintype κ] {c x : ℕ → κ → ℝ} {c₀ x₀ : κ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => ∑ ip, c n ip * x n ip) Filter.atTop (nhds (∑ ip, c₀ ip * x₀ ip)) :=
  tendsto_finsetSum _ fun ip _ =>
    ((continuous_apply ip).tendsto _ |>.comp hc).mul ((continuous_apply ip).tendsto _ |>.comp hx)

/-- composition with a function continuous on `F` -/
lemma tendsto_on {N : Inst} {f : N.Flow → N.Flow} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

end CarbonPricingTraffic.Aux
namespace CarbonPricingTraffic.L51

open PANetwork

variable (N : PANetwork)

theorem walkNodes_eq (v : Fin N.nV) (l : List (Fin N.nE)) : N.walkNodes v l = v :: l.map N.head := by
  induction l generalizing v with
  | nil => rfl
  | cons e l ih => simp [PANetwork.walkNodes, ih]

theorem isWalk_append (l1 l2 : List (Fin N.nE)) (v w : Fin N.nV) :
    N.IsWalk v (l1 ++ l2) w ↔ ∃ u, N.IsWalk v l1 u ∧ N.IsWalk u l2 w := by
  induction l1 generalizing v with
  | nil => simp [PANetwork.IsWalk]
  | cons e l ih =>
    simp only [List.cons_append, PANetwork.IsWalk, ih]
    constructor
    · rintro ⟨h1, u, h2, h3⟩; exact ⟨u, ⟨h1, h2⟩, h3⟩
    · rintro ⟨u, ⟨h1, h2⟩, h3⟩; exact ⟨h1, u, h2, h3⟩

theorem walkNodes_append (v : Fin N.nV) (l1 l2 : List (Fin N.nE)) :
    N.walkNodes v (l1 ++ l2) = N.walkNodes v l1 ++ l2.map N.head := by
  simp [walkNodes_eq]

theorem tail_mem_walkNodes {u w : Fin N.nV} {l : List (Fin N.nE)} (hw : N.IsWalk u l w)
    {e : Fin N.nE} (he : e ∈ l) : N.tail e ∈ N.walkNodes u l := by
  induction l generalizing u with
  | nil => simp at he
  | cons f l ih =>
    obtain ⟨h1, h2⟩ := hw
    rcases List.mem_cons.1 he with rfl | he
    · simp [PANetwork.walkNodes, h1]
    · simp only [PANetwork.walkNodes, List.mem_cons]; exact Or.inr (ih h2 he)

theorem split_at_node {a b u : Fin N.nV} {l : List (Fin N.nE)} (hw : N.IsWalk a l b)
    (hu : u ∈ N.walkNodes a l) :
    ∃ l1 l2, l = l1 ++ l2 ∧ N.IsWalk u l2 b ∧ ∃ L1, N.walkNodes a l = L1 ++ N.walkNodes u l2 := by
  induction l generalizing a with
  | nil =>
    simp only [PANetwork.walkNodes, List.mem_singleton] at hu
    subst hu; exact ⟨[], [], rfl, hw, [], rfl⟩
  | cons e l ih =>
    by_cases hua : u = a
    · subst hua; exact ⟨[], e :: l, rfl, hw, [], rfl⟩
    · obtain ⟨h1, h2⟩ := hw
      simp only [PANetwork.walkNodes, List.mem_cons, hua, false_or] at hu
      obtain ⟨l1, l2, rfl, hw2, L1, hL⟩ := ih h2 hu
      exact ⟨e :: l1, l2, rfl, hw2, a :: L1, by simp [PANetwork.walkNodes, hL]⟩

theorem nodup_of_walkNodes {v : Fin N.nV} {l : List (Fin N.nE)} (h : (N.walkNodes v l).Nodup) :
    l.Nodup := by
  rw [walkNodes_eq] at h
  exact (List.nodup_cons.1 h).2.of_map _

/-- Every walk contains (as a sublist) a simple path between the same nodes. -/
theorem shortcut : ∀ (l : List (Fin N.nE)) (v w : Fin N.nV), N.IsWalk v l w →
    ∃ q : N.SPathBetween v w, q.1.Sublist l := by
  intro l
  induction l with
  | nil =>
    intro v w hw
    exact ⟨⟨[], List.nodup_nil, hw, by simp [PANetwork.walkNodes]⟩, List.Sublist.refl _⟩
  | cons e l ih =>
    intro v w hw
    obtain ⟨h1, h2⟩ := hw
    obtain ⟨⟨q, hqn, hqw, hqv⟩, hsub⟩ := ih _ _ h2
    by_cases hv : v ∈ N.walkNodes (N.head e) q
    · obtain ⟨l1, l2, rfl, hw2, L1, hL⟩ := split_at_node N hqw hv
      refine ⟨⟨l2, hqn.sublist (List.sublist_append_right _ _), hw2, ?_⟩, ?_⟩
      · rw [hL] at hqv; exact hqv.of_append_right
      · exact ((List.sublist_append_right _ _).trans hsub).trans (List.sublist_cons_self _ _)
    · refine ⟨⟨e :: q, ?_, ⟨h1, hqw⟩, ?_⟩, hsub.cons_cons e⟩
      · refine List.nodup_cons.2 ⟨fun he => hv ?_, hqn⟩
        rw [← h1]; exact tail_mem_walkNodes N hqw he
      · simp only [PANetwork.walkNodes]; exact List.nodup_cons.2 ⟨hv, hqv⟩

/-- Telescoping along a walk. -/
theorem telescope (π : Fin N.nV → ℝ) : ∀ (l : List (Fin N.nE)) (a b : Fin N.nV), N.IsWalk a l b →
    (l.map fun e => π (N.head e) - π (N.tail e)).sum = π b - π a := by
  intro l
  induction l with
  | nil => intro a b h; simp only [PANetwork.IsWalk] at h; subst h; simp
  | cons e l ih =>
    intro a b h
    obtain ⟨h1, h2⟩ := h
    simp only [List.map_cons, List.sum_cons, ih _ _ h2, h1]; ring

end CarbonPricingTraffic.L51
namespace CarbonPricingTraffic.L51

open PANetwork

variable {N : PANetwork}

theorem sum_map_le_sum_map {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sublist_sum_le {α : Type} {l1 l2 : List α} (hs : l1.Sublist l2) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : (l1.map f).sum ≤ (l2.map f).sum := by
  induction hs with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith [hf a]
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith

theorem pricedCost_eq (hN : N.WellFormed) (t : ℝ) (x : N.PFlow) (ip : (N.toInst hN).Path) :
    Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x ip =
      (ip.2.1.map fun e => N.edgeCost e t (N.load x e)).sum := by
  simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton,
    PANetwork.tau, PANetwork.pathExt, PANetwork.edgeCost]
  rw [List.sum_map_add, List.sum_map_mul_right, mul_comm]

theorem ceFlow_nonneg (hN : N.WellFormed) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)
    (i : Fin N.nI) (e : Fin N.nE) : 0 ≤ N.ceFlow x (i, e) :=
  Finset.sum_nonneg fun p _ => by split_ifs; exacts [hx.1 _, le_refl _]

theorem ceFlow_pos_of_used (hN : N.WellFormed) {x : N.PFlow} (hx : x ∈ (N.toInst hN).feasible)
    {i : Fin N.nI} {p : N.SPath i} (hp : 0 < x ⟨i, p⟩) {e : Fin N.nE} (he : e ∈ p.1) :
    0 < N.ceFlow x (i, e) := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun q : N.SPath i =>
    if e ∈ q.1 then x ⟨i, q⟩ else 0) (fun q _ => by
      split_ifs; exacts [hx.1 _, le_refl _]) (Finset.mem_univ p))
  simp [he, hp]

theorem used_of_ceFlow_pos {x : N.PFlow} {i : Fin N.nI} {e : Fin N.nE}
    (h : 0 < N.ceFlow x (i, e)) : ∃ p : N.SPath i, e ∈ p.1 ∧ 0 < x ⟨i, p⟩ := by
  by_contra hne
  push Not at hne
  have : N.ceFlow x (i, e) ≤ 0 := Finset.sum_nonpos fun p _ => by
    split_ifs with he; exacts [hne p he, le_refl _]
  linarith

end CarbonPricingTraffic.L51

namespace CarbonPricingTraffic.L53

open PANetwork

variable {N : PANetwork}

/-- The active part at load `z`, characterised by the breakpoints around `z`. -/
theorem piece_eq (hN : N.WellFormed) (e : Fin N.nE) (m : Fin (N.K + 1)) (z : ℝ)
    (hlo : ∀ k : Fin N.K, k.val + 1 = m.val → N.bp e k ≤ z)
    (hhi : ∀ k : Fin N.K, k.val = m.val → z < N.bp e k) : N.piece e z = m := by
  classical
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  apply Fin.ext
  simp only [PANetwork.piece]
  have hfil : (Finset.univ.filter fun k : Fin N.K => N.bp e k ≤ z) =
      Finset.univ.filter fun k : Fin N.K => k.val < m.val := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk; by_contra hlt; push Not at hlt
      have hmK : m.val < N.K := lt_of_le_of_lt hlt k.2
      have := hhi ⟨m.val, hmK⟩ rfl
      have hle : N.bp e ⟨m.val, hmK⟩ ≤ N.bp e k := hmono.monotone (Fin.mk_le_mk.2 hlt |>.trans (le_of_eq rfl))
      linarith
    · intro hk
      have hm1 : m.val - 1 < N.K := by omega
      have := hlo ⟨m.val - 1, hm1⟩ (by simp; omega)
      exact (hmono.monotone (show k ≤ ⟨m.val - 1, hm1⟩ from Fin.mk_le_mk.2 (by omega) |>.trans le_rfl)).trans this
  rw [hfil, Fin.card_filter_val_lt]
  exact min_eq_right (by omega)

/-- `piece e z` satisfies the breakpoint bounds. -/
theorem piece_bounds (hN : N.WellFormed) (e : Fin N.nE) (z : ℝ) :
    (∀ k : Fin N.K, k.val + 1 = (N.piece e z).val → N.bp e k ≤ z) ∧
    (∀ k : Fin N.K, k.val = (N.piece e z).val → z < N.bp e k) := by
  classical
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  constructor
  · intro k hk; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun k' : Fin N.K => N.bp e k' ≤ z) ⊆
        Finset.univ.filter fun k' : Fin N.K => k'.val < k.val := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      by_contra hge; push Not at hge
      have := hmono.monotone (Fin.mk_le_mk.2 hge : k ≤ k'); linarith
    have := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    simp only [PANetwork.piece] at hk
    omega
  · intro k hk; by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun k' : Fin N.K => k'.val < k.val + 1) ⊆
        Finset.univ.filter fun k' : Fin N.K => N.bp e k' ≤ z := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      exact (hmono.monotone (Fin.mk_le_mk.2 (by omega) : k' ≤ k)).trans hlt
    have := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt] at this
    simp only [PANetwork.piece] at hk
    have := k.2
    omega

/-- On the closed part `[σ_{e,m}, σ_{e,m+1}]`, the travel time is the affine part `m`
(continuity at the right breakpoint). -/
theorem travelCost_on_part (hN : N.WellFormed) (e : Fin N.nE) (m : Fin (N.K + 1)) (z : ℝ)
    (hz : 0 ≤ z) (hlo : ∀ k : Fin N.K, k.val + 1 = m.val → N.bp e k ≤ z)
    (hhi : ∀ k : Fin N.K, k.val = m.val → z ≤ N.bp e k) :
    N.travelCost e z = N.slope e m * z + N.offset e m := by
  have hmono : StrictMono (N.bp e) := hN.2.2.2.1 e
  by_cases hlt : ∀ k : Fin N.K, k.val = m.val → z < N.bp e k
  · simp only [PANetwork.travelCost, piece_eq hN e m z hlo hlt]
  push Not at hlt
  obtain ⟨k, hkm, hk⟩ := hlt
  have hzs : z = N.bp e k := le_antisymm (hhi k hkm) hk
  -- a left neighbourhood of `σ = z` on which the active part is `m`
  obtain ⟨a, ha0, haz, hpiece⟩ : ∃ a : ℝ, 0 ≤ a ∧ a < z ∧
      ∀ y ∈ Set.Ico a z, N.piece e y = m := by
    by_cases hm0 : m.val = 0
    · refine ⟨0, le_refl _, hzs ▸ hN.2.2.1 e k, fun y hy => piece_eq hN e m y
        (fun k' hk' => by omega) (fun k' hk' => ?_)⟩
      have : k' = k := Fin.ext (by omega)
      subst this; rw [← hzs]; exact hy.2
    · have hm1 : m.val - 1 < N.K := by omega
      refine ⟨N.bp e ⟨m.val - 1, hm1⟩, (hN.2.2.1 e _).le,
        hzs ▸ hmono (Fin.mk_lt_mk.2 (by omega)), fun y hy => piece_eq hN e m y
        (fun k' hk' => ?_) (fun k' hk' => ?_)⟩
      · have : k' = ⟨m.val - 1, hm1⟩ := Fin.ext (by simp; omega)
        subst this; exact hy.1
      · have : k' = k := Fin.ext (by omega)
        subst this; rw [← hzs]; exact hy.2
  have hcont : ContinuousWithinAt (N.travelCost e) (Set.Ico a z) z :=
    ((hN.2.2.2.2.2.2.1 e) z hz).mono (fun y hy => ha0.trans hy.1)
  have hcl : z ∈ closure (Set.Ico a z) := by rw [closure_Ico haz.ne]; exact ⟨haz.le, le_rfl⟩
  have : (nhdsWithin z (Set.Ico a z)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Filter.Tendsto (fun y => N.slope e m * y + N.offset e m) (nhdsWithin z (Set.Ico a z))
      (nhds (N.travelCost e z)) := by
    refine hcont.tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [PANetwork.travelCost, hpiece y hy]
  have h2 : Filter.Tendsto (fun y => N.slope e m * y + N.offset e m) (nhdsWithin z (Set.Ico a z))
      (nhds (N.slope e m * z + N.offset e m)) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousWithinAt.tendsto
  exact tendsto_nhds_unique h1 h2

end CarbonPricingTraffic.L53

namespace CarbonPricingTraffic.L53

open PANetwork

variable (N : PANetwork)

abbrev Sp : Type := N.PFlow × (Fin N.nI → Fin N.nV → ℝ) × ℝ

def xL (ip : Σ i : Fin N.nI, N.SPath i) : Sp N →ₗ[ℝ] ℝ :=
  (LinearMap.proj ip).comp (LinearMap.fst ℝ _ _)

def πL (i : Fin N.nI) (v : Fin N.nV) : Sp N →ₗ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N.nV => ℝ) v).comp
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin N.nI => Fin N.nV → ℝ) i).comp
      ((LinearMap.fst ℝ (Fin N.nI → Fin N.nV → ℝ) ℝ).comp (LinearMap.snd ℝ N.PFlow _)))

def tL : Sp N →ₗ[ℝ] ℝ := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)

noncomputable def loadL (e : Fin N.nE) : Sp N →ₗ[ℝ] ℝ :=
  ∑ ip : (Σ i : Fin N.nI, N.SPath i), (if e ∈ ip.2.1 then (1 : ℝ) else 0) • xL N ip

noncomputable def ceL (i : Fin N.nI) (e : Fin N.nE) : Sp N →ₗ[ℝ] ℝ :=
  ∑ p : N.SPath i, (if e ∈ p.1 then (1 : ℝ) else 0) • xL N ⟨i, p⟩

noncomputable def demL (i : Fin N.nI) : Sp N →ₗ[ℝ] ℝ := ∑ p : N.SPath i, xL N ⟨i, p⟩

noncomputable def tightL (i : Fin N.nI) (e : Fin N.nE) (m : Fin (N.K + 1)) : Sp N →ₗ[ℝ] ℝ :=
  πL N i (N.head e) - πL N i (N.tail e) - N.slope e m • loadL N e - N.ext e • tL N

variable {N}

@[simp] theorem xL_apply (ip) (z : Sp N) : xL N ip z = z.1 ip := rfl
@[simp] theorem πL_apply (i v) (z : Sp N) : πL N i v z = z.2.1 i v := rfl
@[simp] theorem tL_apply (z : Sp N) : tL N z = z.2.2 := rfl

@[simp] theorem loadL_apply (e) (z : Sp N) : loadL N e z = N.load z.1 e := by
  simp only [loadL, LinearMap.sum_apply, LinearMap.smul_apply, xL_apply,
    smul_eq_mul, PANetwork.load, ite_mul, one_mul, zero_mul]

@[simp] theorem ceL_apply (i e) (z : Sp N) : ceL N i e z = N.ceFlow z.1 (i, e) := by
  simp only [ceL, LinearMap.sum_apply, LinearMap.smul_apply, xL_apply,
    smul_eq_mul, PANetwork.ceFlow, ite_mul, one_mul, zero_mul]

@[simp] theorem demL_apply (i) (z : Sp N) : demL N i z = ∑ p : N.SPath i, z.1 ⟨i, p⟩ := by
  simp only [demL, LinearMap.sum_apply, xL_apply]

@[simp] theorem tightL_apply (i e m) (z : Sp N) : tightL N i e m z =
    z.2.1 i (N.head e) - z.2.1 i (N.tail e) - N.slope e m * N.load z.1 e - N.ext e * z.2.2 := by
  simp [tightL]

/-- `±f`. -/
def pm (s : Bool) (f : Sp N →ₗ[ℝ] ℝ) : Sp N →ₗ[ℝ] ℝ := if s then f else -f
def pmr (s : Bool) (r : ℝ) : ℝ := if s then r else -r

theorem pm_iff (f : Sp N →ₗ[ℝ] ℝ) (r : ℝ) (z : Sp N) :
    (∀ s, pm s f z ≤ pmr s r) ↔ f z = r := by
  constructor
  · intro h
    have h1 := h true; have h2 := h false
    simp only [pm, pmr, if_true, Bool.false_eq_true, if_false, LinearMap.neg_apply] at h1 h2
    linarith
  · intro h s; cases s <;> simp [pm, pmr, h]

end CarbonPricingTraffic.L53
namespace CarbonPricingTraffic.L53

open PANetwork

variable {N : PANetwork}

/-- The linear description of `P(S)`, with the cost written via the active part `ℓ_e`. -/
def Lin (hN : N.WellFormed) (S : Finset (Fin N.nI × Fin N.nE)) (ℓ : Fin N.nE → Fin (N.K + 1))
    (z : Sp N) : Prop :=
  (∀ ip, 0 ≤ z.1 ip) ∧ (∀ i, ∑ p : N.SPath i, z.1 ⟨i, p⟩ = N.dem i) ∧ 0 ≤ z.2.2 ∧
  (∀ ie ∈ S, tightL N ie.1 ie.2 (ℓ ie.2) z = N.offset ie.2 (ℓ ie.2)) ∧
  (∀ ie ∉ S, tightL N ie.1 ie.2 (ℓ ie.2) z ≤ N.offset ie.2 (ℓ ie.2)) ∧
  (∀ ie ∉ S, N.ceFlow z.1 ie = 0) ∧
  ∀ e, (∀ k : Fin N.K, k.val + 1 = (ℓ e).val → N.bp e k ≤ N.load z.1 e) ∧
    (∀ k : Fin N.K, k.val = (ℓ e).val → N.load z.1 e ≤ N.bp e k)

theorem load_nonneg {x : N.PFlow} (hx : ∀ ip, 0 ≤ x ip) (e : Fin N.nE) : 0 ≤ N.load x e :=
  Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx _, le_refl _]

theorem mem_statePoly_iff (hN : N.WellFormed) (S : Finset (Fin N.nI × Fin N.nE))
    (ℓ : Fin N.nE → Fin (N.K + 1)) (z : Sp N) : z ∈ N.statePoly hN S ℓ ↔ Lin hN S ℓ z := by
  obtain ⟨x, π, t⟩ := z
  have key : ∀ (hx : ∀ ip, 0 ≤ x ip) (e : Fin N.nE),
      (∀ k : Fin N.K, k.val + 1 = (ℓ e).val → N.bp e k ≤ N.load x e) →
      (∀ k : Fin N.K, k.val = (ℓ e).val → N.load x e ≤ N.bp e k) → ∀ i,
      π i (N.head e) - π i (N.tail e) - N.edgeCost e t (N.load x e) =
        tightL N i e (ℓ e) (x, π, t) - N.offset e (ℓ e) := by
    intro hx e hlo hhi i
    rw [tightL_apply, PANetwork.edgeCost,
      travelCost_on_part hN e (ℓ e) _ (load_nonneg hx e) hlo hhi]
    ring
  constructor
  · rintro ⟨⟨hx0, hxd⟩, ht, hS, hnS, hce, hbp⟩
    refine ⟨hx0, hxd, ht, fun ie hie => ?_, fun ie hie => ?_, hce, hbp⟩
    · have := key hx0 ie.2 (hbp ie.2).1 (hbp ie.2).2 ie.1; have := hS ie hie; linarith
    · have := key hx0 ie.2 (hbp ie.2).1 (hbp ie.2).2 ie.1; have := hnS ie hie; linarith
  · rintro ⟨hx0, hxd, ht, hS, hnS, hce, hbp⟩
    refine ⟨⟨hx0, hxd⟩, ht, fun ie hie => ?_, fun ie hie => ?_, hce, hbp⟩
    · have := key hx0 ie.2 (hbp ie.2).1 (hbp ie.2).2 ie.1; have := hS ie hie; linarith
    · have := key hx0 ie.2 (hbp ie.2).1 (hbp ie.2).2 ie.1; have := hnS ie hie; linarith

end CarbonPricingTraffic.L53

namespace CarbonPricingTraffic.RatLP

open Filter Topology

variable {ι : Type} [Fintype ι]

/-- `f` is a linear functional on `ℝ^ι` with rational coefficients. -/
def IsRatLin (f : (ι → ℝ) → ℝ) : Prop := ∃ a : ι → ℚ, ∀ w, f w = ∑ m, (a m : ℝ) * w m

theorem IsRatLin.coord [DecidableEq ι] (j : ι) : IsRatLin (fun w : ι → ℝ => w j) :=
  ⟨fun m => if m = j then 1 else 0, fun w => by
    rw [Finset.sum_eq_single j (fun m _ hm => by simp [hm]) (by simp)]; simp⟩

theorem IsRatLin.zero : IsRatLin (fun _ : ι → ℝ => (0 : ℝ)) := ⟨0, fun w => by simp⟩

theorem IsRatLin.add {f g : (ι → ℝ) → ℝ} (hf : IsRatLin f) (hg : IsRatLin g) :
    IsRatLin (fun w => f w + g w) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun w => by simp [ha, hb, add_mul, Finset.sum_add_distrib]⟩

theorem IsRatLin.smul (q : ℚ) {f : (ι → ℝ) → ℝ} (hf : IsRatLin f) :
    IsRatLin (fun w => (q : ℝ) * f w) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨q • a, fun w => by simp [ha, Finset.mul_sum, mul_assoc]⟩

theorem IsRatLin.neg {f : (ι → ℝ) → ℝ} (hf : IsRatLin f) : IsRatLin (fun w => -f w) := by
  have := hf.smul (-1); simpa using this

theorem IsRatLin.sub {f g : (ι → ℝ) → ℝ} (hf : IsRatLin f) (hg : IsRatLin g) :
    IsRatLin (fun w => f w - g w) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsRatLin.sum {κ : Type} (s : Finset κ) (f : κ → (ι → ℝ) → ℝ)
    (h : ∀ k ∈ s, IsRatLin (f k)) : IsRatLin (fun w => ∑ k ∈ s, f k w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsRatLin.zero (ι := ι))
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

theorem IsRatLin.ite (P : Prop) [Decidable P] {f g : (ι → ℝ) → ℝ} (hf : IsRatLin f)
    (hg : IsRatLin g) : IsRatLin (fun w => if P then f w else g w) := by
  by_cases h : P
  · simpa [h] using hf
  · simpa [h] using hg

theorem IsRatLin.congr {f g : (ι → ℝ) → ℝ} (hf : IsRatLin f) (h : ∀ w, f w = g w) :
    IsRatLin g := by
  obtain ⟨a, ha⟩ := hf; exact ⟨a, fun w => by rw [← h, ha]⟩

/-- A common denominator for finitely many rationals. -/
theorem common_denom {α : Type} [Fintype α] (q : α → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ a, ∃ k : ℤ, (D : ℚ) * q a = k := by
  classical
  refine ⟨∏ a, (q a).den, Finset.prod_pos fun a _ => (q a).den_pos, fun a => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun a => (q a).den) (Finset.mem_univ a)
  refine ⟨c * (q a).num, ?_⟩
  rw [hc]; push_cast
  rw [mul_comm ((q a).den : ℚ) c, mul_assoc, Rat.den_mul_eq_num]

/-- A rational system of linear inequalities with a real solution has a rational solution. -/
theorem exists_rat_sol [DecidableEq ι] {κ : Type} [Fintype κ] (A : κ → ι → ℚ) (b : κ → ℚ)
    (z₀ : ι → ℝ) (h : ∀ r, ∑ m, (A r m : ℝ) * z₀ m ≤ b r) :
    ∃ z : ι → ℚ, ∀ r, ∑ m, A r m * z m ≤ b r := by
  classical
  let A' : κ → (ι ⊕ ι) → ℚ := fun r => Sum.elim (A r) (fun m => -A r m)
  obtain ⟨D, hD, hk⟩ := common_denom (fun a : (κ × (ι ⊕ ι)) ⊕ κ =>
    Sum.elim (fun rm => A' rm.1 rm.2) b a)
  choose k hk using hk
  let H : ℕ := D + ∑ a, (k a).natAbs
  have hkH : ∀ a, |k a| ≤ (H : ℤ) := by
    intro a
    rw [Int.abs_eq_natAbs]
    have : (k a).natAbs ≤ H := le_add_left (Finset.single_le_sum (f := fun a => (k a).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
    exact_mod_cast this
  let zp : ι ⊕ ι → ℝ := Sum.elim (fun m => max (z₀ m) 0) (fun m => max (-z₀ m) 0)
  have hsplit : ∀ r, ∑ m, (A' r m : ℝ) * zp m = ∑ m, (A r m : ℝ) * z₀ m := by
    intro r
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [A', zp, Sum.elim_inl, Sum.elim_inr, Rat.cast_neg]
    rcases le_total 0 (z₀ m) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  obtain ⟨z, -, hz, -, -⟩ := PLCMarkets.Rationality.LP.exists_rat_point_bitSize
    (σ := Empty) A' b (fun s => s.elim) (fun s => s.elim) D H hD (le_add_right le_rfl)
    (fun r m => ⟨k (Sum.inl (r, m)), hk (Sum.inl (r, m)), hkH _⟩)
    (fun r => ⟨k (Sum.inr r), hk (Sum.inr r), hkH _⟩)
    (fun s => s.elim) (fun s => s.elim) zp
    (fun m => by cases m <;> simp [zp]) (fun r => by rw [hsplit]; exact h r) (fun s => s.elim)
  refine ⟨fun m => z (Sum.inl m) - z (Sum.inr m), fun r => ?_⟩
  have := hz r
  rw [Fintype.sum_sum_type] at this
  simp only [A', Sum.elim_inl, Sum.elim_inr] at this
  rw [← Finset.sum_add_distrib] at this
  convert this using 2 with m
  ring

/-- An attained minimum of a rational linear program is rational. -/
theorem lp_value_rat [DecidableEq ι] {κ : Type} [Fintype κ] (f : κ → (ι → ℝ) → ℝ)
    (hf : ∀ r, IsRatLin (f r)) (b : κ → ℚ) (g : (ι → ℝ) → ℝ) (hg : IsRatLin g)
    (w : ι → ℝ) (hw : ∀ r, f r w ≤ b r) (hmin : ∀ v, (∀ r, f r v ≤ b r) → g w ≤ g v) :
    ∃ q : ℚ, g w = q := by
  classical
  choose a ha using hf
  obtain ⟨c, hc⟩ := hg
  have hlin : ∀ (a : ι → ℚ) (v : ι → ℝ) (ε : ℝ),
      ∑ m, (a m : ℝ) * (w + ε • (v - w)) m =
        ∑ m, (a m : ℝ) * w m + ε * (∑ m, (a m : ℝ) * v m - ∑ m, (a m : ℝ) * w m) := by
    intro a v ε
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  -- the objective is constant on the affine hull of the tight constraints
  have key : ∀ v, (∀ r, f r w = b r → f r v = b r) → g v = g w := by
    intro v hv
    have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ r, f r (w + ε • (v - w)) ≤ b r := by
      refine Filter.eventually_all.2 fun r => ?_
      rcases (hw r).lt_or_eq with hlt | heq
      · have hcont : Continuous fun ε : ℝ =>
            ∑ m, (a r m : ℝ) * w m + ε * (∑ m, (a r m : ℝ) * v m - ∑ m, (a r m : ℝ) * w m) := by
          fun_prop
        have h0 : (fun ε : ℝ => ∑ m, (a r m : ℝ) * w m +
            ε * (∑ m, (a r m : ℝ) * v m - ∑ m, (a r m : ℝ) * w m)) 0 < b r := by
          simp only [zero_mul, add_zero]; rw [← ha]; exact hlt
        filter_upwards [hcont.continuousAt.eventually (eventually_lt_nhds h0)] with ε hε
        rw [ha, hlin]; exact hε.le
      · refine Filter.Eventually.of_forall fun ε => ?_
        rw [ha, hlin, ← ha, ← ha, hv r heq, heq]; simp
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hp := hmin _ (hball (show dist (δ / 2) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith))
    have hm := hmin _ (hball (show dist (-(δ / 2)) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]; linarith))
    rw [hc, hc, hlin, ← hc, ← hc] at hp hm
    have h1 : 0 ≤ δ / 2 * (g v - g w) := by linarith
    have h2 : 0 ≤ -(δ / 2) * (g v - g w) := by linarith
    have : (δ / 2) * (g v - g w) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  -- a rational point of the tight system
  let κ' := {r : κ // f r w = b r} × Bool
  obtain ⟨z, hz⟩ := exists_rat_sol (κ := κ')
    (fun rs m => if rs.2 then a rs.1.1 m else -a rs.1.1 m)
    (fun rs => if rs.2 then b rs.1.1 else -b rs.1.1) w (fun rs => by
      obtain ⟨⟨r, hr⟩, s⟩ := rs
      cases s
      · simp only [Bool.false_eq_true, if_false, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib,
          neg_le_neg_iff]
        rw [← ha, hr]
      · simp only [if_true]; rw [← ha, hr])
  let v : ι → ℝ := fun m => (z m : ℝ)
  have hv : ∀ r, f r w = b r → f r v = b r := by
    intro r hr
    have h1 := hz (⟨r, hr⟩, true)
    have h2 := hz (⟨r, hr⟩, false)
    simp only [if_true, Bool.false_eq_true, if_false, neg_mul, Finset.sum_neg_distrib,
      neg_le_neg_iff] at h1 h2
    have heq : ∑ m, a r m * z m = b r := le_antisymm h1 h2
    rw [ha]; simp only [v]; exact_mod_cast heq
  refine ⟨∑ m, c m * z m, ?_⟩
  rw [← key v hv, hc]; simp only [v]; push_cast; rfl

end CarbonPricingTraffic.RatLP

namespace CarbonPricingTraffic.Rat52

open PANetwork CarbonPricingTraffic.L53 CarbonPricingTraffic.RatLP

variable (D : RatNetwork)

/-- LP variables: path flows, potentials, price. -/
abbrev Ix : Type :=
  (Σ i : Fin D.toPANetwork.nI, D.toPANetwork.SPath i) ⊕ (Fin D.toPANetwork.nI × Fin D.toPANetwork.nV) ⊕ Unit

def dec (w : Ix D → ℝ) : L53.Sp D.toPANetwork :=
  (fun ip => w (Sum.inl ip), fun i v => w (Sum.inr (Sum.inl (i, v))), w (Sum.inr (Sum.inr ())))

def enc (z : L53.Sp D.toPANetwork) : Ix D → ℝ :=
  Sum.elim z.1 (Sum.elim (fun iv => z.2.1 iv.1 iv.2) (fun _ => z.2.2))

theorem dec_enc (z : L53.Sp D.toPANetwork) : dec D (enc D z) = z := rfl

/-- Constraint indices. -/
abbrev Kx : Type :=
  (Σ i : Fin D.toPANetwork.nI, D.toPANetwork.SPath i) ⊕ (Fin D.toPANetwork.nI × Bool) ⊕ Unit ⊕
    (Fin D.toPANetwork.nI × Fin D.toPANetwork.nE × Bool) ⊕ (Fin D.toPANetwork.nI × Fin D.toPANetwork.nE × Bool) ⊕
    (Fin D.toPANetwork.nE × Fin D.toPANetwork.K × Bool) ⊕ Unit

def pmR (s : Bool) (r : ℝ) : ℝ := if s then r else -r
def pmQ (s : Bool) (r : ℚ) : ℚ := if s then r else -r

theorem pmQ_cast (s : Bool) (r : ℚ) : ((pmQ s r : ℚ) : ℝ) = pmR s (r : ℝ) := by
  cases s <;> simp [pmQ, pmR]

theorem pmR_iff (a b : ℝ) : (∀ s, pmR s a ≤ pmR s b) ↔ a = b := by
  constructor
  · intro h; have h1 := h true; have h2 := h false
    simp only [pmR, if_true, Bool.false_eq_true, if_false] at h1 h2; linarith
  · intro h s; rw [h]

variable {D}

noncomputable def F (S : Finset (Fin D.toPANetwork.nI × Fin D.toPANetwork.nE)) (ℓ : Fin D.toPANetwork.nE → Fin (D.toPANetwork.K + 1)) :
    Kx D → L53.Sp D.toPANetwork → ℝ :=
  Sum.elim (fun ip z => -z.1 ip) <|
  Sum.elim (fun is z => pmR is.2 (∑ p : D.toPANetwork.SPath is.1, z.1 ⟨is.1, p⟩)) <|
  Sum.elim (fun _ z => -z.2.2) <|
  Sum.elim (fun ies z => if (ies.1, ies.2.1) ∈ S then
      pmR ies.2.2 (tightL D.toPANetwork ies.1 ies.2.1 (ℓ ies.2.1) z)
    else if ies.2.2 then tightL D.toPANetwork ies.1 ies.2.1 (ℓ ies.2.1) z else 0) <|
  Sum.elim (fun ies z => if (ies.1, ies.2.1) ∈ S then 0
    else pmR ies.2.2 (D.toPANetwork.ceFlow z.1 (ies.1, ies.2.1))) <|
  Sum.elim (fun eks z => if eks.2.2 then
      (if eks.2.1.val + 1 = (ℓ eks.1).val then -D.toPANetwork.load z.1 eks.1 else 0)
    else (if eks.2.1.val = (ℓ eks.1).val then D.toPANetwork.load z.1 eks.1 else 0)) <|
  fun _ z => D.toPANetwork.Gx z.1

def bb (S : Finset (Fin D.toPANetwork.nI × Fin D.toPANetwork.nE)) (ℓ : Fin D.toPANetwork.nE → Fin (D.toPANetwork.K + 1)) (B : ℚ) : Kx D → ℚ :=
  Sum.elim (fun _ => 0) <| Sum.elim (fun is => pmQ is.2 (D.dem is.1)) <|
  Sum.elim (fun _ => 0) <|
  Sum.elim (fun ies => if (ies.1, ies.2.1) ∈ S then pmQ ies.2.2 (D.offset ies.2.1 (ℓ ies.2.1))
    else if ies.2.2 then D.offset ies.2.1 (ℓ ies.2.1) else 0) <|
  Sum.elim (fun _ => 0) <|
  Sum.elim (fun eks => if eks.2.2 then
      (if eks.2.1.val + 1 = (ℓ eks.1).val then -D.bp eks.1 eks.2.1 else 0)
    else (if eks.2.1.val = (ℓ eks.1).val then D.bp eks.1 eks.2.1 else 0)) <|
  fun _ => B

theorem constraints_iff (hD : D.toPANetwork.WellFormed) (S : Finset (Fin D.toPANetwork.nI × Fin D.toPANetwork.nE))
    (ℓ : Fin D.toPANetwork.nE → Fin (D.toPANetwork.K + 1)) (B : ℚ) (z : L53.Sp D.toPANetwork) :
    (∀ r, F S ℓ r z ≤ (bb S ℓ B r : ℝ)) ↔ Lin hD S ℓ z ∧ D.toPANetwork.Gx z.1 ≤ B := by
  classical
  constructor
  · intro h
    refine ⟨⟨fun ip => ?_, fun i => ?_, ?_, fun ie hie => ?_, fun ie hie => ?_, fun ie hie => ?_,
      fun e => ⟨fun k hk => ?_, fun k hk => ?_⟩⟩, ?_⟩
    · have := h (Sum.inl ip); simp only [F, bb, Sum.elim_inl, Rat.cast_zero] at this; linarith
    · refine (pmR_iff _ _).1 fun s => ?_
      have := h (Sum.inr (Sum.inl (i, s)))
      simp only [F, bb, Sum.elim_inl, Sum.elim_inr, pmQ_cast] at this; exact this
    · have := h (Sum.inr (Sum.inr (Sum.inl ())))
      simp only [F, bb, Sum.elim_inl, Sum.elim_inr, Rat.cast_zero] at this; linarith
    · refine (pmR_iff _ _).1 fun s => ?_
      have := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ie.1, ie.2, s)))))
      simp only [F, bb, Sum.elim_inl, Sum.elim_inr, Prod.mk.eta, if_pos hie, pmQ_cast] at this
      exact this
    · have := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ie.1, ie.2, true)))))
      simp only [F, bb, Sum.elim_inl, Sum.elim_inr, Prod.mk.eta, if_neg hie, if_true] at this
      exact this
    · refine (pmR_iff _ 0).1 fun s => ?_
      have := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ie.1, ie.2, s))))))
      simp only [F, bb, Sum.elim_inl, Sum.elim_inr, Prod.mk.eta, if_neg hie, Rat.cast_zero] at this
      cases s <;> simpa [pmR] using this
    · have := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, k, true)))))))
      simp only [F, bb, Sum.elim_inl, Sum.elim_inr, if_true, if_pos hk, Rat.cast_neg] at this
      have h' : -D.toPANetwork.load z.1 e ≤ -(D.bp e k : ℝ) := this
      exact neg_le_neg_iff.1 h'
    · have := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, k, false)))))))
      simp only [F, bb, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, if_false, if_pos hk] at this
      exact this
    · have := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))
      simp only [F, bb, Sum.elim_inr] at this; exact this
  · rintro ⟨⟨hx0, hxd, ht, hS, hnS, hce, hbp⟩, hG⟩ r
    rcases r with ip | ⟨i, s⟩ | u | ⟨i, e, s⟩ | ⟨i, e, s⟩ | ⟨e, k, s⟩ | u
    · simp only [F, bb, Sum.elim_inl, Rat.cast_zero]; linarith [hx0 ip]
    · simp only [F, bb, Sum.elim_inl, Sum.elim_inr, pmQ_cast]
      exact (pmR_iff _ _).2 (hxd i) s
    · simp only [F, bb, Sum.elim_inl, Sum.elim_inr, Rat.cast_zero]; linarith
    · simp only [F, bb, Sum.elim_inl, Sum.elim_inr]
      by_cases hie : (i, e) ∈ S
      · simp only [if_pos hie, pmQ_cast]; exact (pmR_iff _ _).2 (hS _ hie) s
      · simp only [if_neg hie]; cases s
        · show (0 : ℝ) ≤ ((0 : ℚ) : ℝ); simp
        · show tightL D.toPANetwork i e (ℓ e) z ≤ ((D.offset e (ℓ e) : ℚ) : ℝ)
          exact hnS (i, e) hie
    · simp only [F, bb, Sum.elim_inl, Sum.elim_inr]
      by_cases hie : (i, e) ∈ S
      · simp [if_pos hie]
      · simp only [if_neg hie, Rat.cast_zero]
        have := (pmR_iff (D.toPANetwork.ceFlow z.1 (i, e)) 0).2 (hce _ hie) s
        cases s <;> simpa [pmR] using this
    · simp only [F, bb, Sum.elim_inl, Sum.elim_inr]
      cases s
      · simp only [Bool.false_eq_true, if_false]
        split_ifs with hk
        · exact (hbp e).2 k hk
        · simp
      · simp only [if_true]
        split_ifs with hk
        · have h : ((D.bp e k : ℚ) : ℝ) ≤ D.toPANetwork.load z.1 e := (hbp e).1 k hk
          push_cast; linarith
        · simp
    · simpa only [F, bb, Sum.elim_inr] using hG

theorem list_cast_sum {α : Type} (f : α → ℚ) (l : List α) :
    (l.map fun a => (f a : ℝ)).sum = ((l.map f).sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem pathExt_cast (ip : Σ i : Fin D.toPANetwork.nI, D.toPANetwork.SPath i) :
    D.toPANetwork.pathExt ip = (((ip.2.1.map D.ext).sum : ℚ) : ℝ) :=
  list_cast_sum D.ext ip.2.1

theorem F_ratLin (S : Finset (Fin D.toPANetwork.nI × Fin D.toPANetwork.nE)) (ℓ : Fin D.toPANetwork.nE → Fin (D.toPANetwork.K + 1)) (r : Kx D) :
    IsRatLin (fun w => F S ℓ r (dec D w)) := by
  classical
  have hX : ∀ ip, IsRatLin (fun w : Ix D → ℝ => (dec D w).1 ip) := fun ip => IsRatLin.coord _
  have hT : IsRatLin (fun w : Ix D → ℝ => (dec D w).2.2) := IsRatLin.coord _
  have hPi : ∀ i v, IsRatLin (fun w : Ix D → ℝ => (dec D w).2.1 i v) := fun i v => IsRatLin.coord _
  have hload : ∀ e, IsRatLin (fun w : Ix D → ℝ => D.toPANetwork.load (dec D w).1 e) := fun e =>
    (IsRatLin.sum Finset.univ (fun ip w => if e ∈ ip.2.1 then (dec D w).1 ip else 0)
      (fun ip _ => IsRatLin.ite _ (hX ip) IsRatLin.zero)).congr fun w => rfl
  have hce : ∀ i e, IsRatLin (fun w : Ix D → ℝ => D.toPANetwork.ceFlow (dec D w).1 (i, e)) :=
    fun i e => (IsRatLin.sum Finset.univ (fun p w => if e ∈ p.1 then (dec D w).1 ⟨i, p⟩ else 0)
      (fun p _ => IsRatLin.ite _ (hX _) IsRatLin.zero)).congr fun w => rfl
  have htight : ∀ i e m, IsRatLin (fun w : Ix D → ℝ => tightL D.toPANetwork i e m (dec D w)) := by
    intro i e m
    refine ((((hPi i (D.toPANetwork.head e)).sub (hPi i (D.toPANetwork.tail e))).sub
      ((hload e).smul (D.slope e m))).sub
      (hT.smul (D.ext e))).congr fun w => ?_
    rw [tightL_apply]; rfl
  have hpm : ∀ s {f : (Ix D → ℝ) → ℝ}, IsRatLin f → IsRatLin (fun w => pmR s (f w)) := by
    intro s f hf; cases s
    · simpa [pmR] using hf.neg
    · simpa [pmR] using hf
  rcases r with ip | ⟨i, s⟩ | u | ⟨i, e, s⟩ | ⟨i, e, s⟩ | ⟨e, k, s⟩ | u
  · exact (hX ip).neg
  · exact hpm s (IsRatLin.sum _ _ fun p _ => hX _)
  · exact hT.neg
  · simp only [F, Sum.elim_inl, Sum.elim_inr]
    exact IsRatLin.ite _ (hpm s (htight i e _)) (IsRatLin.ite _ (htight i e _) IsRatLin.zero)
  · simp only [F, Sum.elim_inl, Sum.elim_inr]
    exact IsRatLin.ite _ IsRatLin.zero (hpm s (hce i e))
  · simp only [F, Sum.elim_inl, Sum.elim_inr]
    exact IsRatLin.ite _ (IsRatLin.ite _ (hload e).neg IsRatLin.zero)
      (IsRatLin.ite _ (hload e) IsRatLin.zero)
  · simp only [F, Sum.elim_inr]
    refine (IsRatLin.sum Finset.univ (fun ip w => (((ip.2.1.map D.ext).sum : ℚ) : ℝ) *
      (dec D w).1 ip) fun ip _ => (hX ip).smul _).congr fun w => ?_
    simp only [PANetwork.Gx, pathExt_cast]

end CarbonPricingTraffic.Rat52

namespace CarbonPricingTraffic.Beck

open PANetwork

variable {N : PANetwork}

theorem list_sum_eq_ite (l : List (Fin N.nE)) (hl : l.Nodup) (c : Fin N.nE → ℝ) :
    (l.map c).sum = ∑ e, if e ∈ l then c e else 0 := by
  classical
  rw [← List.sum_toFinset c hl, ← Finset.sum_filter]
  congr 1; ext e; simp

theorem piece_zero_of_nonpos (hN : N.WellFormed) (e : Fin N.nE) {z : ℝ} (hz : z ≤ 0) :
    N.piece e z = 0 := by
  classical
  apply Fin.ext
  simp only [PANetwork.piece, Fin.val_zero]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hk; have := hN.2.2.1 e k; linarith

theorem travelCost_continuous (hN : N.WellFormed) (e : Fin N.nE) : Continuous (N.travelCost e) := by
  have h1 : ContinuousOn (N.travelCost e) (Set.Iic 0) := by
    have : ContinuousOn (fun z => N.slope e 0 * z + N.offset e 0) (Set.Iic 0) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    refine this.congr fun z hz => ?_
    simp only [PANetwork.travelCost, piece_zero_of_nonpos hN e (Set.mem_Iic.1 hz)]
  have h2 := hN.2.2.2.2.2.2.1 e
  have := h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici
  rw [Set.Iic_union_Ici] at this
  exact continuousOn_univ.1 this

/-- The per-edge Beckmann integral `∫_0^u τ_e`. -/
noncomputable def F (N : PANetwork) (e : Fin N.nE) (u : ℝ) : ℝ := ∫ z in (0 : ℝ)..u, N.travelCost e z

theorem F_hasDerivAt (hN : N.WellFormed) (e : Fin N.nE) (u : ℝ) :
    HasDerivAt (F N e) (N.travelCost e u) u :=
  ((travelCost_continuous hN e).integral_hasStrictDerivAt 0 u).hasDerivAt

theorem F_convexOn (hN : N.WellFormed) (e : Fin N.nE) : ConvexOn ℝ (Set.Ici 0) (F N e) := by
  have hd : deriv (F N e) = N.travelCost e := funext fun u => (F_hasDerivAt hN e u).deriv
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (fun u _ => (F_hasDerivAt hN e u).continuousAt.continuousWithinAt)
    (fun u _ => (F_hasDerivAt hN e u).differentiableAt.differentiableWithinAt) ?_
  rw [hd, interior_Ici]
  exact (hN.2.2.2.2.2.2.2.1 e).monotoneOn.mono Set.Ioi_subset_Ici_self

/-- The edge load as a continuous linear map. -/
noncomputable def loadCLM (N : PANetwork) (e : Fin N.nE) :
    ((Σ i : Fin N.nI, N.SPath i) → ℝ) →L[ℝ] ℝ :=
  open Classical in
  ∑ ip : (Σ i : Fin N.nI, N.SPath i), if e ∈ ip.2.1 then ContinuousLinearMap.proj ip else 0

theorem loadCLM_apply (e : Fin N.nE) (x : N.PFlow) : loadCLM N e x = N.load x e := by
  classical
  simp only [loadCLM, ContinuousLinearMap.sum_apply, PANetwork.load]
  refine Finset.sum_congr rfl fun ip _ => ?_
  split_ifs <;> simp

/-- The Beckmann potential. -/
noncomputable def Phi (N : PANetwork) (x : N.PFlow) : ℝ := ∑ e, F N e (N.load x e)

theorem Phi_hasFDerivAt (hN : N.WellFormed) (x : N.PFlow) :
    HasFDerivAt (Phi N) (∑ e, N.travelCost e (N.load x e) • (loadCLM N e)) x := by
  have : Phi N = fun y => ∑ e, F N e (loadCLM N e y) := by
    funext y; simp only [Phi, loadCLM_apply]
  rw [this]
  refine HasFDerivAt.fun_sum (u := Finset.univ) (A := fun e y => F N e (loadCLM N e y))
    (A' := fun e => N.travelCost e (N.load x e) • loadCLM N e) fun e _ => ?_
  have h := (F_hasDerivAt hN e (loadCLM N e x)).comp_hasFDerivAt x (loadCLM N e).hasFDerivAt
  rw [loadCLM_apply] at h
  exact h

theorem uniqueDiffOn_orthant : UniqueDiffOn ℝ (Set.Ici (0 : (Σ i : Fin N.nI, N.SPath i) → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : (Σ i : Fin N.nI, N.SPath i) → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Set.Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le

theorem load_single (dec : DecidableEq (Σ i : Fin N.nI, N.SPath i))
    (ip : Σ i : Fin N.nI, N.SPath i) (e : Fin N.nE) :
    N.load (@Pi.single _ (fun _ => ℝ) _ dec ip 1) e = if e ∈ ip.2.1 then 1 else 0 := by
  simp only [PANetwork.load]
  rw [Finset.sum_eq_single ip]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem deriv_eval (x : N.PFlow) (a : Σ i : Fin N.nI, N.SPath i)
    (dec : DecidableEq (Σ i : Fin N.nI, N.SPath i)) :
    (∑ e, N.travelCost e (N.load x e) • loadCLM N e) (@Pi.single _ (fun _ => ℝ) _ dec a 1) =
      N.tau x a := by
  rw [ContinuousLinearMap.sum_apply, PANetwork.tau, list_sum_eq_ite _ a.2.2.1]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ContinuousLinearMap.smul_apply, loadCLM_apply, load_single, smul_eq_mul]
  split_ifs <;> simp

open Classical in
theorem beckmann (hN : N.WellFormed) :
    IsConvexPotential (N.toInst hN).feasible (Phi N) N.tau := by
  classical
  refine ⟨⟨fun x _ => (Phi_hasFDerivAt hN x).differentiableAt.differentiableWithinAt,
    fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Set.Ici (0 : (Σ i : Fin N.nI, N.SPath i) → ℝ) := fun ip => hx.1 ip
    show (fderivWithin ℝ (Phi N) (Set.Ici (0 : (Σ i : Fin N.nI, N.SPath i) → ℝ)) x)
      (@Pi.single (Σ i : Fin N.nI, N.SPath i) (fun _ => ℝ) _
        (fun a b => Classical.propDecidable (a = b)) (a : Σ i : Fin N.nI, N.SPath i) 1) = N.tau x a
    rw [(Phi_hasFDerivAt hN x).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_orthant x hx0)]
    exact deriv_eval x a _
  · -- convexity
    have hcomp : ∀ e, ConvexOn ℝ (Set.Ici (0 : (Σ i : Fin N.nI, N.SPath i) → ℝ))
        (fun x => F N e (N.load x e)) := by
      intro e
      have h := (F_convexOn hN e).comp_linearMap (loadCLM N e).toLinearMap
      refine (h.subset (fun x hx => ?_) (convex_Ici 0)).congr fun x _ => ?_
      · show 0 ≤ loadCLM N e x
        rw [loadCLM_apply]
        exact Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx ip, le_rfl]
      · simp [loadCLM_apply]
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [Phi, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _ => (hcomp e).2 hx hy ha hb hab

end CarbonPricingTraffic.Beck

namespace CarbonPricingTraffic.T53

open PANetwork Filter Topology CarbonPricingTraffic.L53 CarbonPricingTraffic.Rat52
  CarbonPricingTraffic.RatLP

section General

variable {N : PANetwork}

theorem load_continuous (e : Fin N.nE) : Continuous fun x : N.PFlow => N.load x e :=
  continuous_finsetSum _ fun ip _ => by
    by_cases h : e ∈ ip.2.1
    · simp only [h, if_true]; exact continuous_apply ip
    · simp only [h, if_false]; exact continuous_const

theorem tau_contOn (hN : N.WellFormed) : ContinuousOn N.tau (N.toInst hN).feasible := by
  refine continuousOn_pi.2 fun ip => ?_
  simp only [PANetwork.tau]
  refine continuousOn_list_sum _ fun e _ => ?_
  refine (hN.2.2.2.2.2.2.1 e).comp (load_continuous e).continuousOn fun x hx => ?_
  show 0 ≤ N.load x e
  exact Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx.1 _, le_refl _]

theorem pathExt_nonneg (hN : N.WellFormed) (ip : (N.toInst hN).Path) : 0 ≤ N.pathExt ip :=
  List.sum_nonneg fun a ha => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
    exact hN.2.2.2.2.2.1 e

/-- Claim 5.1 for Section 5 networks: `L(C) = {λ ≥ 0 | ∃ x ∈ WE(λ), G(x) ∈ C}` is closed. -/
theorem L_closed (hN : N.WellFormed) (C : Set ℝ) (hC : IsClosed C) :
    IsClosed {s : ℝ | 0 ≤ s ∧ ∃ x ∈ N.WEq hN s, N.Gx x ∈ C} := by
  refine IsSeqClosed.isClosed fun s t hs hst => ?_
  choose x hx hxC using fun n => (hs n).2
  obtain ⟨x0, hx0, φ, hφ, hlim⟩ :=
    (Aux.feasible_compact (N.toInst hN)).tendsto_subseq fun n => (hx n).1
  have hsφ : Tendsto (fun n => s (φ n)) atTop (𝓝 t) := hst.comp hφ.tendsto_atTop
  have htau := Aux.tendsto_on (tau_contOn hN) (fun n => (hx (φ n)).1) hx0 hlim
  have hc : ∀ ip, Tendsto (fun n => Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt)
      (fun _ => s (φ n)) (x (φ n)) ip) atTop
      (𝓝 (Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x0 ip)) := by
    intro ip
    simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
    exact (((continuous_apply ip).tendsto _).comp htau).add (hsφ.mul tendsto_const_nhds)
  refine ⟨ge_of_tendsto' hst fun n => (hs n).1, x0, ⟨hx0, fun i p q hp => ?_⟩, ?_⟩
  · have hev : ∀ᶠ n in atTop, 0 < x (φ n) ⟨i, p⟩ :=
      (((continuous_apply _).tendsto _).comp hlim).eventually (eventually_gt_nhds hp)
    exact le_of_tendsto_of_tendsto (hc ⟨i, p⟩) (hc ⟨i, q⟩)
      (hev.mono fun n hn => (hx (φ n)).2 i p q hn)
  · have hG : Tendsto (fun n => N.Gx (x (φ n))) atTop (𝓝 (N.Gx x0)) :=
      ((Aux.continuous_lin (N := N.toInst hN) N.pathExt).tendsto _).comp hlim
    exact hC.mem_of_tendsto hG (Eventually.of_forall fun n => hxC (φ n))

theorem list_sum_eq_ite (l : List (Fin N.nE)) (hl : l.Nodup) (c : Fin N.nE → ℝ) :
    (l.map c).sum = ∑ e, if e ∈ l then c e else 0 := by
  classical
  rw [← List.sum_toFinset c hl, ← Finset.sum_filter]
  congr 1; ext e; simp

theorem Gx_eq (x : N.PFlow) : N.Gx x = ∑ e, N.ext e * N.load x e := by
  classical
  simp only [PANetwork.Gx, PANetwork.pathExt, PANetwork.load, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ip _ => ?_
  rw [list_sum_eq_ite _ ip.2.2.1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem Gx_le (hN : N.WellFormed) {x : N.PFlow} (hx0 : ∀ ip, 0 ≤ x ip)
    (hxd : ∀ i, ∑ p : N.SPath i, x ⟨i, p⟩ = N.dem i) :
    N.Gx x ≤ (∑ e, N.ext e) * ∑ i, N.dem i := by
  rw [Gx_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hN.2.2.2.2.2.1 e)
  calc N.load x e ≤ ∑ ip : (Σ i : Fin N.nI, N.SPath i), x ip :=
        Finset.sum_le_sum fun ip _ => by split_ifs; exacts [le_rfl, hx0 ip]
    _ = ∑ i, N.dem i := by rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ => hxd i

end General

/-- The largest price with an equilibrium of total externality at least `B` is rational. -/
theorem upper_rational (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (u : ℝ)
    (hu : 0 ≤ u ∧ ∃ x ∈ D.toPANetwork.WEq hD u, (B : ℝ) ≤ D.toPANetwork.Gx x)
    (hmax : ∀ s, 0 ≤ s → (∃ x ∈ D.toPANetwork.WEq hD s, (B : ℝ) ≤ D.toPANetwork.Gx x) → s ≤ u) :
    ∃ r : ℚ, u = r := by
  classical
  obtain ⟨hu0, x, hx, hxB⟩ := hu
  set S := D.toPANetwork.activeSupport x u
  set ℓ := D.toPANetwork.activeParts x
  obtain ⟨-, h2, h3⟩ := lemma_5_3 D.toPANetwork hD S ℓ
  obtain ⟨π, -, hmem⟩ := h3 u hu0 x hx
  set Bb : ℚ := (∑ e, D.ext e) * ∑ i, D.dem i
  have hBb : ∀ z : L53.Sp D.toPANetwork, Lin hD S ℓ z → D.toPANetwork.Gx z.1 ≤ (Bb : ℝ) := by
    intro z hz
    have := Gx_le hD hz.1 hz.2.1
    simp only [Bb]; push_cast
    exact this
  let f : (Kx D ⊕ Unit) → (Ix D → ℝ) → ℝ :=
    Sum.elim (fun r w => F S ℓ r (dec D w)) (fun _ w => -D.toPANetwork.Gx (dec D w).1)
  let b : (Kx D ⊕ Unit) → ℚ := Sum.elim (bb S ℓ Bb) (fun _ => -B)
  have hf : ∀ r, IsRatLin (f r) := by
    intro r
    rcases r with r | u
    · exact F_ratLin S ℓ r
    · exact (F_ratLin S ℓ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))).neg
  have hcons : ∀ w, (∀ r, f r w ≤ b r) ↔
      (Lin hD S ℓ (dec D w) ∧ (B : ℝ) ≤ D.toPANetwork.Gx (dec D w).1) := by
    intro w
    constructor
    · intro h
      have h1 := (constraints_iff hD S ℓ Bb (dec D w)).1 fun r => h (Sum.inl r)
      have h2 := h (Sum.inr ())
      simp only [f, b, Sum.elim_inr, Rat.cast_neg] at h2
      exact ⟨h1.1, by linarith⟩
    · rintro ⟨hl, hG⟩ r
      rcases r with r | u
      · exact (constraints_iff hD S ℓ Bb (dec D w)).2 ⟨hl, hBb _ hl⟩ r
      · simp only [f, b, Sum.elim_inr, Rat.cast_neg]; linarith
  have hlin := (mem_statePoly_iff hD S ℓ _).1 hmem
  have hw : ∀ r, f r (enc D (x, π, u)) ≤ b r := (hcons _).2 ⟨hlin, hxB⟩
  have hmin : ∀ v : Ix D → ℝ, (∀ r, f r v ≤ b r) →
      (fun w : Ix D → ℝ => -(dec D w).2.2) (enc D (x, π, u)) ≤
        (fun w : Ix D → ℝ => -(dec D w).2.2) v := by
    intro v hv
    obtain ⟨hl, hG⟩ := (hcons v).1 hv
    have hmemv := (mem_statePoly_iff hD S ℓ _).2 hl
    have := hmax _ hmemv.2.1 ⟨_, (h2 _ _ _ hmemv).1, hG⟩
    show -u ≤ -(dec D v).2.2
    linarith
  obtain ⟨r, hr⟩ := lp_value_rat f hf b (fun w => -(dec D w).2.2) (IsRatLin.coord _).neg
    (enc D (x, π, u)) hw hmin
  refine ⟨-r, ?_⟩
  have : -u = r := hr
  push_cast; linarith

end CarbonPricingTraffic.T53

open CarbonPricingTraffic CarbonPricingTraffic.T53 PANetwork in
theorem solution (D : RatNetwork) (B : ℚ) (hD : D.toPANetwork.WellFormed) (hB : 0 ≤ B)
    (hfeas : ∃ x ∈ (D.toPANetwork.toInst hD).feasible, D.toPANetwork.Gx x ≤ B) :
    ∃ (lo : ℚ) (hi : Option ℚ),
      {s : ℝ | (D.toPANetwork.toInst hD).IsMarketEqPrice D.toPANetwork.tau
          D.toPANetwork.pathExt B s} =
        (match hi with
          | none => Set.Ici (lo : ℝ)
          | some h => Set.Icc (lo : ℝ) (h : ℝ)) := by
  classical
  obtain ⟨tLow, hLow, hchar⟩ := lemma_5_6 (D.toPANetwork.toInst hD) D.toPANetwork.tau
    (Beck.Phi D.toPANetwork) (Beck.beckmann hD) D.toPANetwork.pathExt (pathExt_nonneg hD) (B : ℝ)
    (by exact_mod_cast hB) hfeas
  obtain ⟨q, hq⟩ := minimal_price_rational D B hD hB hfeas
  have htq : tLow = q := hLow.unique hq
  have hq0 : (0 : ℝ) ≤ q := hq.1.1
  have hMEP0 : ∀ t, (D.toPANetwork.toInst hD).IsMarketEqPrice D.toPANetwork.tau
      D.toPANetwork.pathExt B t → 0 ≤ t := fun t ⟨x, hx⟩ => hx.1
  set U := {s : ℝ | 0 ≤ s ∧ ∃ x ∈ (D.toPANetwork.toInst hD).WE1 D.toPANetwork.tau
      D.toPANetwork.pathExt s, (B : ℝ) ≤ (D.toPANetwork.toInst hD).G1 D.toPANetwork.pathExt x}
    with hU
  -- generic conclusion from a computed value of the supremum
  have key : ∀ (S : EReal), sSup ((fun s : ℝ => (s : EReal)) '' U ∪ {0}) = S →
      {s : ℝ | (D.toPANetwork.toInst hD).IsMarketEqPrice D.toPANetwork.tau
          D.toPANetwork.pathExt B s} = {t | (q : ℝ) ≤ t ∧ (t : EReal) ≤ S} := by
    intro S hS
    ext t
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := (hchar t (hMEP0 t h)).1 h
      rw [hS] at h2; exact ⟨htq ▸ h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine (hchar t (hq0.trans h1)).2 ⟨htq ▸ h1, ?_⟩
      rw [hS]; exact h2
  by_cases hbdd : BddAbove U
  · by_cases hne : U.Nonempty
    · set u := sSup U
      have hcl : IsClosed U := L_closed hD (Set.Ici (B : ℝ)) isClosed_Ici
      have hu : u ∈ U := hcl.csSup_mem hne hbdd
      have hS : sSup ((fun s : ℝ => (s : EReal)) '' U ∪ {0}) = (u : EReal) := by
        apply le_antisymm
        · refine sSup_le fun y hy => ?_
          rcases hy with ⟨s, hs, rfl⟩ | hy
          · exact EReal.coe_le_coe_iff.2 (le_csSup hbdd hs)
          · rw [Set.mem_singleton_iff.1 hy]; exact EReal.coe_nonneg.2 hu.1
        · exact le_sSup (Set.mem_union_left _ (Set.mem_image_of_mem _ hu))
      obtain ⟨r, hr⟩ := upper_rational D B hD u hu fun s hs0 hs => le_csSup hbdd ⟨hs0, hs⟩
      refine ⟨q, some r, ?_⟩
      rw [key _ hS]
      ext t; simp only [Set.mem_setOf_eq, Set.mem_Icc, EReal.coe_le_coe_iff, hr]
    · have hS : sSup ((fun s : ℝ => (s : EReal)) '' U ∪ {0}) = ((0 : ℝ) : EReal) := by
        rw [Set.not_nonempty_iff_eq_empty.1 hne]; simp
      refine ⟨q, some 0, ?_⟩
      rw [key _ hS]
      ext t; simp only [Set.mem_setOf_eq, Set.mem_Icc, EReal.coe_le_coe_iff, Rat.cast_zero]
  · have hS : sSup ((fun s : ℝ => (s : EReal)) '' U ∪ {0}) = ⊤ := by
      rw [sSup_eq_top]
      intro b hb
      induction b using EReal.rec with
      | bot => exact ⟨0, Set.mem_union_right _ rfl, EReal.bot_lt_zero⟩
      | coe y =>
        rw [not_bddAbove_iff] at hbdd
        obtain ⟨s, hs, hys⟩ := hbdd y
        exact ⟨s, Set.mem_union_left _ (Set.mem_image_of_mem _ hs), EReal.coe_lt_coe_iff.2 hys⟩
      | top => exact absurd hb (lt_irrefl _)
    refine ⟨q, none, ?_⟩
    rw [key _ hS]
    ext t; simp
