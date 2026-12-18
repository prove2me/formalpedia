-- Prove2me | solution 1 for ChaosAutobid.theorem_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:36:46.918483+00:00
-- url     : https://prove2.me/submissions/3a1bb80c-fd9b-414d-9f41-74b9cf93e220

import Mathlib
import Definitions.hex_31.hex_67.Def_ChaosAutobid_Sim
import Theorems.hex_f6.hex_72.Thm_TeschlODE_LocalBehavior_HG_global_flow_of_lipschitz


namespace ChaosAutobid.Realize

open MeasureTheory

variable {n k : ℕ}

/-- contribution of item `j` to bidder `i`'s utility -/
lemma single_top (I : Instance n k) (m : Fin n → ℝ) (j : Fin k) (w : Fin n)
    (hpos : 0 < I.bid m w j) (htop : ∀ i, i ≠ w → I.bid m i j < I.bid m w j)
    (hres : ∀ r, I.reserve j = some r → r < I.bid m w j) (i : Fin n) :
    I.val i j * I.alloc m i j - I.payment m i j =
      if i = w then I.val w j - I.compBid m w j else 0 := by
  have htopb : I.topBid m j = I.bid m w j := by
    unfold Instance.topBid
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, Option.mem_toFinset, Option.mem_def] at hy
      rcases hy with rfl | ⟨i', rfl⟩ | hy
      · exact hpos.le
      · by_cases h : i' = w
        · subst h; exact le_rfl
        · exact (htop i' h).le
      · exact (hres y hy).le
    · apply Finset.le_max'
      simp
  have hnum : I.numTop m j = 1 := by
    unfold Instance.numTop
    have h1 : (Finset.univ.filter (fun i => I.bid m i j = I.topBid m j)) = {w} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, htopb]
      constructor
      · intro h
        by_contra hne
        exact (htop i hne).ne h
      · rintro rfl; rfl
    have h2 : I.reserve j ≠ some (I.topBid m j) := by
      intro h
      have := hres _ h
      rw [htopb] at this
      exact lt_irrefl _ this
    rw [h1, if_neg h2]
    simp
  unfold Instance.payment Instance.alloc
  rw [hnum, htopb]
  by_cases h : i = w
  · subst h; simp
  · rw [if_neg (htop i h).ne, if_neg h]; simp

lemma zero_item (I : Instance n k) (m : Fin n → ℝ) (j : Fin k)
    (hval : ∀ i, I.val i j = 0) (hres : I.reserve j = none) (i : Fin n) :
    I.val i j * I.alloc m i j - I.payment m i j = 0 := by
  have hc : I.compBid m i j = 0 := by
    unfold Instance.compBid
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true, hres, Option.toFinset_none, Finset.notMem_empty, or_false]
        at hy
      rcases hy with h | ⟨i', _, h⟩
      · exact h.le
      · rw [← h]; simp [Instance.bid, hval]
    · apply Finset.le_max'; simp
  unfold Instance.payment
  rw [hc, hval]; simp

/-- compBid equals `x` when `x` is in the set and dominates it. -/
lemma compBid_eq (I : Instance n k) (m : Fin n → ℝ) (j : Fin k) (w : Fin n) (x : ℝ)
    (hx0 : 0 ≤ x) (hle : ∀ i, i ≠ w → I.bid m i j ≤ x) (hres : ∀ r, I.reserve j = some r → r ≤ x)
    (hmem : x = 0 ∨ (∃ i, i ≠ w ∧ I.bid m i j = x) ∨ I.reserve j = some x) :
    I.compBid m w j = x := by
  unfold Instance.compBid
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, Option.mem_toFinset, Option.mem_def] at hy
    rcases hy with rfl | ⟨i', hi', rfl⟩ | hy
    · exact hx0
    · exact hle i' hi'
    · exact hres y hy
  · apply Finset.le_max'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, Option.mem_toFinset, Option.mem_def]
    rcases hmem with h | ⟨i, hi, h⟩ | h
    · left; exact h
    · right; left; exact ⟨i, hi, h⟩
    · right; right; exact h

/-- value of bidder `i` for the pair item `q = (w, z)` -/
noncomputable def pairVal (a : Fin n → Fin n → ℝ) (q : Fin n × Fin n) (i : Fin n) : ℝ :=
  if i = q.1 then 2 * a q.1 q.2 else if i = q.2 then a q.1 q.2 else 0

/-- the finite instance -/
noncomputable def inst (a : Fin n → Fin n → ℝ) (ha : ∀ w z, 0 ≤ a w z) (V R : Fin n → ℝ)
    (hV : ∀ u, 0 ≤ V u) (hR : ∀ u, 0 ≤ R u) : Instance n (n * n + n) where
  val i := Fin.append (fun p : Fin (n * n) => pairVal a (finProdFinEquiv.symm p) i)
    (fun u : Fin n => if i = u then V u else 0)
  val_nonneg := by
    intro i j
    refine Fin.addCases (fun p => ?_) (fun u => ?_) j
    · rw [Fin.append_left]
      unfold pairVal
      split_ifs
      · linarith [ha (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2]
      · exact ha _ _
      · exact le_rfl
    · rw [Fin.append_right]
      split_ifs
      · exact hV u
      · exact le_rfl
  reserve := Fin.append (fun _ : Fin (n * n) => (none : Option ℝ)) (fun u => some (R u))
  reserve_nonneg := by
    intro j r hr
    revert hr
    refine Fin.addCases (fun p => ?_) (fun u => ?_) j
    · rw [Fin.append_left]; simp
    · rw [Fin.append_right]; intro h; cases h; exact hR u

lemma pair_contrib (a : Fin n → Fin n → ℝ) (ha : ∀ w z, 0 ≤ a w z) (hdiag : ∀ w, a w w = 0)
    (V R : Fin n → ℝ) (hV : ∀ u, 0 ≤ V u) (hR : ∀ u, 0 ≤ R u)
    (m : Fin n → ℝ) (hm : ∀ i, m i ∈ Set.Ioo (1.05:ℝ) 1.95) (q : Fin n × Fin n) (i : Fin n) :
    (inst a ha V R hV hR).val i (Fin.castAdd n (finProdFinEquiv q)) *
      (inst a ha V R hV hR).alloc m i (Fin.castAdd n (finProdFinEquiv q)) -
      (inst a ha V R hV hR).payment m i (Fin.castAdd n (finProdFinEquiv q)) =
      if i = q.1 then 2 * a q.1 q.2 - a q.1 q.2 * m q.2 else 0 := by
  set I := inst a ha V R hV hR with hI
  set j : Fin (n * n + n) := Fin.castAdd n (finProdFinEquiv q) with hj
  have hval : ∀ i', I.val i' j = pairVal a q i' := by
    intro i'
    simp only [I, j, inst, Fin.append_left, Equiv.symm_apply_apply]
  have hresn : I.reserve j = none := by simp [I, j, inst, Fin.append_left]
  rcases (ha q.1 q.2).eq_or_lt with h0 | hpos
  · rw [zero_item I m j (fun i' => by rw [hval]; unfold pairVal; rw [← h0]; simp) hresn]
    split_ifs <;> simp [← h0]
  · have hne : q.2 ≠ q.1 := by
      intro h
      have h' : a q.1 q.2 = 0 := by rw [h]; exact hdiag _
      linarith
    have hb : ∀ i', I.bid m i' j = m i' * pairVal a q i' := by
      intro i'; simp only [Instance.bid, hval]
    have hm1 := (hm q.1).1
    have hm2 := (hm q.2).2
    have hbw : I.bid m q.1 j = m q.1 * (2 * a q.1 q.2) := by rw [hb]; simp [pairVal]
    rw [single_top I m j q.1 ?_ ?_ ?_ i]
    · split_ifs with h
      · subst h
        rw [hval, compBid_eq I m j q.1 (a q.1 q.2 * m q.2) ?_ ?_ ?_ ?_]
        · simp [pairVal]
        · have := (hm q.2).1; positivity
        · intro i' hi'
          rw [hb]; unfold pairVal
          rw [if_neg hi']
          split_ifs with h2
          · subst h2; ring_nf; exact le_rfl
          · simp; have := (hm q.2).1; positivity
        · intro r hr; rw [hresn] at hr; cases hr
        · right; left; refine ⟨q.2, hne, ?_⟩
          rw [hb]; simp [pairVal, hne]; ring
      · rfl
    · rw [hbw]; have := (hm q.1).1; positivity
    · intro i' hi'
      rw [hbw, hb]; unfold pairVal
      rw [if_neg hi']
      split_ifs with h2
      · subst h2; nlinarith
      · simp; nlinarith
    · intro r hr; rw [hresn] at hr; cases hr

lemma const_contrib (a : Fin n → Fin n → ℝ) (ha : ∀ w z, 0 ≤ a w z)
    (V R : Fin n → ℝ) (hV : ∀ u, 0 ≤ V u) (hR : ∀ u, 0 ≤ R u)
    (hRV : ∀ u, R u < 1.05 * V u)
    (m : Fin n → ℝ) (hm : ∀ i, m i ∈ Set.Ioo (1.05:ℝ) 1.95) (u : Fin n) (i : Fin n) :
    (inst a ha V R hV hR).val i (Fin.natAdd (n * n) u) *
      (inst a ha V R hV hR).alloc m i (Fin.natAdd (n * n) u) -
      (inst a ha V R hV hR).payment m i (Fin.natAdd (n * n) u) =
      if i = u then V u - R u else 0 := by
  set I := inst a ha V R hV hR with hI
  set j : Fin (n * n + n) := Fin.natAdd (n * n) u with hj
  have hval : ∀ i', I.val i' j = if i' = u then V u else 0 := by
    intro i'; simp [I, j, inst, Fin.append_right]
  have hres : I.reserve j = some (R u) := by simp [I, j, inst, Fin.append_right]
  have hVpos : 0 < V u := by
    have := hR u; have := hRV u; nlinarith
  have hbw : I.bid m u j = m u * V u := by simp [Instance.bid, hval]
  have hmu := (hm u).1
  rw [single_top I m j u ?_ ?_ ?_ i]
  · split_ifs with h
    · subst h
      rw [hval, compBid_eq I m j i (R i) (hR i) ?_ ?_ ?_]
      · simp
      · intro i' hi'; simp [Instance.bid, hval, hi', hR]
      · intro r hr; rw [hres] at hr; cases hr; exact le_rfl
      · right; right; exact hres
    · rfl
  · rw [hbw]; positivity
  · intro i' hi'; rw [hbw]; simp [Instance.bid, hval, hi']; positivity
  · intro r hr; rw [hres] at hr; cases hr; rw [hbw]; nlinarith [hRV u]

/-- density of the continuum of bidder `w` -/
noncomputable def dens (θ : ℝ → ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc (1.05:ℝ) 1.95) (fun p => deriv θ p / (1 - p))

lemma dens_nonneg (θ : ℝ → ℝ) (hθ' : ∀ x ∈ Set.Icc (1.05:ℝ) 1.95, deriv θ x ≤ 0) (p : ℝ) :
    0 ≤ dens θ p := by
  unfold dens Set.indicator
  split_ifs with h
  · apply div_nonneg_of_nonpos (hθ' p h); linarith [h.1]
  · exact le_rfl

lemma dens_integrable (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) :
    Integrable (dens θ) := by
  unfold dens
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply ContinuousOn.div (hθ.continuous_deriv le_rfl).continuousOn
    (continuousOn_const.sub continuousOn_id)
  intro x hx h; simp at h; linarith [hx.1]

lemma dens_integral (θ : ℝ → ℝ) (hθ : ContDiff ℝ 1 θ) (x : ℝ) (hx : x ∈ Set.Ioo (1.05:ℝ) 1.95) :
    ∫ p in Set.Ico 0 x, (1 - p) * dens θ p = θ x - θ 1.05 := by
  have h1 : (fun p => (1 - p) * dens θ p) =
      Set.indicator (Set.Icc (1.05:ℝ) 1.95) (fun p => deriv θ p) := by
    funext p
    unfold dens Set.indicator
    split_ifs with h
    · have : (1 - p) ≠ 0 := by have := h.1; intro h'; linarith
      field_simp
    · simp
  rw [h1, setIntegral_indicator measurableSet_Icc]
  have h2 : Set.Ico 0 x ∩ Set.Icc (1.05:ℝ) 1.95 = Set.Ico 1.05 x := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
    constructor
    · rintro ⟨⟨_, h1⟩, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; refine ⟨⟨by linarith, h2⟩, h1, by linarith [hx.2]⟩
  rw [h2, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [hx.1])]
  apply intervalIntegral.integral_deriv_eq_sub
  · intro y _; exact (hθ.differentiable one_ne_zero) y
  · exact (hθ.continuous_deriv le_rfl).intervalIntegrable _ _

theorem realize {n : ℕ} (c : Fin n → ℝ) (a : Fin n → Fin n → ℝ)
    (ha : ∀ w z, 0 ≤ a w z) (hdiag : ∀ w, a w w = 0)
    (θ : Fin n → ℝ → ℝ) (hθ : ∀ w, ContDiff ℝ 1 (θ w))
    (hθ' : ∀ w, ∀ x ∈ Set.Icc (1.05:ℝ) 1.95, deriv (θ w) x ≤ 0) :
    ∃ S : System n, ∀ m : Fin n → ℝ, (∀ i, m i ∈ Set.Ioo (1.05:ℝ) 1.95) →
      ∀ w, S.utility m w = c w - ∑ z, a w z * m z + θ w (m w) := by
  set C : Fin n → ℝ := fun w => c w - ∑ z, 2 * a w z + θ w 1.05 with hC
  set V : Fin n → ℝ := fun w => 20 * |C w| + 1 with hVdef
  set R : Fin n → ℝ := fun w => V w - C w with hRdef
  have hV : ∀ u, 0 ≤ V u := fun u => by simp only [hVdef]; positivity
  have hR : ∀ u, 0 ≤ R u := fun u => by
    simp only [hRdef, hVdef]; have := le_abs_self (C u); have := neg_abs_le (C u); have := abs_nonneg (C u); linarith
  have hRV : ∀ u, R u < 1.05 * V u := fun u => by
    simp only [hRdef, hVdef]; have := le_abs_self (C u); have := neg_abs_le (C u); have := abs_nonneg (C u); linarith
  let I := inst a ha V R hV hR
  let S : System n :=
    { k := n * n + n
      inst := I
      ncont := n
      cont := fun l =>
        { owner := l
          density := dens (θ l)
          density_nonneg := dens_nonneg (θ l) (hθ' l)
          integrableOn := fun _ => (dens_integrable (θ l) (hθ l)).integrableOn } }
  refine ⟨S, fun m hm w => ?_⟩
  have hinst : I.utility m w = ∑ z, (2 * a w z - a w z * m z) + C w := by
    unfold Instance.utility
    rw [Fin.sum_univ_add]
    congr 1
    · rw [← (finProdFinEquiv (m := n) (n := n)).sum_comp]
      refine (Finset.sum_congr rfl (fun q _ => pair_contrib a ha hdiag V R hV hR m hm q w)).trans ?_
      rw [Fintype.sum_prod_type]
      simp
    · refine (Finset.sum_congr rfl (fun u _ => const_contrib a ha V R hV hR hRV m hm u w)).trans ?_
      simp [hRdef]
  have hcont : ∑ l, (S.cont l).utility m w = θ w (m w) - θ w 1.05 := by
    simp only [S, Continuum.utility]
    rw [Finset.sum_eq_single w]
    · simp [dens_integral (θ w) (hθ w) (m w) (hm w)]
    · intro b _ hb; simp [hb]
    · simp
  show I.utility m w + ∑ l, (S.cont l).utility m w = _
  rw [hinst, hcont, hC]
  simp only [Finset.sum_sub_distrib]
  ring

end ChaosAutobid.Realize

open Set Filter Topology Polynomial

namespace ChaosAutobid.SIMb

lemma eq_of_solutions {n : ℕ} (U : (Fin n → ℝ) → (Fin n → ℝ)) (G : Set (Fin n → ℝ))
    (hG : IsOpen G) (K : NNReal) (hL : LipschitzOnWith K U G) (m ms : ℝ → Fin n → ℝ)
    (hm : ∀ t, 0 ≤ t → HasDerivWithinAt m (U (m t)) (Ici 0) t)
    (hms : ∀ t, 0 ≤ t → HasDerivWithinAt ms (U (ms t)) (Ici 0) t)
    (hmsG : ∀ t, 0 ≤ t → ms t ∈ G) (h0 : m 0 = ms 0) : ∀ t, 0 ≤ t → m t = ms t := by
  have cm : ContinuousOn m (Ici 0) := fun t ht => (hm t ht).continuousWithinAt
  have cms : ContinuousOn ms (Ici 0) := fun t ht => (hms t ht).continuousWithinAt
  intro b hb
  let s : Set ℝ := {t | m t = ms t}
  have hsub : Icc 0 b ⊆ s := by
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    · have hc : ContinuousOn (fun t => (m t, ms t)) (Icc 0 b) :=
        ((cm.mono Icc_subset_Ici_self).prodMk (cms.mono Icc_subset_Ici_self))
      have := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
      convert this using 1
      ext t; simp [s, and_comm]
    · exact h0
    · rintro x ⟨hxs, hx0, hxb⟩
      have hx : 0 ≤ x := hx0
      have hmx : m x ∈ G := by rw [show m x = ms x from hxs]; exact hmsG x hx
      have hev : m ⁻¹' G ∈ 𝓝[Ici 0] x := (cm x hx).preimage_mem_nhdsWithin (hG.mem_nhds hmx)
      rcases Metric.mem_nhdsWithin_iff.1 hev with ⟨δ, hδ, hδs⟩
      have key : EqOn m ms (Icc x (x + δ / 2)) := by
        apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => U) (s := fun _ => G) (K := K)
        · intro t _; exact hL
        · exact cm.mono (fun u hu => le_trans hx hu.1)
        · intro t ht; exact (hm t (le_trans hx ht.1)).mono (Ici_subset_Ici.2 (le_trans hx ht.1))
        · intro t ht
          apply hδs
          refine ⟨?_, le_trans hx ht.1⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1, ht.2]
        · exact cms.mono (fun u hu => le_trans hx hu.1)
        · intro t ht; exact (hms t (le_trans hx ht.1)).mono (Ici_subset_Ici.2 (le_trans hx ht.1))
        · intro t ht; exact hmsG t (le_trans hx ht.1)
        · exact hxs
      apply Filter.mem_of_superset (Ioo_mem_nhdsGT (show x < x + δ / 2 by linarith))
      intro u hu
      exact key ⟨hu.1.le, hu.2.le⟩
  exact hsub ⟨hb, le_rfl⟩

end ChaosAutobid.SIMb
namespace ChaosAutobid.SIMb

variable {d : ℕ}

noncomputable def Atil (A : Matrix (Fin d) (Fin d) ℝ) (K : ℝ) (i j : Fin d) : ℝ :=
  A i j + if i = j then K else 0
noncomputable def Pm (A : Matrix (Fin d) (Fin d) ℝ) (K : ℝ) (i j : Fin d) : ℝ := max (Atil A K i j) 0
noncomputable def Nm (A : Matrix (Fin d) (Fin d) ℝ) (K : ℝ) (i j : Fin d) : ℝ := max (-Atil A K i j) 0

noncomputable def cdat (A : Matrix (Fin d) (Fin d) ℝ) (K : ℝ) : Fin (d + d) → ℝ :=
  Fin.append (fun i => 3 * ∑ j, Pm A K i j) (fun i => 3 * ∑ j, Nm A K i j)
noncomputable def adat (A : Matrix (Fin d) (Fin d) ℝ) (K : ℝ) : Fin (d + d) → Fin (d + d) → ℝ :=
  Fin.append (fun i => Fin.append (fun j => Nm A K i j) (fun j => Pm A K i j))
    (fun i => Fin.append (fun j => Pm A K i j) (fun j => Nm A K i j))
noncomputable def θdat (p : Fin d → ℝ[X]) (K : ℝ) : Fin (d + d) → ℝ → ℝ :=
  Fin.append (fun i t => (p i).eval t - K * t) (fun i t => -((p i).eval (3 - t) - K * (3 - t)))
def lift (x : Fin d → ℝ) : Fin (d + d) → ℝ := Fin.append x (fun i => 3 - x i)
noncomputable def Ψ0 (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ[X]) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∑ j, A i j * x j + (p i).eval (x i)
noncomputable def Vf {n : ℕ} (c : Fin n → ℝ) (a : Fin n → Fin n → ℝ) (θ : Fin n → ℝ → ℝ)
    (m : Fin n → ℝ) (w : Fin n) : ℝ :=
  c w - ∑ z, a w z * m z + θ w (m w)

lemma PN (A : Matrix (Fin d) (Fin d) ℝ) (K : ℝ) (i j : Fin d) :
    Pm A K i j - Nm A K i j = Atil A K i j := by
  unfold Pm Nm; exact max_zero_sub_max_neg_zero_eq_self _

lemma sumPN (A : Matrix (Fin d) (Fin d) ℝ) (K : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    ∑ j, Pm A K i j * x j - ∑ j, Nm A K i j * x j = ∑ j, A i j * x j + K * x i := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, PN, Atil, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

lemma Vf_lift (A : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ[X]) (K : ℝ) (x : Fin d → ℝ) :
    Vf (cdat A K) (adat A K) (θdat p K) (lift x) =
      Fin.append (Ψ0 A p x) (fun i => -Ψ0 A p x i) := by
  funext w
  refine Fin.addCases (fun i => ?_) (fun i => ?_) w
  · simp only [Vf, cdat, adat, θdat, lift, Fin.append_left, Fin.sum_univ_add, Fin.append_right, Ψ0]
    have h1 : ∑ j, Pm A K i j * (3 - x j) = 3 * ∑ j, Pm A K i j - ∑ j, Pm A K i j * x j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have h2 := sumPN A K x i
    linarith
  · simp only [Vf, cdat, adat, θdat, lift, Fin.append_left, Fin.sum_univ_add, Fin.append_right, Ψ0,
      sub_sub_cancel]
    have h1 : ∑ j, Nm A K i j * (3 - x j) = 3 * ∑ j, Nm A K i j - ∑ j, Nm A K i j * x j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have h2 := sumPN A K x i
    linarith

lemma clamp_lip (a b : ℝ) : |max (min a 1.95) 1.05 - max (min b 1.95) 1.05| ≤ |a - b| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

lemma clamp_mem (a : ℝ) : max (min a 1.95) 1.05 ∈ Icc (1.05 : ℝ) 1.95 := by
  constructor
  · exact le_max_right _ _
  · apply max_le (min_le_right _ _); norm_num

lemma clamp_eq {a : ℝ} (h : a ∈ Icc (1.05 : ℝ) 1.95) : max (min a 1.95) 1.05 = a := by
  rw [min_eq_left h.2, max_eq_left h.1]

lemma poly_cd (q : ℝ[X]) : ContDiff ℝ 1 (fun t => q.eval t) := by
  simpa using q.contDiff_aeval (𝕜 := ℝ) 1

end ChaosAutobid.SIMb

open ChaosAutobid ChaosAutobid.SIMb in
theorem solution {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ → ℝ) (L : NNReal)
    (X₀ : Set (Fin d → ℝ)) (hA : Assumption31 A h L X₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (S : System n) (ι : Fin d ↪ Fin n) (M₀ : (Fin d → ℝ) → (Fin n → ℝ)),
      ∀ x₀ ∈ X₀, (fun i => M₀ x₀ (ι i)) = x₀ ∧
        (∃ m : ℝ → Fin n → ℝ, m 0 = M₀ x₀ ∧ S.IsSolution m) ∧
        ∀ m : ℝ → Fin n → ℝ, m 0 = M₀ x₀ → S.IsSolution m →
          EpsSimulates (field4 A h) S ι ε m := by
  obtain ⟨hcont, ε₀, hε₀, hrob⟩ := hA
  set ε' : ℝ := min ε ε₀ / 2 with hε'def
  have hε' : 0 < ε' := by have := lt_min hε hε₀; positivity
  have hε'ε : ε' ≤ ε := by have := min_le_left ε ε₀; have := lt_min hε hε₀; linarith
  have hε'ε₀ : ε' ≤ ε₀ := by have := min_le_right ε ε₀; have := lt_min hε hε₀; linarith
  choose p hp using fun i => exists_polynomial_near_of_continuousOn 1.1 1.9 (h i) (hcont i).1 ε' hε'
  have hb : ∀ i, ∃ C, ∀ x ∈ Icc (1.05:ℝ) 1.95, ‖(p i).derivative.eval x‖ ≤ C := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (p i).derivative.continuous.continuousOn
  choose Mb hMb using hb
  set K : ℝ := 1 + ∑ i, |Mb i| + ∑ i, ∑ j, |A i j| with hK
  have hAsum : 0 ≤ ∑ i, ∑ j, |A i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hMbsum : 0 ≤ ∑ i, |Mb i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMbK : ∀ i, ∀ x ∈ Icc (1.05:ℝ) 1.95, |(p i).derivative.eval x| ≤ K - 1 := by
    intro i x hx
    have h1 := hMb i x hx
    rw [Real.norm_eq_abs] at h1
    have h2 : |Mb i| ≤ ∑ i, |Mb i| :=
      Finset.single_le_sum (f := fun i => |Mb i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 := le_abs_self (Mb i)
    linarith
  have hArow : ∀ i, ∑ j, |A i j| ≤ ∑ i, ∑ j, |A i j| := fun i =>
    Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
      (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hAK : ∀ i, |A i i| ≤ K - 1 := by
    intro i
    have : |A i i| ≤ ∑ j, |A i j| :=
      Finset.single_le_sum (f := fun j => |A i j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [hArow i]
  have hNdiag : ∀ i, Nm A K i i = 0 := by
    intro i
    unfold Nm Atil
    simp only [if_true]
    apply max_eq_right
    have := neg_abs_le (A i i)
    linarith [hAK i]
  -- realization
  have ha : ∀ w z, 0 ≤ adat A K w z := by
    intro w z
    induction w using Fin.addCases <;> induction z using Fin.addCases <;>
      simp only [adat, Fin.append_left, Fin.append_right] <;> simp [Pm, Nm]
  have hdiag : ∀ w, adat A K w w = 0 := by
    intro w
    induction w using Fin.addCases <;> simp only [adat, Fin.append_left, Fin.append_right, hNdiag]
  have hθ : ∀ w, ContDiff ℝ 1 (θdat p K w) := by
    intro w
    induction w using Fin.addCases with
    | left i =>
      simp only [θdat, Fin.append_left]
      exact (poly_cd (p i)).sub (contDiff_const.mul contDiff_id)
    | right i =>
      simp only [θdat, Fin.append_right]
      exact (((poly_cd (p i)).comp (contDiff_const.sub contDiff_id)).sub
        (contDiff_const.mul (contDiff_const.sub contDiff_id))).neg
  have hθ' : ∀ w, ∀ x ∈ Set.Icc (1.05:ℝ) 1.95, deriv (θdat p K w) x ≤ 0 := by
    intro w x hx
    induction w using Fin.addCases with
    | left i =>
      simp only [θdat, Fin.append_left]
      have hd : HasDerivAt (fun t => (p i).eval t - K * t) ((p i).derivative.eval x - K * 1) x :=
        ((p i).hasDerivAt x).sub ((hasDerivAt_id x).const_mul K)
      rw [hd.deriv]
      have := (abs_le.1 (hMbK i x hx)).2
      linarith
    | right i =>
      simp only [θdat, Fin.append_right]
      have hg : HasDerivAt (fun t : ℝ => 3 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 3
      have hd : HasDerivAt (fun t => -((p i).eval (3 - t) - K * (3 - t)))
          (-((p i).derivative.eval (3 - x) * (-1) - K * (-1))) x :=
        ((((p i).hasDerivAt (3 - x)).comp x hg).sub (hg.const_mul K)).neg
      rw [hd.deriv]
      have hx' : 3 - x ∈ Icc (1.05:ℝ) 1.95 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have := (abs_le.1 (hMbK i (3 - x) hx')).2
      linarith
  obtain ⟨S, hS⟩ := ChaosAutobid.Realize.realize (cdat A K) (adat A K) ha hdiag (θdat p K) hθ hθ'
  -- the global vector field
  let Ψ : (Fin d → ℝ) → (Fin d → ℝ) := fun x i =>
    ∑ j, A i j * x j + (p i).eval (max (min (x i) 1.95) 1.05)
  have hCnn : 0 ≤ ∑ i, ∑ j, |A i j| + (K - 1) := by linarith
  have hΨlip : LipschitzWith (Real.toNNReal (∑ i, ∑ j, |A i j| + (K - 1))) Ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ hCnn]
    apply (dist_pi_le_iff (by positivity)).2
    intro i
    rw [Real.dist_eq]
    have hdxy : 0 ≤ dist x y := dist_nonneg
    have e1 : |∑ j, A i j * x j - ∑ j, A i j * y j| ≤ (∑ i, ∑ j, |A i j|) * dist x y := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |A i j * x j - A i j * y j| ≤ ∑ j, |A i j| * dist x y := by
            apply Finset.sum_le_sum; intro j _
            rw [← mul_sub, abs_mul]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            rw [← Real.dist_eq]; exact dist_le_pi_dist x y j
        _ = (∑ j, |A i j|) * dist x y := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hArow i) hdxy
    have e2 : |(p i).eval (max (min (x i) 1.95) 1.05) - (p i).eval (max (min (y i) 1.95) 1.05)|
        ≤ (K - 1) * dist x y := by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => (p i).eval t)
        (s := Icc (1.05:ℝ) 1.95) (C := K - 1)
        (fun t _ => (p i).differentiableAt)
        (fun t ht => by rw [Polynomial.deriv, Real.norm_eq_abs]; exact hMbK i t ht)
        (convex_Icc _ _) (clamp_mem (y i)) (clamp_mem (x i))
      simp only [Real.norm_eq_abs] at hmv
      refine hmv.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      refine (clamp_lip _ _).trans ?_
      rw [← Real.dist_eq]; exact dist_le_pi_dist x y i
    have : ∑ j, A i j * x j + (p i).eval (max (min (x i) 1.95) 1.05) -
        (∑ j, A i j * y j + (p i).eval (max (min (y i) 1.95) 1.05)) =
        (∑ j, A i j * x j - ∑ j, A i j * y j) +
        ((p i).eval (max (min (x i) 1.95) 1.05) - (p i).eval (max (min (y i) 1.95) 1.05)) := by ring
    show |Ψ x i - Ψ y i| ≤ _
    simp only [Ψ]
    rw [this]
    refine (abs_add_le _ _).trans ?_
    nlinarith
  obtain ⟨ψ, hψ0, hψ⟩ := TeschlODE.LocalBehavior.HG.global_flow_of_lipschitz Ψ _ hΨlip
  have hclose : ∀ x ∈ box d, ‖field4 A h x - Ψ x‖ ≤ ε' := by
    intro x hx
    rw [pi_norm_le_iff_of_nonneg hε'.le]
    intro i
    have hxi : x i ∈ Icc (1.1:ℝ) 1.9 := (Set.mem_univ_pi.1 hx) i
    simp only [Pi.sub_apply, field4, Ψ, Real.norm_eq_abs]
    rw [clamp_eq ⟨by linarith [hxi.1], by linarith [hxi.2]⟩]
    have : ∑ j, A i j * x j + h i (x i) - (∑ j, A i j * x j + (p i).eval (x i)) =
        -((p i).eval (x i) - h i (x i)) := by ring
    rw [this, abs_neg]
    exact (hp i _ hxi).le
  set G : Set (Fin (d + d) → ℝ) := Set.pi univ (fun _ => Ioo (1.05:ℝ) 1.95) with hGdef
  have hGopen : IsOpen G := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  have hSeq : ∀ m ∈ G, S.utility m = Vf (cdat A K) (adat A K) (θdat p K) m :=
    fun m hm => funext (hS m (fun i => Set.mem_univ_pi.1 hm i))
  have hVcd : ContDiff ℝ 1 (Vf (cdat A K) (adat A K) (θdat p K)) := by
    unfold Vf
    apply contDiff_pi.2
    intro w
    exact (contDiff_const.sub (ContDiff.sum fun z _ => contDiff_const.mul (contDiff_apply ℝ ℝ z))).add
      ((hθ w).comp (contDiff_apply ℝ ℝ w))
  obtain ⟨KL, hKL⟩ := (hVcd.contDiffOn (s := Set.pi univ fun _ => Icc (1.05:ℝ) 1.95)).exists_lipschitzOnWith
    (by norm_num) (convex_pi fun _ _ => convex_Icc _ _) (isCompact_univ_pi fun _ => isCompact_Icc)
  have hUL : LipschitzOnWith KL S.utility G := by
    intro x hx y hy
    rw [hSeq x hx, hSeq y hy]
    exact hKL (Set.pi_mono (fun _ _ => Ioo_subset_Icc_self) hx)
      (Set.pi_mono (fun _ _ => Ioo_subset_Icc_self) hy)
  have hliftG : ∀ x ∈ box d, lift x ∈ G := by
    intro x hx
    rw [Set.mem_univ_pi]
    intro k
    induction k using Fin.addCases with
    | left i =>
      have := Set.mem_univ_pi.1 hx i
      simp only [lift, Fin.append_left]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    | right i =>
      have := Set.mem_univ_pi.1 hx i
      simp only [lift, Fin.append_right]
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hΨeq : ∀ x ∈ box d, Ψ x = Ψ0 A p x := by
    intro x hx
    funext i
    have hxi : x i ∈ Icc (1.1:ℝ) 1.9 := (Set.mem_univ_pi.1 hx) i
    simp only [Ψ, Ψ0]
    rw [clamp_eq ⟨by linarith [hxi.1], by linarith [hxi.2]⟩]
  have hUlift : ∀ x ∈ box d, S.utility (lift x) = Fin.append (Ψ x) (fun i => -Ψ x i) := by
    intro x hx
    rw [hSeq _ (hliftG x hx), Vf_lift, hΨeq x hx]
  refine ⟨d + d, S, ⟨Fin.castAdd d, Fin.castAdd_injective d d⟩, lift, ?_⟩
  intro x₀ hx₀
  set w : ℝ → Fin d → ℝ := fun t => ψ t x₀ with hwdef
  have hw : ∀ t, HasDerivAt w (Ψ (w t)) t := fun t => hψ x₀ t
  have hw0 : w 0 = x₀ := hψ0 x₀
  have hwbox : ∀ t, 0 ≤ t → w t ∈ box d :=
    hrob Ψ (fun x hx => (hclose x hx).trans hε'ε₀) w (by rw [hw0]; exact hx₀)
      (fun t _ => (hw t).hasDerivWithinAt)
  set ms : ℝ → Fin (d + d) → ℝ := fun t => lift (w t) with hmsdef
  have hms : ∀ t, 0 ≤ t → HasDerivWithinAt ms (S.utility (ms t)) (Ici 0) t := by
    intro t ht
    rw [show S.utility (ms t) = _ from hUlift (w t) (hwbox t ht)]
    apply HasDerivAt.hasDerivWithinAt
    rw [hasDerivAt_pi]
    intro k
    induction k using Fin.addCases with
    | left i =>
      simp only [ms, lift, Fin.append_left]
      exact hasDerivAt_pi.1 (hw t) i
    | right i =>
      simp only [ms, lift, Fin.append_right]
      exact (hasDerivAt_pi.1 (hw t) i).const_sub 3
  have hms0 : ms 0 = lift x₀ := by simp only [ms, hw0]
  refine ⟨?_, ⟨ms, hms0, hms⟩, ?_⟩
  · funext i
    simp [lift]
  · intro m hm0 hmsol t ht
    have heq := eq_of_solutions S.utility G hGopen KL hUL m ms hmsol hms
      (fun t ht => hliftG _ (hwbox t ht)) (by rw [hm0, hms0]) t ht
    show ‖field4 A h (fun i => m t (Fin.castAdd d i)) -
      (fun i => S.utility (m t) (Fin.castAdd d i))‖ ≤ ε
    rw [heq]
    have hx : (fun i => ms t (Fin.castAdd d i)) = w t := by
      funext i; simp [ms, lift]
    have hu : (fun i => S.utility (ms t) (Fin.castAdd d i)) = Ψ (w t) := by
      funext i
      rw [show S.utility (ms t) = _ from hUlift (w t) (hwbox t ht)]
      simp
    rw [hx, hu]
    exact (hclose _ (hwbox t ht)).trans hε'ε
