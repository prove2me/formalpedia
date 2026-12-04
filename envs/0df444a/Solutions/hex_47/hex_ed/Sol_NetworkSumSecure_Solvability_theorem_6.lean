-- Prove2me | solution 1 for NetworkSumSecure.Solvability.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:36:47.843159+00:00
-- url     : https://prove2.me/submissions/5e3ed226-165e-4a75-a8cf-a4a0806e6732

import Mathlib
import Definitions.hex_e3.hex_01.Def_NetworkSumSecure_Solvability_encoding
import Definitions.hex_c3.hex_4a.Def_NetworkSumSecure_Solvability_transformation
import Theorems.hex_91.hex_0a.Thm_NetworkSumSecure_Solvability_theorem_5

section
open Classical

namespace NetworkSumSecure.Solvability
namespace Dev.Com

variable {V E U F : Type} [Field F] [Fintype E] {N : Network V E U} {z : U → ℕ}

/-- The causal traversal is a fixed point of the local rule. -/
theorem exec_fix (C : LocalCode N F z) (m : U → F) (k : Keys F z) (e : E) :
    execute C m k e = localSymbol C m k (execute C m k) e := by
  classical
  set l := List.ofFn C.order.edge with hl
  have hex : execute C m k = l.foldl
      (fun state e => Function.update state e (localSymbol C m k state e)) (fun _ => 0) := by
    unfold execute; rfl
  have hpw : l.Pairwise (fun a b => C.order.edge.symm a < C.order.edge.symm b) := by
    rw [hl, List.pairwise_ofFn]
    intro i j hij
    simpa using hij
  have hmem : e ∈ l := by
    rw [hl, List.mem_ofFn]
    exact ⟨C.order.edge.symm e, by simp⟩
  obtain ⟨l1, l2, h12⟩ := List.append_of_mem hmem
  have keep : ∀ (t : List E) (s : E → F) (x : E), x ∉ t →
      t.foldl (fun state e => Function.update state e (localSymbol C m k state e)) s x = s x := by
    intro t
    induction t with
    | nil => intro s x _; rfl
    | cons a t ih =>
      intro s x hx
      simp only [List.mem_cons, not_or] at hx
      rw [List.foldl_cons, ih _ _ hx.2, Function.update_of_ne hx.1]
  rw [h12] at hpw
  have h2 : ∀ b ∈ l2, C.order.edge.symm e < C.order.edge.symm b := by
    have := (List.pairwise_append.mp hpw).2.1
    exact (List.pairwise_cons.mp this).1
  set s1 := l1.foldl (fun state e => Function.update state e (localSymbol C m k state e))
    (fun _ => 0) with hs1
  set s2 := Function.update s1 e (localSymbol C m k s1 e) with hs2
  have hfin : execute C m k = l2.foldl
      (fun state e => Function.update state e (localSymbol C m k state e)) s2 := by
    rw [hex, h12, List.foldl_append, List.foldl_cons]
  have he2 : e ∉ l2 := fun h => lt_irrefl _ (h2 e h)
  have hval : execute C m k e = localSymbol C m k s1 e := by
    rw [hfin, keep l2 s2 e he2, hs2, Function.update_self]
  rw [hval]
  unfold localSymbol
  split_ifs with h
  · rfl
  · refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd' : N.graph.head d = N.graph.tail e := by
      simpa [incoming] using hd
    have hlt := C.order.before d e hd'
    have hde : d ≠ e := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hd2 : d ∉ l2 := fun h => lt_asymm hlt (h2 d h)
    rw [hfin, keep l2 s2 d hd2, hs2, Function.update_of_ne hde]

theorem col_source (C : LocalCode N F z) (e : E) (i : U) (h : N.graph.tail e = N.user i)
    (c : Coord z) :
    globalColumn C e c = if h' : c.1 = i then C.userCoeff i e (h' ▸ c.2) else 0 := by
  classical
  unfold globalColumn
  rw [exec_fix]
  unfold localSymbol
  have hex : ∃ i, N.graph.tail e = N.user i := ⟨i, h⟩
  rw [dif_pos hex]
  have hi : Classical.choose hex = i :=
    N.users_distinct ((Classical.choose_spec hex).symm.trans h)
  simp only []
  rw [hi]
  obtain ⟨u, o⟩ := c
  dsimp only
  by_cases hu : u = i
  · subst hu
    rw [dif_pos rfl]
    cases o with
    | none =>
      have h1 : ∀ x : Fin (z u), (⟨u, none⟩ : Coord z) ≠ ⟨u, some x⟩ := by
        intro x hx
        simp at hx
      simp [h1]
    | some j =>
      have h1 : (⟨u, some j⟩ : Coord z) ≠ ⟨u, none⟩ := by
        intro hx; simp at hx
      have h2 : ∀ x : Fin (z u), ((⟨u, some j⟩ : Coord z) = ⟨u, some x⟩) = (j = x) := by
        intro x; simp
      simp only [if_neg h1, h2]
      simp
  · rw [dif_neg hu]
    have h1 : (⟨u, o⟩ : Coord z) ≠ ⟨i, none⟩ := fun hx => hu (congrArg Sigma.fst hx)
    have h2 : ∀ x : Fin (z i), (⟨u, o⟩ : Coord z) ≠ ⟨i, some x⟩ :=
      fun x hx => hu (congrArg Sigma.fst hx)
    simp [h1, h2]

theorem col_relay (C : LocalCode N F z) (e : E) (h : ¬ ∃ i, N.graph.tail e = N.user i) :
    globalColumn C e = ∑ d ∈ incoming N (N.graph.tail e), C.relayCoeff d e • globalColumn C d := by
  classical
  funext c
  unfold globalColumn
  rw [exec_fix]
  unfold localSymbol
  rw [dif_neg h]
  simp

/-- Columns are determined by the two local rules. -/
theorem col_unique (C : LocalCode N F z) (g : E → Coord z → F)
    (hs : ∀ e i, N.graph.tail e = N.user i → g e = globalColumn C e)
    (hr : ∀ e, (¬ ∃ i, N.graph.tail e = N.user i) →
      g e = ∑ d ∈ incoming N (N.graph.tail e), C.relayCoeff d e • g d) :
    ∀ e, globalColumn C e = g e := by
  classical
  have key : ∀ n : ℕ, ∀ e : E, (C.order.edge.symm e).val = n → globalColumn C e = g e := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e he
      by_cases h : ∃ i, N.graph.tail e = N.user i
      · obtain ⟨i, hi⟩ := h
        exact (hs e i hi).symm
      · rw [col_relay C e h, hr e h]
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hd' : N.graph.head d = N.graph.tail e := by simpa [incoming] using hd
        have hlt := C.order.before d e hd'
        rw [ih _ (he ▸ (Fin.lt_def.mp hlt)) d rfl]
  exact fun e => key _ e rfl

/-- A finite vector space over a finite field is not a union of fewer than `q` proper subspaces. -/
theorem exists_avoid {K W ι : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [Finite W] (s : Finset ι) (P : ι → Submodule K W) (hP : ∀ i ∈ s, P i ≠ ⊤)
    (hs : s.card < Fintype.card K) : ∃ w : W, ∀ i ∈ s, w ∉ P i := by
  classical
  haveI : Fintype W := Fintype.ofFinite W
  by_contra hc
  push Not at hc
  have hcard : ∀ i ∈ s, Fintype.card (P i) * Fintype.card K ≤ Fintype.card W := by
    intro i hi
    have hlt : Module.finrank K (P i) < Module.finrank K W := Submodule.finrank_lt (hP i hi)
    rw [Module.card_eq_pow_finrank (K := K) (V := P i),
      Module.card_eq_pow_finrank (K := K) (V := W), ← pow_succ]
    exact Nat.pow_le_pow_right Fintype.card_pos hlt
  have huniv : (Finset.univ : Finset W) ⊆ s.biUnion (fun i => (Finset.univ.filter (· ∈ P i))) := by
    intro w _
    obtain ⟨i, hi, hw⟩ := hc w
    exact Finset.mem_biUnion.mpr ⟨i, hi, by simpa using hw⟩
  have h1 := (Finset.card_le_card huniv).trans Finset.card_biUnion_le
  have h2 : Fintype.card W * Fintype.card K ≤ s.card * Fintype.card W := by
    calc Fintype.card W * Fintype.card K
        ≤ (∑ i ∈ s, (Finset.univ.filter (· ∈ P i)).card) * Fintype.card K :=
          Nat.mul_le_mul_right _ (by simpa using h1)
      _ = ∑ i ∈ s, Fintype.card (P i) * Fintype.card K := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Fintype.card_subtype]
      _ ≤ ∑ i ∈ s, Fintype.card W := Finset.sum_le_sum hcard
      _ = s.card * Fintype.card W := by simp
  have hW : 0 < Fintype.card W := Fintype.card_pos
  rw [Nat.mul_comm s.card] at h2
  exact absurd (Nat.le_of_mul_le_mul_left h2 hW) (not_le.mpr hs)

end Dev.Com
end NetworkSumSecure.Solvability
end

section
open Classical
open scoped BigOperators

namespace NetworkSumSecure.Solvability
namespace Dev.T6

variable {V E U F : Type} [Field F] {z : U → ℕ}

noncomputable def blockLin (B : UserBlocks F z) : (Coord z → F) ≃ₗ[F] (Coord z → F) where
  toFun v := blockApply B v
  map_add' v w := by
    funext c
    show B c.1 ((fun d => v ⟨c.1, d⟩) + (fun d => w ⟨c.1, d⟩)) c.2 = _
    rw [map_add]; rfl
  map_smul' a v := by
    funext c
    show B c.1 (a • (fun d => v ⟨c.1, d⟩)) c.2 = _
    rw [map_smul]; rfl
  invFun v := blockApply (fun i => (B i).symm) v
  left_inv v := by
    funext c
    show (B c.1).symm (fun d => (B c.1) (fun d' => v ⟨c.1, d'⟩) d) c.2 = v c
    rw [LinearEquiv.symm_apply_apply]
  right_inv v := by
    funext c
    show (B c.1) (fun d => (B c.1).symm (fun d' => v ⟨c.1, d'⟩) d) c.2 = v c
    rw [LinearEquiv.apply_symm_apply]

theorem blockLin_apply (B : UserBlocks F z) (v : Coord z → F) : blockLin B v = blockApply B v := rfl

theorem exists_equiv_apply {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (v w : W) (hv : v ≠ 0) (hw : w ≠ 0) : ∃ g : W ≃ₗ[F] W, g v = w := by
  let f : Submodule.span F {v} ≃ₗ[F] Submodule.span F {w} :=
    (LinearEquiv.toSpanNonzeroSingleton F W v hv).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton F W w hw)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, ?_⟩
  have h1 := hg ⟨v, Submodule.mem_span_singleton_self v⟩
  have h2 : (LinearEquiv.toSpanNonzeroSingleton F W v hv) 1
      = ⟨v, Submodule.mem_span_singleton_self v⟩ := by
    apply Subtype.ext
    simp
  have h3 : f ⟨v, Submodule.mem_span_singleton_self v⟩
      = LinearEquiv.toSpanNonzeroSingleton F W w hw 1 := by
    simp only [f, LinearEquiv.trans_apply]
    rw [← h2, LinearEquiv.symm_apply_apply]
  rw [h3] at h1
  simpa using h1.symm

end Dev.T6

theorem chk_theorem_6 {V E U F : Type} [Fintype V] [Fintype E] [Fintype U]
    [Field F] [Fintype F] (N : Network V E U) (r : ℕ)
    (hq : fieldThreshold (E := E) (U := U) r ≤ Fintype.card F)
    (z : U → ℕ) (C₀ : LocalCode N F z) (hRank : RankValid C₀ r) :
    ∃ (B : UserBlocks F z) (C : LocalCode N F z) (φ : Decoder N F),
      (∀ e, globalColumn C e = blockApply B (globalColumn C₀ e)) ∧
      Feasible C φ r := by
  classical
  set G := globalColumn C₀ with hG
  set S := columnSpan G (incoming N N.server) with hS
  have hSrank : r + 1 ≤ Module.finrank F S := by
    have := hRank.1
    simpa [columnRank, hS, hG] using this
  -- the vector avoiding all bad subspaces
  let blk : (i : U) → (Coord z → F) →ₗ[F] (Option (Fin (z i)) → F) := fun i =>
    { toFun := fun v c => v ⟨i, c⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P : (Finset E ⊕ U) → Submodule F S := fun x => match x with
    | Sum.inl W => (columnSpan G W).comap S.subtype
    | Sum.inr i => LinearMap.ker ((blk i).comp S.subtype)
  let s : Finset (Finset E ⊕ U) := (wiretapSets (E := E) r).disjSum Finset.univ
  have hP : ∀ x ∈ s, P x ≠ ⊤ := by
    intro x hx htop
    rcases x with W | i
    · have hW : W.card ≤ r := by
        have : W ∈ wiretapSets (E := E) r := by simpa [s] using hx
        simpa [wiretapSets] using this
      have hle : S ≤ columnSpan G W := by
        intro v hv
        have : (⟨v, hv⟩ : S) ∈ P (Sum.inl W) := by rw [htop]; trivial
        exact this
      have h1 := Submodule.finrank_mono hle
      have h2 : Module.finrank F (columnSpan G W) ≤ W.card := by
        unfold columnSpan
        exact (finrank_range_le_card (R := F) (fun e : W => G e.val)).trans (by simp)
      omega
    · have h1 := hRank.2 i
      have hzero : ∀ e : incoming N N.server, (fun c : Option (Fin (z i)) => G e.val ⟨i, c⟩) = 0 := by
        intro e
        have hv : G e.val ∈ S := Submodule.subset_span ⟨e, rfl⟩
        have : (⟨G e.val, hv⟩ : S) ∈ P (Sum.inr i) := by rw [htop]; trivial
        exact this
      have : userRank G (incoming N N.server) i = 0 := by
        unfold userRank
        rw [Submodule.finrank_eq_zero, Submodule.span_eq_bot]
        rintro _ ⟨e, rfl⟩
        exact hzero e
      rw [hG] at this
      omega
  have hs : s.card < Fintype.card F := by
    have : s.card = (wiretapSets (E := E) r).card + Fintype.card U := by
      simp [s, Finset.card_disjSum]
    unfold fieldThreshold at hq
    omega
  obtain ⟨b, hb⟩ := Dev.Com.exists_avoid s P hP hs
  have hbW : ∀ W : Finset E, W.card ≤ r → (b : Coord z → F) ∉ columnSpan G W := by
    intro W hW h
    have : Sum.inl W ∈ s := by
      simp [s, wiretapSets, hW]
    exact hb _ this h
  have hbU : ∀ i, (fun c : Option (Fin (z i)) => (b : Coord z → F) ⟨i, c⟩) ≠ 0 := by
    intro i h
    have : Sum.inr i ∈ s := by simp [s]
    exact hb _ this h
  have hB : ∀ i, ∃ g : (Option (Fin (z i)) → F) ≃ₗ[F] (Option (Fin (z i)) → F),
      g (fun c => (b : Coord z → F) ⟨i, c⟩) = Pi.single none 1 := by
    intro i
    refine Dev.T6.exists_equiv_apply _ _ (hbU i) ?_
    intro h
    have := congrFun h none
    simp at this
  choose B hBb using hB
  let C : LocalCode N F z :=
    { order := C₀.order
      userCoeff := fun i e => B i (C₀.userCoeff i e)
      relayCoeff := C₀.relayCoeff }
  have hcol : ∀ e, globalColumn C e = blockApply B (G e) := by
    refine Dev.Com.col_unique C (fun e => blockApply B (G e)) ?_ ?_
    · intro e i hi
      funext c
      have h0 : (fun d => G e ⟨c.1, d⟩)
          = if h : c.1 = i then (fun d => C₀.userCoeff i e (h ▸ d)) else 0 := by
        funext d
        rw [hG, Dev.Com.col_source C₀ e i hi]
        by_cases h : c.1 = i
        · simp only [dif_pos h]
        · simp only [dif_neg h, Pi.zero_apply]
      show B c.1 (fun d => G e ⟨c.1, d⟩) c.2 = _
      rw [Dev.Com.col_source C e i hi, h0]
      obtain ⟨u, o⟩ := c
      dsimp only
      by_cases h : u = i
      · subst h
        simp only [dif_pos]
        rfl
      · simp only [dif_neg h, map_zero, Pi.zero_apply]
    · intro e he
      have := Dev.Com.col_relay C₀ e he
      show blockApply B (G e) = _
      rw [← Dev.T6.blockLin_apply, hG, this, map_sum]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [map_smul]
      rfl
  have hspan : ∀ W : Finset E, columnSpan (globalColumn C) W
      = (columnSpan G W).map (Dev.T6.blockLin B).toLinearMap := by
    intro W
    unfold columnSpan
    rw [Submodule.map_span]
    congr 1
    rw [← Set.range_comp]
    congr 1
    funext e
    simp only [Function.comp_apply, hcol]
    rfl
  have htb : Dev.T6.blockLin B (b : Coord z → F) = target z := by
    funext ⟨i, c⟩
    show B i (fun d => (b : Coord z → F) ⟨i, d⟩) c = target z ⟨i, c⟩
    rw [hBb i]
    cases c with
    | none => simp [target]
    | some j => simp [target]
  have hmem : ∀ W : Finset E, target (F := F) z ∈ columnSpan (globalColumn C) W ↔
      (b : Coord z → F) ∈ columnSpan G W := by
    intro W
    rw [hspan, ← htb]
    constructor
    · rintro ⟨x, hx, h⟩
      have : x = (b : Coord z → F) := (Dev.T6.blockLin B).injective h
      exact this ▸ hx
    · exact fun h => Submodule.mem_map_of_mem h
  have h5 := theorem_5 N r z C
  obtain ⟨φ, hφ⟩ := h5.1.mpr ((hmem _).mpr b.2)
  refine ⟨B, C, φ, hcol, hφ, h5.2.mpr (fun W hW h => ?_)⟩
  exact hbW W hW ((hmem W).mp h)

end NetworkSumSecure.Solvability
end

theorem solution : type_of% @NetworkSumSecure.Solvability.chk_theorem_6 := @NetworkSumSecure.Solvability.chk_theorem_6
