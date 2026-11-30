-- Prove2me | solution 1 for CutRankSched.section_5_1_trivial_cases
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:09:11.062223+00:00
-- url     : https://prove2.me/submissions/9a3046b0-740f-4ae6-b7ea-058687a6e7d4

import Mathlib
import Definitions.hex_31.hex_55.Def_CutRankSched_Instance
import Definitions.hex_e7.hex_ef.Def_CutRankSched_Instance_Valid
import Definitions.hex_f1.hex_e9.Def_CutRankSched_A
import Definitions.hex_8d.hex_2c.Def_CutRankSched_Overlap
import Definitions.hex_7b.hex_e3.Def_CutRankSched_Residual
import Definitions.hex_a2.hex_4c.Def_CutRankSched_IsSchedule
import Definitions.hex_09.hex_06.Def_CutRankSched_Feasible
import Definitions.hex_75.hex_4d.Def_CutRankSched_frontier
import Definitions.hex_8b.hex_5a.Def_CutRankSched_signature
import Definitions.hex_1d.hex_42.Def_CutRankSched_proj
import Definitions.hex_78.hex_80.Def_CutRankSched_flagOf
import Definitions.hex_8d.hex_87.Def_CutRankSched_State
import Definitions.hex_2c.hex_30.Def_CutRankSched_stateOf
import Definitions.hex_6d.hex_2b.Def_CutRankSched_dpSet
import Definitions.hex_71.hex_f5.Def_CutRankSched_LegalPrefix
import Definitions.hex_9a.hex_38.Def_CutRankSched_splice
import Definitions.hex_1c.hex_9a.Def_CutRankSched_Algorithm1Accepts
import Theorems.hex_2e.hex_7d.Thm_CutRankSched_theorem_6_4_eq_15

set_option autoImplicit false

namespace CutRankSched

theorem symp_comm {m : ℕ} (p p' : Pauli m) : symp p p' = symp p' p := by
  unfold symp
  rw [dotProduct_comm p.1 p'.2, dotProduct_comm p.2 p'.1, add_comm]

theorem A_symm (I : Instance) (i j : Fin I.n) : A I i j = A I j i := symp_comm _ _

theorem Overlap_symm (I : Instance) {i j : Fin I.n} (h : Overlap I i j) : Overlap I j i :=
  ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩

theorem Residual_symm (I : Instance) {i j : Fin I.n} (h : Residual I i j) : Residual I j i :=
  ⟨Overlap_symm I h.1, by rw [A_symm]; exact h.2⟩

theorem Residual_ne (I : Instance) {i j : Fin I.n} (h : Residual I i j) : i ≠ j := h.1.1

theorem zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

theorem mem_frontier (I : Instance) (k : ℕ) (j : Fin I.n) :
    j ∈ frontier I k ↔ j.val < k ∧ ∃ h : Fin I.n, k ≤ h.val ∧ Residual I j h := by
  classical
  unfold frontier
  simp

/-! Lemma 3.3 -/
theorem lemma_3_3' (I : Instance) (L : ℕ) (lam : Fin I.n → Fin L) :
    (IsSchedule I L lam ↔
      ((∀ i j : Fin I.n, i < j → A I i j = 1 → lam i < lam j) ∧
        ∀ i j : Fin I.n, Overlap I i j → lam i ≠ lam j)) ∧
    (IsSchedule I L lam → ∀ i j : Fin I.n, i ≠ j → lam i = lam j →
      Disjoint (I.T i).verts (I.T j).verts) := by
  have key : IsSchedule I L lam → ∀ i j : Fin I.n, Overlap I i j → lam i ≠ lam j := by
    intro hS i j hO
    by_cases hA : A I i j = 0
    · exact hS.2 i j ⟨hO, hA⟩
    · have hA1 := zmod2_eq_one_of_ne_zero hA
      rcases lt_or_gt_of_ne hO.1 with hlt | hlt
      · exact (hS.1 i j hlt hA1).ne
      · rw [A_symm] at hA1
        exact (hS.1 j i hlt hA1).ne'
  refine ⟨⟨fun hS => ⟨hS.1, key hS⟩, fun h => ⟨h.1, fun i j hR => h.2 i j hR.1⟩⟩, ?_⟩
  intro hS i j hij heq
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  exact key hS i j ⟨hij, Set.nonempty_iff_ne_empty.mpr hne⟩ heq

/-! Lemma 3.4 -/
theorem lemma_3_4' (I : Instance) (k : ℕ) (hk : k < I.n) (j : Fin I.n) (hj : j.val < k)
    (hR : Residual I ⟨k, hk⟩ j) : j ∈ frontier I k :=
  (mem_frontier I k j).2 ⟨hj, ⟨k, hk⟩, le_refl _, Residual_symm I hR⟩

/-! Frontier rule (5) -/
theorem frontier_rule' (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L) (t : Fin L) :
    ((∀ j ∈ frontier I k, Residual I j ⟨k, hk⟩ → lam j ≠ t) ↔
      (∀ j : Fin I.n, j.val < k → Residual I j ⟨k, hk⟩ → lam j ≠ t)) ∧
    frontier I (k + 1) ⊆ insert ⟨k, hk⟩ (frontier I k) := by
  refine ⟨⟨fun h j hj hR => h j (lemma_3_4' I k hk j hj (Residual_symm I hR)) hR,
    fun h j hj hR => h j ((mem_frontier I k j).1 hj).1 hR⟩, ?_⟩
  intro j hj
  rw [mem_frontier] at hj
  obtain ⟨hjk, h, hh, hR⟩ := hj
  rw [Finset.mem_insert]
  by_cases hjv : j.val = k
  · left; exact Fin.ext hjv
  · right
    exact (mem_frontier I k j).2 ⟨by omega, h, by omega, hR⟩

theorem signature_self (I : Instance) (k : ℕ) (hk : k < I.n) (j : Fin I.n) :
    signature I k j ⟨k, hk⟩ = A I j ⟨k, hk⟩ := by
  simp [signature]

/-! Legality equivalence (10) -/
theorem legality_equivalence' (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L)
    (t : Fin L) :
    ((∀ v ∈ flagOf I L k lam t, v ⟨k, hk⟩ = 0) ↔
      (∀ j : Fin I.n, j.val < k → t ≤ lam j → A I j ⟨k, hk⟩ = 0)) ∧
    ((∀ j : Fin I.n, j.val < k → t ≤ lam j → A I j ⟨k, hk⟩ = 0) ↔
      (∀ j : Fin I.n, j < ⟨k, hk⟩ → A I j ⟨k, hk⟩ = 1 → lam j < t)) := by
  constructor
  · constructor
    · intro h j hj htl
      have := h (signature I k j) (Submodule.subset_span ⟨j, hj, htl, rfl⟩)
      rwa [signature_self] at this
    · intro h v hv
      let f : (Fin I.n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj ⟨k, hk⟩
      have hle : flagOf I L k lam t ≤ LinearMap.ker f := by
        unfold flagOf
        rw [Submodule.span_le]
        rintro w ⟨j, hj, htl, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, f, LinearMap.proj_apply]
        rw [signature_self]; exact h j hj htl
      have := hle hv
      simpa [f] using this
  · constructor
    · intro h j hj hA
      by_contra hlt
      have := h j (by simpa [Fin.lt_def] using hj) (not_lt.mp hlt)
      rw [this] at hA; exact absurd hA (by decide)
    · intro h j hj htl
      by_contra hA
      have := h j (by simpa [Fin.lt_def] using hj) (zmod2_eq_one_of_ne_zero hA)
      exact absurd htl (not_le.mpr this)

theorem proj_signature (I : Instance) (k : ℕ) (j : Fin I.n) :
    proj I.n k (signature I k j) = signature I (k + 1) j := by
  funext c
  by_cases hc : c.val = k
  · simp [proj, signature, hc]
  · have : (k ≤ c.val ↔ k + 1 ≤ c.val) := by omega
    simp [proj, signature, hc, this]

/-! Flag update (11) -/
theorem flag_update' (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L)
    (t s : Fin L) :
    flagOf I L (k + 1) (Function.update lam ⟨k, hk⟩ t) s =
      (flagOf I L k lam s).map (proj I.n k) ⊔
        (if s ≤ t then Submodule.span (ZMod 2) {signature I (k + 1) ⟨k, hk⟩} else ⊥) := by
  apply le_antisymm
  · unfold flagOf
    rw [Submodule.span_le]
    rintro v ⟨j, hj, hs, rfl⟩
    by_cases hji : j = ⟨k, hk⟩
    · subst hji
      simp only [Function.update_self] at hs
      apply Submodule.mem_sup_right
      rw [if_pos hs]
      exact Submodule.subset_span rfl
    · have hjk : j.val < k := by
        have : j.val ≠ k := fun h => hji (Fin.ext h)
        omega
      rw [Function.update_of_ne hji] at hs
      apply Submodule.mem_sup_left
      rw [← proj_signature]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, hjk, hs, rfl⟩)
  · apply sup_le
    · rw [Submodule.map_le_iff_le_comap]
      unfold flagOf
      rw [Submodule.span_le]
      rintro v ⟨j, hj, hs, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      rw [proj_signature]
      have hji : j ≠ ⟨k, hk⟩ := fun h => by rw [h] at hj; simp at hj
      apply Submodule.subset_span
      exact ⟨j, by omega, by rw [Function.update_of_ne hji]; exact hs, rfl⟩
    · split_ifs with hst
      · rw [Submodule.span_le]
        rintro v rfl
        apply Submodule.subset_span
        exact ⟨⟨k, hk⟩, by simp, by simpa using hst, rfl⟩
      · exact bot_le

/-! Congruence: states and legal prefixes depend only on the prefix. -/
theorem flagOf_congr (I : Instance) (L k : ℕ) {lam lam' : Fin I.n → Fin L}
    (h : ∀ j : Fin I.n, j.val < k → lam j = lam' j) : flagOf I L k lam = flagOf I L k lam' := by
  funext s
  unfold flagOf
  congr 1
  ext v
  constructor
  · rintro ⟨j, hj, hs, rfl⟩; exact ⟨j, hj, by rw [← h j hj]; exact hs, rfl⟩
  · rintro ⟨j, hj, hs, rfl⟩; exact ⟨j, hj, by rw [h j hj]; exact hs, rfl⟩

theorem stateOf_congr (I : Instance) (L k : ℕ) {lam lam' : Fin I.n → Fin L}
    (h : ∀ j : Fin I.n, j.val < k → lam j = lam' j) : stateOf I L k lam = stateOf I L k lam' := by
  unfold stateOf
  rw [flagOf_congr I L k h]
  congr 1
  funext j
  split_ifs with hj
  · rw [h j ((mem_frontier I k j).1 hj).1]
  · rfl

theorem LegalPrefix_congr (I : Instance) (L k : ℕ) {lam lam' : Fin I.n → Fin L}
    (h : ∀ j : Fin I.n, j.val < k → lam j = lam' j) :
    LegalPrefix I L k lam ↔ LegalPrefix I L k lam' := by
  unfold LegalPrefix
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hj hij hA => ?_, fun i j hi hj hR => ?_⟩
    · rw [← h i hi, ← h j hj]; exact h1 i j hi hj hij hA
    · rw [← h i hi, ← h j hj]; exact h2 i j hi hj hR
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hj hij hA => ?_, fun i j hi hj hR => ?_⟩
    · rw [h i hi, h j hj]; exact h1 i j hi hj hij hA
    · rw [h i hi, h j hj]; exact h2 i j hi hj hR

/-- The legality test of Algorithm 1 on the state of a prefix is exactly the new constraints. -/
theorem legal_stateOf_iff (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L)
    (t : Fin L) :
    legal I L ⟨k, hk⟩ (stateOf I L k lam) t ↔
      (∀ j : Fin I.n, j.val < k → A I j ⟨k, hk⟩ = 1 → lam j < t) ∧
        (∀ j : Fin I.n, j.val < k → Residual I j ⟨k, hk⟩ → lam j ≠ t) := by
  have hle := legality_equivalence' I L k hk lam t
  have hfr := (frontier_rule' I L k hk lam t).1
  unfold legal stateOf
  simp only
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj hA => (hle.2.1 (hle.1.1 h1)) j (by simpa [Fin.lt_def] using hj) hA, ?_⟩
    apply hfr.1
    intro j hj hR
    have := h2 j hj hR
    rw [if_pos hj] at this
    exact fun e => this (by rw [e])
  · rintro ⟨h1, h2⟩
    refine ⟨hle.1.2 (hle.2.2 fun j hj hA => h1 j (by simpa [Fin.lt_def] using hj) hA), ?_⟩
    intro j hj hR
    rw [if_pos hj]
    intro e
    exact hfr.2 h2 j hj hR (Option.some_injective _ e)

/-- The successor state of Algorithm 1 is the state of the extended prefix. -/
theorem next_stateOf (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L)
    (t : Fin L) :
    next I L ⟨k, hk⟩ (stateOf I L k lam) t =
      stateOf I L (k + 1) (Function.update lam ⟨k, hk⟩ t) := by
  unfold next stateOf
  simp only
  congr 1
  · funext s
    exact (flag_update' I L k hk lam t s).symm
  · funext j
    by_cases hj : j ∈ frontier I (k + 1)
    · rw [if_pos hj, if_pos hj]
      by_cases hji : j = ⟨k, hk⟩
      · subst hji; simp
      · rw [if_neg hji, Function.update_of_ne hji]
        have := (frontier_rule' I L k hk lam t).2 hj
        rw [Finset.mem_insert] at this
        rcases this with h | h
        · exact absurd h hji
        · rw [if_pos h]
    · rw [if_neg hj, if_neg hj]

theorem stateOf_succ (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L) :
    stateOf I L (k + 1) lam = next I L ⟨k, hk⟩ (stateOf I L k lam) (lam ⟨k, hk⟩) := by
  rw [next_stateOf, Function.update_eq_self]

/-- One step of a legal prefix. -/
theorem LegalPrefix_succ_iff (I : Instance) (L k : ℕ) (hk : k < I.n) (lam : Fin I.n → Fin L) :
    LegalPrefix I L (k + 1) lam ↔
      LegalPrefix I L k lam ∧ legal I L ⟨k, hk⟩ (stateOf I L k lam) (lam ⟨k, hk⟩) := by
  rw [legal_stateOf_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i j hi hj hij hA => h1 i j (by omega) (by omega) hij hA,
      fun i j hi hj hR => h2 i j (by omega) (by omega) hR⟩, ?_, ?_⟩
    · intro j hj hA
      exact h1 j ⟨k, hk⟩ (by omega) (by simp) (by simpa [Fin.lt_def] using hj) hA
    · intro j hj hR
      exact h2 j ⟨k, hk⟩ (by omega) (by simp) hR
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun i j hi hj hij hA => ?_, fun i j hi hj hR => ?_⟩
    · have hiv : i.val < j.val := hij
      by_cases hjk : j.val = k
      · have : j = ⟨k, hk⟩ := Fin.ext hjk
        subst this
        exact h3 i (by omega) hA
      · exact h1 i j (by omega) (by omega) hij hA
    · by_cases hjk : j.val = k
      · have : j = ⟨k, hk⟩ := Fin.ext hjk
        subst this
        by_cases hik : i.val = k
        · exact absurd (Fin.ext (by simpa using hik)) (Residual_ne I hR)
        · exact h4 i (by omega) hR
      · by_cases hik : i.val = k
        · have : i = ⟨k, hk⟩ := Fin.ext hik
          subst this
          exact (h4 j (by omega) (Residual_symm I hR)).symm
        · exact h2 i j (by omega) (by omega) hR

/-! DP invariant (9) -/
theorem dp_invariant' (I : Instance) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (hk : k ≤ I.n) :
    dpSet I L k = {st | ∃ lam : Fin I.n → Fin L, LegalPrefix I L k lam ∧ st = stateOf I L k lam} := by
  induction k with
  | zero =>
    ext st
    simp only [dpSet, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    have h0 : ∀ lam : Fin I.n → Fin L, stateOf I L 0 lam = ((fun _ => ⊥), (fun _ => none)) := by
      intro lam
      unfold stateOf flagOf
      congr 1
      · funext s
        rw [Submodule.span_eq_bot]
        rintro v ⟨j, hj, -⟩
        exact absurd hj (Nat.not_lt_zero _)
      · funext j
        rw [if_neg]
        intro hj
        exact absurd ((mem_frontier I 0 j).1 hj).1 (Nat.not_lt_zero _)
    constructor
    · rintro rfl
      refine ⟨fun _ => ⟨0, hL⟩, ⟨fun i _ hi => absurd hi (Nat.not_lt_zero _),
        fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩, (h0 _).symm⟩
    · rintro ⟨lam, -, rfl⟩
      exact h0 lam
  | succ k ih =>
    have hkn : k < I.n := by omega
    have ih := ih (by omega)
    ext st'
    simp only [dpSet, dif_pos hkn, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨st, hst, t, hleg, rfl⟩
      rw [ih] at hst
      obtain ⟨lam, hlam, rfl⟩ := hst
      set lam' := Function.update lam ⟨k, hkn⟩ t with hlam'
      have hagree : ∀ j : Fin I.n, j.val < k → lam' j = lam j := by
        intro j hj
        rw [hlam', Function.update_of_ne]
        intro e; rw [e] at hj; simp at hj
      have hs : stateOf I L k lam' = stateOf I L k lam := stateOf_congr I L k hagree
      have hlp : LegalPrefix I L k lam' := (LegalPrefix_congr I L k hagree).2 hlam
      have hti : lam' ⟨k, hkn⟩ = t := by rw [hlam']; simp
      refine ⟨lam', (LegalPrefix_succ_iff I L k hkn lam').2 ⟨hlp, by rw [hs, hti]; exact hleg⟩, ?_⟩
      rw [stateOf_succ I L k hkn lam', hs, hti]
    · rintro ⟨lam, hlam, rfl⟩
      obtain ⟨hlp, hleg⟩ := (LegalPrefix_succ_iff I L k hkn lam).1 hlam
      refine ⟨stateOf I L k lam, by rw [ih]; exact ⟨lam, hlp, rfl⟩, lam ⟨k, hkn⟩, hleg, ?_⟩
      exact stateOf_succ I L k hkn lam

theorem IsSchedule_iff_LegalPrefix (I : Instance) (L : ℕ) (lam : Fin I.n → Fin L) :
    IsSchedule I L lam ↔ LegalPrefix I L I.n lam := by
  unfold IsSchedule LegalPrefix
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j _ _ hij hA => h1 i j hij hA, fun i j _ _ hR => h2 i j hR⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j hij hA => h1 i j i.isLt j.isLt hij hA, fun i j hR => h2 i j i.isLt j.isLt hR⟩

/-! Safe state merging -/
theorem safe_state_merging' (I : Instance) (L k : ℕ) (hk : k ≤ I.n) (lam lam' : Fin I.n → Fin L)
    (h : LegalPrefix I L k lam) (h' : LegalPrefix I L k lam')
    (hs : stateOf I L k lam = stateOf I L k lam') :
    ∀ mu : Fin I.n → Fin L, IsSchedule I L (splice k lam mu) ↔ IsSchedule I L (splice k lam' mu) := by
  intro mu
  set f := splice k lam mu
  set g := splice k lam' mu
  have hf : ∀ j : Fin I.n, j.val < k → f j = lam j := fun j hj => by simp [f, splice, hj]
  have hg : ∀ j : Fin I.n, j.val < k → g j = lam' j := fun j hj => by simp [g, splice, hj]
  have hfg : ∀ j : Fin I.n, k ≤ j.val → f j = g j := fun j hj => by
    simp [f, g, splice, Nat.not_lt.mpr hj]
  -- induction on m from k to n
  have main : ∀ d : ℕ, k + d ≤ I.n →
      (LegalPrefix I L (k + d) f ↔ LegalPrefix I L (k + d) g) ∧
        (LegalPrefix I L (k + d) f → stateOf I L (k + d) f = stateOf I L (k + d) g) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.add_zero]
      refine ⟨⟨fun _ => (LegalPrefix_congr I L k hg).2 h', fun _ => (LegalPrefix_congr I L k hf).2 h⟩,
        fun _ => ?_⟩
      rw [stateOf_congr I L k hf, stateOf_congr I L k hg, hs]
    | succ d ih =>
      intro hd
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hm : k + d < I.n := by omega
      rw [show k + (d + 1) = k + d + 1 by omega]
      have he : f ⟨k + d, hm⟩ = g ⟨k + d, hm⟩ := hfg _ (by simp)
      constructor
      · rw [LegalPrefix_succ_iff I L _ hm f, LegalPrefix_succ_iff I L _ hm g]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨ih1.1 h1, by rw [← ih2 h1, ← he]; exact h2⟩
        · rintro ⟨h1, h2⟩
          have h1' := ih1.2 h1
          exact ⟨h1', by rw [ih2 h1', he]; exact h2⟩
      · intro hl
        have h1 := ((LegalPrefix_succ_iff I L _ hm f).1 hl).1
        rw [stateOf_succ I L _ hm f, stateOf_succ I L _ hm g, ih2 h1, he]
  obtain ⟨m1, -⟩ := main (I.n - k) (by omega)
  rw [show k + (I.n - k) = I.n by omega] at m1
  rw [IsSchedule_iff_LegalPrefix, IsSchedule_iff_LegalPrefix]
  exact m1

/-! Section 5.1 and clause (a) -/
theorem identity_schedule (I : Instance) (L : ℕ) (h : I.n ≤ L) :
    IsSchedule I L (fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩) := by
  refine ⟨fun i j hij _ => Fin.mk_lt_mk.mpr hij, fun i j hR e => ?_⟩
  exact Residual_ne I hR (Fin.ext (Fin.mk.inj_iff.mp e))

theorem feasible_of_n_zero (I : Instance) (L : ℕ) (h : I.n = 0) : Feasible I L :=
  ⟨fun i => absurd i.isLt (by omega), ⟨fun i => absurd i.isLt (by omega),
    fun i => absurd i.isLt (by omega)⟩⟩

theorem section_5_1_trivial_cases' (I : Instance) (L : ℕ) :
    (I.n = 0 → Feasible I L) ∧
    (∀ h : I.n ≤ L, IsSchedule I L (fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩)) ∧
    (I.Valid → I.m * L < I.n → ¬ Feasible I L) ∧
    (1 ≤ L → I.n ≠ 0 → ¬ I.n ≤ L → 1 ≤ L ∧ L < I.n) :=
  ⟨feasible_of_n_zero I L, identity_schedule I L,
    fun hV hlt hF => absurd (theorem_6_4_eq_15 I L hV hF) (by omega),
    fun hL _ h => ⟨hL, by omega⟩⟩

theorem dpSet_n_nonempty_iff (I : Instance) (L : ℕ) (hL : 1 ≤ L) :
    (dpSet I L I.n).Nonempty ↔ Feasible I L := by
  rw [dp_invariant' I L hL I.n le_rfl]
  constructor
  · rintro ⟨_, lam, hlam, -⟩
    exact ⟨lam, (IsSchedule_iff_LegalPrefix I L lam).2 hlam⟩
  · rintro ⟨lam, hlam⟩
    exact ⟨_, lam, (IsSchedule_iff_LegalPrefix I L lam).1 hlam, rfl⟩

theorem clause_a : ∀ (I : Instance) (L : ℕ), I.Valid → 1 ≤ L →
    (Algorithm1Accepts I L ↔ Feasible I L) := by
  intro I L hV hL
  unfold Algorithm1Accepts
  constructor
  · rintro (h | h | ⟨-, h⟩)
    · exact feasible_of_n_zero I L h
    · exact ⟨_, identity_schedule I L h⟩
    · exact (dpSet_n_nonempty_iff I L hL).1 h
  · intro hF
    by_cases h0 : I.n = 0
    · exact Or.inl h0
    by_cases h1 : I.n ≤ L
    · exact Or.inr (Or.inl h1)
    refine Or.inr (Or.inr ⟨?_, (dpSet_n_nonempty_iff I L hL).2 hF⟩)
    have := theorem_6_4_eq_15 I L hV hF
    omega

end CutRankSched

open CutRankSched

theorem solution (I : Instance) (L : ℕ) :
    (I.n = 0 → Feasible I L) ∧
    (∀ h : I.n ≤ L, IsSchedule I L (fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩)) ∧
    (I.Valid → I.m * L < I.n → ¬ Feasible I L) ∧
    (1 ≤ L → I.n ≠ 0 → ¬ I.n ≤ L → 1 ≤ L ∧ L < I.n) :=
  CutRankSched.section_5_1_trivial_cases' I L
