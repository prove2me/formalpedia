-- Prove2me | solution 1 for SymBoolFunc.small_component_root_count
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:50.162137+00:00
-- url     : https://prove2.me/submissions/bdbacd3a-bee6-4baf-bfae-31d56418dc6d

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Theorems.hex_be.hex_a1.Thm_SymBoolFunc_norm_det_add_le
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

namespace SymBoolFunc

open Polynomial Finset

variable {R : Type*} [CommRing R]

/-- The coefficient-vector recurrence at every integer position. -/
def TwoSidedRecurrence {d : ℕ} (y : ℤ → R) (c : Fin d → R) : Prop :=
  ∀ k : ℤ, (∑ j : Fin d, y (k + j.val) * c j) = y (k + d)

/-- The actual monic polynomial and the solved coefficient-vector convention agree. -/
theorem twoSidedPolynomialRecurrence_iff {y : ℤ → R} {P : R[X]} (hP : P.Monic) :
    TwoSidedPolynomialRecurrence y P ↔
      TwoSidedRecurrence y (fun j : Fin P.natDegree ↦ -P.coeff j.val) := by
  have hsum (k : ℤ) : P.sum (fun j a ↦ y (k + j) * a) =
      (∑ j : Fin P.natDegree, y (k + j.val) * P.coeff j.val) + y (k + P.natDegree) := by
    rw [← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _)
      (show P.degree < (P.natDegree + 1 : ℕ) from
        degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)),
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, coeff_natDegree, hP.leadingCoeff, mul_one]
  simp only [TwoSidedPolynomialRecurrence, TwoSidedRecurrence, hsum, mul_neg,
    Finset.sum_neg_distrib]
  exact forall_congr' (fun _ ↦ by constructor <;> intro h <;> linear_combination -h)

theorem map_twoSidedRecurrence_value {S : Type*} [CommRing S] (f : R →+* S)
    (y : ℤ → R) (P : R[X]) (k : ℤ) :
    f (P.sum (fun j a ↦ y (k + j) * a)) =
      (P.map f).sum (fun j a ↦ f (y (k + j)) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Polynomial.sum_fin (fun j a ↦ f (y (k + j)) * a) (fun _ ↦ mul_zero _)
      (degree_map_le.trans_lt hd)]
  simp only [map_sum, map_mul, coeff_map]

/-- Changing coefficient rings preserves a two-sided polynomial recurrence. -/
theorem TwoSidedPolynomialRecurrence.map {S : Type*} [CommRing S] {y : ℤ → R}
    {P : R[X]} (hy : TwoSidedPolynomialRecurrence y P) (f : R →+* S) :
    TwoSidedPolynomialRecurrence (fun k ↦ f (y k)) (P.map f) := by
  intro k
  rw [← map_twoSidedRecurrence_value, hy k, map_zero]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- A monic complex polynomial is the product of `(X - a)^{m_a}` over its distinct roots. -/
theorem monic_eq_prod_roots_pow {P : ℂ[X]} (hP : P.Monic) :
    P = ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
  classical
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    IsAlgClosed.card_roots_eq_natDegree]
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_congr rfl
  intro a _
  rw [count_roots]

theorem rootPart_eq_filter {P : ℂ[X]} (hP : P ≠ 0) (Z : Finset ℂ) :
    rootPart P Z =
      ∏ a ∈ P.roots.toFinset.filter (· ∈ Z), (X - C a) ^ P.rootMultiplicity a := by
  classical
  rw [rootPart]
  symm
  apply Finset.prod_subset
  · intro a ha; exact (Finset.mem_filter.mp ha).2
  · intro a haZ ha
    have hnot : ¬ P.IsRoot a := by
      intro hr; apply ha
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hr), haZ⟩
    rw [rootMultiplicity_eq_zero hnot, pow_zero]

theorem monic_eq_rootPart_mul_rootCompl {P : ℂ[X]} (hP : P.Monic) (Z : Finset ℂ) :
    P = rootPart P Z * rootCompl P Z := by
  classical
  rw [rootPart_eq_filter hP.ne_zero, rootCompl, Finset.sdiff_eq_filter,
    Finset.prod_filter_mul_prod_filter_not]
  exact monic_eq_prod_roots_pow hP

theorem monic_rootPart (P : ℂ[X]) (Z : Finset ℂ) : (rootPart P Z).Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _

theorem natDegree_rootPart (P : ℂ[X]) (Z : Finset ℂ) :
    (rootPart P Z).natDegree = ∑ a ∈ Z, P.rootMultiplicity a := by
  rw [rootPart, natDegree_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _]
  simp

/-- The defining property of components: the component on `Z` satisfies `rootPart P Z`,
the remainder satisfies `rootCompl P Z`, and these two properties determine it. -/
theorem seqComponent_spec {P : ℂ[X]} (hP : P.Monic) {y : ℤ → ℂ}
    (hy : TwoSidedPolynomialRecurrence y P) (Z : Finset ℂ) :
    TwoSidedPolynomialRecurrence (seqComponent P Z y) (rootPart P Z) ∧
      TwoSidedPolynomialRecurrence (y - seqComponent P Z y) (rootCompl P Z) ∧
      ∀ u : ℤ → ℂ, TwoSidedPolynomialRecurrence u (rootPart P Z) →
        TwoSidedPolynomialRecurrence (y - u) (rootCompl P Z) → u = seqComponent P Z y := by
  have hPZ := monic_eq_rootPart_mul_rootCompl hP Z
  set h := isCoprime_rootPart_rootCompl P Z
  set a := Classical.choose h
  set b := Classical.choose (Classical.choose_spec h)
  have hab : a * rootPart P Z + b * rootCompl P Z = 1 :=
    Classical.choose_spec (Classical.choose_spec h)
  have hy' : aeval sequenceShift P y = 0 := twoSidedPolynomialRecurrence_iff_aeval.mp hy
  have hcomp : seqComponent P Z y = aeval sequenceShift (b * rootCompl P Z) y := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [twoSidedPolynomialRecurrence_iff_aeval, hcomp, ← Module.End.mul_apply, ← map_mul,
      show rootPart P Z * (b * rootCompl P Z) = b * P by rw [mul_left_comm, ← hPZ], map_mul,
      Module.End.mul_apply, hy', map_zero]
  · have hsub : y - seqComponent P Z y = aeval sequenceShift (a * rootPart P Z) y := by
      have : aeval sequenceShift (a * rootPart P Z) y +
          aeval sequenceShift (b * rootCompl P Z) y = y := by
        rw [← LinearMap.add_apply, ← map_add, hab, map_one, Module.End.one_apply]
      rw [hcomp]; exact (eq_sub_of_add_eq this).symm
    rw [twoSidedPolynomialRecurrence_iff_aeval, hsub, ← Module.End.mul_apply, ← map_mul,
      show rootCompl P Z * (a * rootPart P Z) = a * P by
        rw [mul_left_comm, mul_comm (rootCompl P Z), ← hPZ], map_mul,
      Module.End.mul_apply, hy', map_zero]
  · intro u hu hyu
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hu hyu
    have h1 : u = aeval sequenceShift (b * rootCompl P Z) u := by
      have : aeval sequenceShift (a * rootPart P Z) u +
          aeval sequenceShift (b * rootCompl P Z) u = u := by
        rw [← LinearMap.add_apply, ← map_add, hab, map_one, Module.End.one_apply]
      rw [map_mul, Module.End.mul_apply, hu, map_zero, zero_add] at this
      exact this.symm
    have h2 : aeval sequenceShift (b * rootCompl P Z) (y - u) = 0 := by
      rw [map_mul, Module.End.mul_apply, hyu, map_zero]
    rw [map_sub, sub_eq_zero] at h2
    rw [hcomp, h1, h2]

/-- A sequence satisfying a monic polynomial `Q` has Hankel matrices of rank at most `deg Q`. -/
theorem rank_twoSidedHankel_le {y : ℤ → K} {Q : K[X]} (hQ : Q.Monic)
    (hy : TwoSidedPolynomialRecurrence y Q) (k : ℤ) (d : ℕ) :
    (twoSidedHankel y k d).rank ≤ Q.natDegree := by
  classical
  set e := Q.natDegree
  let row : ℕ → (Fin d → K) := fun i j ↦ y (k + i + j.val)
  set s : Finset (Fin d → K) := (Finset.range e).image row
  have hrec := (twoSidedPolynomialRecurrence_iff hQ).mp hy
  have hmem : ∀ i, row i ∈ Submodule.span K (s : Set (Fin d → K)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases hi : i < e
      · exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
      · have hrow : row i = ∑ l : Fin e, (-Q.coeff l.val) • row (i - e + l.val) := by
          funext j
          have h := hrec (k + ((i - e : ℕ) : ℤ) + j.val)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row]
          rw [show k + ((i - e : ℕ) : ℤ) + j.val + e = k + i + j.val by
            push_cast [Nat.cast_sub (not_lt.mp hi)]; ring] at h
          rw [← h]
          apply Finset.sum_congr rfl
          intro l _
          rw [mul_comm]
          congr 2
          push_cast [Nat.cast_sub (not_lt.mp hi)]
          ring
        rw [hrow]
        exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (ih _ (by omega))
  rw [Matrix.rank_eq_finrank_span_row]
  calc Module.finrank K (Submodule.span K (Set.range (twoSidedHankel y k d).row))
      ≤ Module.finrank K (Submodule.span K (s : Set (Fin d → K))) := by
        apply Submodule.finrank_mono
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hmem i.val
    _ ≤ s.card := finrank_span_finset_le_card s
    _ ≤ e := Finset.card_image_le.trans (by simp)

/-- Lemma `lem:nonsingular-hankel`, second part: if `Z` is a set of roots of total
multiplicity `k₀`, the component on the other roots has Hankel rank at most `d - k₀`. -/
theorem rank_twoSidedHankel_component_le {y : ℤ → ℂ} {P : ℂ[X]} (hP : IsMinimalPolynomial y P)
    (Z : Finset ℂ) (k : ℤ) :
    (twoSidedHankel (seqComponent P (P.roots.toFinset \ Z) y) k P.natDegree).rank ≤
      P.natDegree - ∑ a ∈ Z, P.rootMultiplicity a := by
  classical
  set W := P.roots.toFinset \ Z
  have h1 := rank_twoSidedHankel_le (monic_rootPart P W) (seqComponent_spec hP.1 hP.2.1 W).1 k
    P.natDegree
  refine h1.trans (le_of_eq ?_)
  rw [natDegree_rootPart]
  have hdeg : P.natDegree = ∑ a ∈ P.roots.toFinset, P.rootMultiplicity a := by
    conv_lhs => rw [monic_eq_prod_roots_pow hP.1]
    rw [natDegree_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _]
    simp
  have hZ : ∑ a ∈ Z, P.rootMultiplicity a =
      ∑ a ∈ P.roots.toFinset.filter (· ∈ Z), P.rootMultiplicity a := by
    symm
    apply Finset.sum_subset
    · intro a ha; exact (Finset.mem_filter.mp ha).2
    · intro a haZ ha
      apply rootMultiplicity_eq_zero
      intro hr; apply ha
      exact Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((mem_roots hP.1.ne_zero).mpr hr), haZ⟩
  rw [show W = P.roots.toFinset.filter (· ∉ Z) from Finset.sdiff_eq_filter _ _, hdeg, hZ,
    ← Finset.sum_filter_add_sum_filter_not P.roots.toFinset (· ∈ Z)]
  omega

/-- A polynomial of degree below `d` annihilating `y` vanishes if some `d × d` Hankel matrix of
`y` is nonsingular. -/
theorem eq_zero_of_twoSidedHankel_det_ne_zero {y : ℤ → K} {R : K[X]} {k : ℤ} {d : ℕ}
    (hdet : (twoSidedHankel y k d).det ≠ 0) (hR : TwoSidedPolynomialRecurrence y R)
    (hRd : R.degree < d) : R = 0 := by
  classical
  let g : Fin d → K := fun j ↦ R.coeff j.val
  have hg : (twoSidedHankel y k d).mulVec g = 0 := by
    funext i
    have h := hR (k + i)
    rw [← Polynomial.sum_fin (fun j a ↦ y (k + i + j) * a) (fun _ ↦ mul_zero _) hRd] at h
    simp only [Matrix.mulVec, dotProduct, twoSidedHankel, Matrix.of_apply, Pi.zero_apply, g]
    rw [← h]
  have hg0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hg
  ext j
  by_cases hj : j < d
  · have := congrFun hg0 ⟨j, hj⟩
    simpa [g] using this
  · rw [coeff_eq_zero_of_degree_lt (hRd.trans_le (by exact_mod_cast not_lt.mp hj)),
      coeff_zero]

/-- Minimality is preserved by an extension of the coefficient field. -/
theorem IsMinimalPolynomial.map {L : Type*} [Field L] (φ : K →+* L) {y : ℤ → K} {P : K[X]}
    (h : IsMinimalPolynomial y P) : IsMinimalPolynomial (fun k ↦ φ (y k)) (P.map φ) := by
  classical
  have hPm : (P.map φ).Monic := h.1.map φ
  refine ⟨hPm, h.2.1.map φ, ?_⟩
  intro Q hQ
  by_cases hd : P.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero h.1 hd, Polynomial.map_one]; exact one_dvd _
  have hdeg : (P.map φ).natDegree = P.natDegree := natDegree_map_eq_of_injective φ.injective P
  have hRrec : TwoSidedPolynomialRecurrence (fun k ↦ φ (y k)) (Q %ₘ P.map φ) := by
    have hsplit := modByMonic_add_div Q (P.map φ)
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ ⊢
    have hP' := twoSidedPolynomialRecurrence_iff_aeval.mp (h.2.1.map φ)
    rw [← hsplit, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply] at hQ
    have hcomm : aeval sequenceShift (P.map φ) (aeval sequenceShift (Q /ₘ P.map φ)
        (fun k ↦ φ (y k))) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hP',
        map_zero]
    rw [hcomm, add_zero] at hQ
    exact hQ
  have hdet : (twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree).det ≠ 0 := by
    have h0 := twoSidedHankel_det_ne_zero h (Nat.one_le_iff_ne_zero.mpr hd) 0
    have hmap : twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree =
        (twoSidedHankel y 0 P.natDegree).map φ := by
      ext i j; simp [twoSidedHankel]
    have := RingHom.map_det φ (twoSidedHankel y 0 P.natDegree)
    rw [hmap, show (twoSidedHankel y 0 P.natDegree).map φ =
      φ.mapMatrix (twoSidedHankel y 0 P.natDegree) from rfl, ← this]
    exact (map_ne_zero φ).mpr h0
  have hR0 := eq_zero_of_twoSidedHankel_det_ne_zero hdet hRrec
    (by rw [← hdeg]; exact (degree_modByMonic_lt Q hPm).trans_le degree_le_natDegree)
  exact (modByMonic_eq_zero_iff_dvd hPm).mp hR0

/-- Complementary components add up to the sequence. -/
theorem sub_seqComponent {P : ℂ[X]} (hP : P.Monic) {y : ℤ → ℂ}
    (hy : TwoSidedPolynomialRecurrence y P) (Z : Finset ℂ) :
    y - seqComponent P Z y = seqComponent P (P.roots.toFinset \ Z) y := by
  classical
  set W := P.roots.toFinset \ Z
  obtain ⟨h1, h2, _⟩ := seqComponent_spec hP hy Z
  obtain ⟨_, _, huniq⟩ := seqComponent_spec hP hy W
  apply huniq
  · exact h2
  · have hW : rootCompl P W = rootPart P Z := by
      rw [rootCompl, rootPart_eq_filter hP.ne_zero Z]
      apply Finset.prod_congr _ (fun _ _ ↦ rfl)
      ext a
      simp [W]
    rw [sub_sub_cancel, hW]
    exact h1

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem signWord_eq_one_or {n : ℕ} (F : Profile n) {k : ℤ} (h0 : 0 ≤ k) (hn : k ≤ n) :
    signWord F k = 1 ∨ signWord F k = -1 := by
  have hk : 0 ≤ k ∧ k.toNat ≤ n := ⟨h0, by omega⟩
  simp only [signWord, hk, and_self, dite_true]
  cases F ⟨k.toNat, by omega⟩ <;> simp [boolValue]

theorem CentralData.minimal_complex (C : CentralData S) : IsMinimalPolynomial C.yc C.Pc := by
  have := C.minimal.map (algebraMap ℚ ℂ)
  have h1 : C.yc = fun k ↦ algebraMap ℚ ℂ (C.y k) := by
    funext k; simp [CentralData.yc]
  rw [h1]; exact this

theorem sum_rootMultiplicity_le (P : ℂ[X]) (hP : P.Monic) (Z : Finset ℂ) :
    ∑ a ∈ Z, P.rootMultiplicity a ≤ P.natDegree := by
  rw [← natDegree_rootPart]
  exact natDegree_le_of_dvd ⟨rootCompl P Z, monic_eq_rootPart_mul_rootCompl hP Z⟩ hP.ne_zero

/-- Corollary `cor:small-component-root-count`, first part: if the component of `y` on a set
`𝒵` of roots of total multiplicity `k ≥ 1` has modulus at most `ε ≤ 1` at `2d - 1`
consecutive integers of `I`, then `1 ≤ (4√d)^d ε^k`, hence `k log(1/ε) ≤ d log(4√d)`. -/
theorem small_component_root_count__sol (C : CentralData S) (W : WorkingBlock C) (Z : Finset ℂ)
    (_hk : 1 ≤ ∑ a ∈ Z, C.Pc.rootMultiplicity a) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (b : ℤ)
    (hb : (W.t : ℤ) < b) (hb' : b + 2 * C.d - 2 < (n : ℤ) - W.t)
    (hsmall : ∀ i : ℕ, i < 2 * C.d - 1 → ‖seqComponent C.Pc Z C.yc (b + i)‖ ≤ ε) :
    1 ≤ (4 * Real.sqrt C.d) ^ C.d * ε ^ (∑ a ∈ Z, C.Pc.rootMultiplicity a) ∧
      (∑ a ∈ Z, C.Pc.rootMultiplicity a : ℝ) * Real.log (1 / ε) ≤
        C.d * Real.log (4 * Real.sqrt C.d) := by
  classical
  have hmin := C.minimal_complex
  have hPd : C.Pc.natDegree = C.d := by
    simp only [CentralData.Pc, CentralData.d]
    exact natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective _
  set d := C.d with hd
  set k := ∑ a ∈ Z, C.Pc.rootMultiplicity a with hkdef
  have hkd : k ≤ d := by rw [← hPd]; exact sum_rootMultiplicity_le _ hmin.1 Z
  have hd1 : 1 ≤ d := C.degree_pos
  -- the integer Hankel matrix
  set H := twoSidedHankel C.yc b d with hH
  have hHdet : H.det ≠ 0 := by
    have := twoSidedHankel_det_ne_zero hmin (by rw [hPd]; exact hd1) b
    rwa [hPd] at this
  have hagree : ∀ m : ℕ, m ≤ 2 * d - 2 → C.yc (b + m) = S.Z (b + m) := by
    intro m hm
    apply W.agree <;> omega
  have hHint : H = (Matrix.of fun i j : Fin d ↦ signWord S.F (b + i.val + j.val)).map
      (Int.castRingHom ℂ) := by
    ext i j
    simp only [hH, twoSidedHankel, Matrix.of_apply, Matrix.map_apply, eq_intCast]
    have := hagree (i.val + j.val) (by omega)
    push_cast at this
    rw [add_assoc, this]; simp [Standing.Z]
  have hdet1 : 1 ≤ ‖H.det‖ := by
    rw [hHint, show (Matrix.of fun i j : Fin d ↦ signWord S.F (b + i.val + j.val)).map
      (Int.castRingHom ℂ) = (Int.castRingHom ℂ).mapMatrix
        (Matrix.of fun i j : Fin d ↦ signWord S.F (b + i.val + j.val)) from rfl,
      ← RingHom.map_det] at hHdet ⊢
    simp only [eq_intCast, Complex.norm_intCast] at hHdet ⊢
    have hne : (Matrix.of fun i j : Fin d ↦ signWord S.F (b + i.val + j.val)).det ≠ 0 := by
      intro h0; apply hHdet; rw [h0, Int.cast_zero]
    exact_mod_cast Int.one_le_abs hne
  -- the decomposition `H = A + E`
  have hsplit : ∀ m, C.yc m = seqComponent C.Pc (C.Pc.roots.toFinset \ Z) C.yc m +
      seqComponent C.Pc Z C.yc m := by
    intro m
    have := congrFun (sub_seqComponent hmin.1 hmin.2.1 Z) m
    simp only [Pi.sub_apply] at this
    rw [← this]; ring
  set A := twoSidedHankel (seqComponent C.Pc (C.Pc.roots.toFinset \ Z) C.yc) b d
  set E := twoSidedHankel (seqComponent C.Pc Z C.yc) b d
  have hHAE : H = A + E := by
    ext i j; simp only [hH, A, E, twoSidedHankel, Matrix.of_apply, Matrix.add_apply, hsplit]
  have hrank : A.rank ≤ d - k := by
    have := rank_twoSidedHankel_component_le hmin Z b
    rwa [hPd] at this
  have hE : ∀ i j, ‖E i j‖ ≤ ε := by
    intro i j
    have := hsmall (i.val + j.val) (by omega)
    simpa [E, twoSidedHankel, add_assoc] using this
  have hA : ∀ i j, ‖A i j‖ ≤ 2 := by
    intro i j
    have h1 := hagree (i.val + j.val) (by omega)
    have h2 : ‖C.yc (b + (i.val + j.val : ℕ))‖ = 1 := by
      rw [h1]
      have hs := signWord_eq_one_or S.F (k := b + (i.val + j.val : ℕ)) (by omega) (by omega)
      simp only [Standing.Z]
      rcases hs with h | h <;> rw [h] <;> simp
    have h3 := hE i j
    have hAij : A i j = C.yc (b + (i.val + j.val : ℕ)) - E i j := by
      simp only [A, E, twoSidedHankel, Matrix.of_apply]
      rw [show b + ((i.val + j.val : ℕ) : ℤ) = b + i.val + j.val by push_cast; ring, hsplit]
      ring
    rw [hAij]
    calc ‖C.yc (b + (i.val + j.val : ℕ)) - E i j‖ ≤ ‖C.yc (b + (i.val + j.val : ℕ))‖ + ‖E i j‖ :=
          norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hbound := norm_det_add_le hkd A E hrank hε.le hε1 hA hE
  rw [← hHAE] at hbound
  have hmain : 1 ≤ (4 * Real.sqrt d) ^ d * ε ^ k := hdet1.trans hbound
  refine ⟨hmain, ?_⟩
  have hpos : 0 < (4 * Real.sqrt d) ^ d := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd1)
    positivity
  have hlog := Real.log_le_log (by norm_num) hmain
  rw [Real.log_one, Real.log_mul hpos.ne' (by positivity), Real.log_pow, Real.log_pow] at hlog
  rw [one_div, Real.log_inv]
  have hkc : (k : ℝ) = ∑ a ∈ Z, (C.Pc.rootMultiplicity a : ℝ) := by rw [hkdef]; push_cast; rfl
  rw [← hkc]
  linarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.small_component_root_count__sol := @SymBoolFunc.small_component_root_count__sol
