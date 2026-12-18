-- Prove2me | solution 1 for SpecBeyondKW.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:01:55.686202+00:00
-- url     : https://prove2.me/submissions/9fc5403c-adad-463d-bd93-23a58e333af3

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_ff.hex_bc.Def_SpecBeyondKW_Spectral
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr
import Theorems.hex_31.hex_74.Thm_SpecBeyondKW_lemma_5_4
import Theorems.hex_8f.hex_39.Thm_SpecBeyondKW_theorem_4_8

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder
open SpecBeyondKW MixedCloning.Optimal

/- Lemma 5.3 of Pelecanos, Spilecki, Tang and Wright, arXiv:2607.27117v1, p. 36.
The namespaces `B53M`, `B53F`, `B53C` reuse the variational eigenvalue lemmas of the accepted
proof of Lemma 5.4 (`SpecBeyondKW.lemma_5_4`); namespace `B53` adds the alignment estimate
(Eqs. (35)–(36)), the identification of the bucketing projector, its rank, and Items 1–2. -/

namespace B53M

open Matrix
open scoped Matrix

/-- The constraints are complex linear in the column being chosen.
Omitting the row at i leaves fewer equations than coordinates. -/
theorem meet {d : ℕ} (u v : Fin d → Fin d → ℂ) (i : Fin d) :
    ∃ w : Fin d → ℂ, (∑ j, ‖w j‖ ^ 2) = 1 ∧
      (∀ j : Fin d, i < j → star (u j) ⬝ᵥ w = 0) ∧
      (∀ j : Fin d, j < i → star (v j) ⬝ᵥ w = 0) := by
  classical
  let R : Matrix {j : Fin d // j ≠ i} (Fin d) ℂ :=
    Matrix.of fun j => star (if i < j.val then u j.val else v j.val)
  let T := R.mulVecLin
  have hcard : Fintype.card {j : Fin d // j ≠ i} < Fintype.card (Fin d) := by
    rw [Fintype.card_subtype]
    change _ < (Finset.univ : Finset (Fin d)).card
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    exact (Finset.mem_filter.mp (h (Finset.mem_univ i))).2 rfl
  have hk : ∃ z : Fin d → ℂ, z ≠ 0 ∧ T z = 0 := by
    by_contra! h
    have hi : Function.Injective T := by
      intro a b e
      by_contra hn
      apply h (a-b) (sub_ne_zero.mpr hn)
      rw [map_sub, e, sub_self]
    have hle := T.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Module.finrank_pi] at hle
    exact hcard.not_ge hle
  obtain ⟨z,hz,hT⟩ := hk
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! he
    exact hz (funext he)
  let s : ℝ := ∑ j, ‖z j‖ ^ 2
  have hs : 0 < s := Finset.sum_pos' (fun j _ => sq_nonneg ‖z j‖)
    ⟨k, Finset.mem_univ k, pow_pos (norm_pos_iff.mpr hk) _⟩
  let c : ℂ := ((Real.sqrt s)⁻¹ : ℝ)
  have hc : ‖c‖ ^ 2 = s⁻¹ := by
    rw [show c = (((Real.sqrt s)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hs.le]
  have hw : T (c • z) = 0 := by rw [map_smul, hT, smul_zero]
  refine ⟨c • z, ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, hc]
    exact inv_mul_cancel₀ hs.ne'
  · intro j hj
    have h := congrFun hw ⟨j,hj.ne'⟩
    change star (if i < j then u j else v j) ⬝ᵥ (c • z) = 0 at h
    rwa [if_pos hj] at h
  · intro j hj
    have h := congrFun hw ⟨j,hj.ne⟩
    change star (if i < j then u j else v j) ⬝ᵥ (c • z) = 0 at h
    rwa [if_neg hj.not_gt] at h

end B53M

namespace B53M

/-- Match the sorted Fin indexing of spec with Mathlib's eigenvector indices. -/
noncomputable def orderIndex (d : ℕ) : Fin d ≃ Fin d :=
  (finCongr (Fintype.card_fin d).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

theorem ordered {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : A.IsHermitian) (i : Fin d) :
    spec A i = h.eigenvalues (orderIndex d i) := by
  rw [spec, dif_pos h]
  simp [Matrix.IsHermitian.eigenvalues, orderIndex]

theorem basis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    ∃ u : Fin d → Fin d → ℂ, IsOrderedEigenbasis A u := by
  let e := orderIndex d
  refine ⟨fun i => h.eigenvectorBasis (e i), ?_, ?_⟩
  · intro i j
    have hu := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M (e i) (e j))
      h.eigenvectorUnitary.property.1
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply,
      h.eigenvectorUnitary_apply, dotProduct] using hu
  · intro i
    rw [ordered h]
    exact h.mulVec_eigenvectorBasis (e i)

theorem antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    Antitone (spec A) := by
  rw [spec, dif_pos h]
  exact fun _ _ hij => h.eigenvalues₀_antitone hij

theorem nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.PosSemidef)
    (i : Fin d) : 0 ≤ spec A i := by
  rw [ordered h.isHermitian]
  exact h.eigenvalues_nonneg _

theorem trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    (∑ i, spec A i) = A.trace.re := by
  calc
    _ = ∑ i, h.eigenvalues (orderIndex d i) :=
      Finset.sum_congr rfl fun i _ => ordered h i
    _ = ∑ i, h.eigenvalues i := Equiv.sum_comp (orderIndex d) h.eigenvalues
    _ = A.trace.re := by
      have ht := h.trace_eq_sum_eigenvalues
      simpa [Complex.re_sum] using (congrArg Complex.re ht).symm

end B53M

namespace B53M

end B53M

namespace B53F

open SpecBeyondKW Matrix
open scoped Matrix ComplexConjugate

lemma conj_pair {d : ℕ} (v w : Fin d → ℂ) :
    star (star v ⬝ᵥ w) = star w ⬝ᵥ v := by
  simp [dotProduct, star_sum, star_mul]

lemma conj_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem self_re {d : ℕ} (w : Fin d → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, conj_sq, Complex.ofReal_re]

theorem reconstruct {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (w : Fin d → ℂ) (i : Fin d) :
    w i = ∑ j, u j i * (star (u j) ⬝ᵥ w) := by
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => u j i
  have hU : Uᴴ * U = 1 := by
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hu a b
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hw : U *ᵥ (Uᴴ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
  exact congrFun hw.symm i

lemma vec_reconstruct {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) (i : Fin d) :
    (A *ᵥ w) i = ∑ j, (A *ᵥ u j) i * (star (u j) ⬝ᵥ w) := by
  calc
    _ = ∑ t, A i t * ∑ j, u j t * (star (u j) ⬝ᵥ w) :=
      Finset.sum_congr rfl fun t _ => congrArg (A i t * ·) (reconstruct hu w t)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

lemma diagonal_form {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) (a : Fin d → ℝ)
    (ha : ∀ j, A *ᵥ u j = (a j : ℂ) • u j) (w : Fin d → ℂ) :
    expect A w = ∑ j, a j * ‖star (u j) ⬝ᵥ w‖ ^ 2 := by
  have h : star w ⬝ᵥ (A *ᵥ w) =
      ∑ j, (a j : ℂ) * (star w ⬝ᵥ u j) * (star (u j) ⬝ᵥ w) := by
    calc
      _ = ∑ i, star (w i) * ∑ j, (A *ᵥ u j) i * (star (u j) ⬝ᵥ w) :=
        Finset.sum_congr rfl fun i _ =>
          congrArg (star (w i) * ·) (vec_reconstruct hu A w i)
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha]
        generalize (star (u j) ⬝ᵥ w) = c
        simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [expect, h, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← conj_pair, mul_assoc, conj_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem expansion {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {u : Fin d → Fin d → ℂ}
    (hu : IsOrderedEigenbasis A u) (w : Fin d → ℂ) :
    expect A w = ∑ j, spec A j * ‖star (u j) ⬝ᵥ w‖ ^ 2 :=
  diagonal_form hu.1 A (spec A) hu.2 w

theorem parseval {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (w : Fin d → ℂ) :
    (∑ j, ‖star (u j) ⬝ᵥ w‖ ^ 2) = ∑ j, ‖w j‖ ^ 2 := by
  have h := diagonal_form hu 1 (fun _ => 1) (by intro j; simp) w
  simpa only [expect, Matrix.one_mulVec, self_re, one_mul] using h.symm

end B53F

namespace B53F

open SpecBeyondKW Matrix
open scoped Matrix ComplexConjugate

/-- Subtract the eigenvalue in the last retained position. Positive
    differences are capped using the column bound, negative ones by zero. -/
lemma prefix_cap {d : ℕ} (z p : Fin d → ℝ) (hz : Antitone z)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (k : ℕ) (hk : k ≤ d) (hk0 : k ≠ 0)
    (ht : (∑ i, p i) = ∑ _i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (1:ℝ)) :
    (∑ i, z i * p i) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), z i := by
  let c := z ⟨k-1, by omega⟩
  have h : (∑ i, (z i - c) * p i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (z i - c) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i.val < k
    · rw [if_pos hi]
      have hle : c ≤ z i := hz (show i ≤ ⟨k-1,by omega⟩ from Fin.le_def.mpr (by simp; omega))
      exact mul_le_of_le_one_right (sub_nonneg.mpr hle) (h1 i)
    · rw [if_neg hi]
      have hle : z i ≤ c := hz (show (⟨k-1,by omega⟩ : Fin d) ≤ i from Fin.le_def.mpr (by simp; omega))
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (h0 i)
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [ht, Finset.mul_sum] at h
  simp only [mul_one] at h
  exact (sub_le_sub_iff_right _).mp h

theorem spec_anti {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    Antitone (spec A) := by
  intro i j hij
  rw [spec, dif_pos hA]
  exact hA.eigenvalues₀_antitone (Fin.le_def.mpr (Fin.le_def.mp hij))

lemma change_basis_mass {d : ℕ} {u v : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (i : Fin d) :
    (∑ j, ‖star (u j) ⬝ᵥ v i‖ ^ 2) = 1 := by
  rw [parseval hu, ← self_re, hv]
  simp

theorem bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {u v : Fin d → Fin d → ℂ}
    (hA : A.IsHermitian) (hu : IsOrderedEigenbasis A u)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (k : ℕ) (hk : k ≤ d) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), expect A (v i)) ≤
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), spec A i := by
  by_cases hk0 : k = 0
  · simp [hk0]
  let S := Finset.univ.filter (fun i : Fin d => i.val < k)
  let p (j : Fin d) : ℝ := ∑ i ∈ S, ‖star (u j) ⬝ᵥ v i‖ ^ 2
  have h0 (j : Fin d) : 0 ≤ p j :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 (j : Fin d) : p j ≤ 1 := by
    calc
      p j ≤ ∑ i, ‖star (u j) ⬝ᵥ v i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ i, ‖star (v i) ⬝ᵥ u j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← conj_pair, norm_star]
      _ = 1 := change_basis_mass hv hu.1 j
  have ht : (∑ j, p j) = ∑ _i ∈ S, (1:ℝ) := by
    unfold p
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => change_basis_mass hu.1 hv i
  calc
    _ = ∑ j, spec A j * p j := by
      simp_rw [expansion hu]
      rw [Finset.sum_comm]
      simp only [p, S, Finset.mul_sum]
    _ ≤ _ := prefix_cap (spec A) p (spec_anti hA) h0 h1 k hk hk0 ht

end B53F

namespace B53C

variable {d : ℕ} {v : Fin d → Fin d → ℂ} {k : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}

lemma projHerm (v : Fin d → Fin d → ℂ) (k : ℕ) : (topProj v k)ᴴ = topProj v k := by
  rw [topProj, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext a b
  simp [Matrix.conjTranspose_apply, MixedCloning.Optimal.pure, mul_comm]

lemma projApply (v : Fin d → Fin d → ℂ) (k : ℕ) (x : Fin d → ℂ) :
    topProj v k *ᵥ x = ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < k),
      (star (v j) ⬝ᵥ x) • v j := by
  rw [topProj, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  funext i
  simp only [MixedCloning.Optimal.pure, Matrix.mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply, Complex.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma on_basis (hv : IsOrderedEigenbasis B v) (j : Fin d) (hj : j.val < k) :
    topProj v k *ᵥ v j = v j := by
  rw [projApply, Finset.sum_eq_single_of_mem j (by simp [hj]), hv.1, if_pos rfl, one_smul]
  intro a _ ha
  rw [hv.1, if_neg ha, zero_smul]

lemma twice (hv : IsOrderedEigenbasis B v) (x : Fin d → ℂ) :
    topProj v k *ᵥ (topProj v k *ᵥ x) = topProj v k *ᵥ x := by
  rw [projApply v k x, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Matrix.mulVec_smul, on_basis hv _ (Finset.mem_filter.mp hj).2]

lemma high_fixed {u : Fin d → Fin d → ℂ} (hu : IsOrderedEigenbasis A u)
    (i : Fin d) (x : Fin d → ℂ) (hx : ∀ j : Fin d, i < j → star (u j) ⬝ᵥ x = 0)
    (h : ∀ j : Fin d, j ≤ i → B *ᵥ u j = u j) :
    B *ᵥ x = x := by
  have eqn : x = ∑ j, (star (u j) ⬝ᵥ x) • u j := by
    funext a
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      B53F.reconstruct hu.1 x a
  calc
    B *ᵥ x = B *ᵥ (∑ j, (star (u j) ⬝ᵥ x) • u j) := congrArg (B *ᵥ ·) eqn
    _ = _ := by
      rw [Matrix.mulVec_sum]
      refine Eq.trans ?_ eqn.symm
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul]
      rcases le_or_gt j i with hj|hj
      · rw [h j hj]
      · rw [hx _ hj, zero_smul, zero_smul]

lemma positive_fixed (hv : IsOrderedEigenbasis B v) {x : Fin d → ℂ}
    {t : ℝ} (ht : 0 < t)
    (he : (topProj v k * A * topProj v k) *ᵥ x = (t : ℂ) • x) :
    topProj v k *ᵥ x = x := by
  let P := topProj v k
  have e : P *ᵥ ((t : ℂ) • x) = (t : ℂ) • x := by
    rw [← he, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact twice hv _
  rw [Matrix.mulVec_smul] at e
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  exact (smul_right_injective _ ht') e

lemma proj_expect {x : Fin d → ℂ} (hx : topProj v k *ᵥ x = x) :
    expect (topProj v k * A * topProj v k) x = expect A x := by
  have h : star x ᵥ* topProj v k = star x := by
    simpa only [Matrix.star_mulVec, projHerm] using congrArg star hx
  rw [expect, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.dotProduct_mulVec, h]
  rfl

lemma proj_psd (hA : A.PosSemidef) (v : Fin d → Fin d → ℂ) (k : ℕ) :
    (topProj v k * A * topProj v k).PosSemidef := by
  simpa only [projHerm] using hA.mul_mul_conjTranspose_same (topProj v k)

end B53C

namespace B53C

variable {d n : ℕ} {k : ℕ} {v u : Fin d → Fin d → ℂ}
variable {A B : Matrix (Fin d) (Fin d) ℂ} {C : ℝ}

lemma high_ray (hA : A.IsHermitian) (hu : IsOrderedEigenbasis A u)
    (i : Fin d) (x : Fin d → ℂ) (hx : IsUnitVec x)
    (ho : ∀ j : Fin d, i < j → star (u j) ⬝ᵥ x = 0) :
    spec A i ≤ expect A x := by
  have h1 : (∑ j, ‖star (u j) ⬝ᵥ x‖ ^ 2) = 1 := (B53F.parseval hu.1 x).trans hx
  rw [B53F.expansion hu]
  calc
    _ = ∑ j, spec A i * ‖star (u j) ⬝ᵥ x‖ ^ 2 := by rw [← Finset.mul_sum, h1, mul_one]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases le_or_gt j i with h|h
      · exact mul_le_mul_of_nonneg_right (B53M.antitone hA h) (sq_nonneg _)
      · simp [ho j h]

lemma low_ray (hA : A.IsHermitian) (hu : IsOrderedEigenbasis A u)
    (i : Fin d) (x : Fin d → ℂ) (hx : IsUnitVec x)
    (ho : ∀ j : Fin d, j < i → star (u j) ⬝ᵥ x = 0) :
    expect A x ≤ spec A i := by
  have h1 : (∑ j, ‖star (u j) ⬝ᵥ x‖ ^ 2) = 1 := (B53F.parseval hu.1 x).trans hx
  rw [B53F.expansion hu]
  calc
    _ ≤ ∑ j, spec A i * ‖star (u j) ⬝ᵥ x‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases le_or_gt i j with h|h
      · exact mul_le_mul_of_nonneg_right (B53M.antitone hA h) (sq_nonneg _)
      · simp [ho j h]
    _ = _ := by rw [← Finset.mul_sum, h1, mul_one]

/-- Compression cannot increase an ordered eigenvalue of a positive matrix. -/
theorem interlace (hA : A.PosSemidef) (hv : IsOrderedEigenbasis B v)
    (k : ℕ) (i : Fin d) :
    spec (topProj v k * A * topProj v k) i ≤ spec A i := by
  let M := topProj v k * A * topProj v k
  change spec M i ≤ spec A i
  by_cases h : 0 < spec M i
  · have hM : M.IsHermitian := (proj_psd hA v k).isHermitian
    obtain ⟨z,hz⟩ := B53M.basis hM
    obtain ⟨u',hu'⟩ := B53M.basis hA.isHermitian
    obtain ⟨x,hx,hz',ha'⟩ := B53M.meet z u' i
    have fix : topProj v k *ᵥ x = x := by
      apply high_fixed hz i x hz'
      intro j hj
      exact positive_fixed hv (h.trans_le (B53M.antitone hM hj)) (hz.2 j)
    have hy := high_ray hM hz i x hx hz'
    exact hy.trans ((proj_expect (A := A) fix).le.trans (low_ray hA.isHermitian hu' i x hx ha'))
  · exact (le_of_not_gt h).trans (B53M.nonneg hA i)

lemma subtract (A B : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    expect (B - A) x = expect B x - expect A x := by
  rw [expect, expect, expect, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

end B53C

namespace B53C

variable {d k n : ℕ} {v u : Fin d → Fin d → ℂ}
variable {A B : Matrix (Fin d) (Fin d) ℂ} {C : ℝ}

lemma unit (hu : IsOrderedEigenbasis A u) (i : Fin d) : IsUnitVec (u i) := by
  rw [IsUnitVec, ← B53F.self_re, hu.1, if_pos rfl, Complex.one_re]

lemma eigen_expect (hu : IsOrderedEigenbasis A u) (i : Fin d) :
    expect A (u i) = spec A i := by
  simp only [expect, hu.2, dotProduct_smul, hu.1, if_true, smul_eq_mul, mul_one, Complex.ofReal_re]

end B53C



namespace B53

lemma four_point (x x' y y' : ℝ) (hx : x' ≤ x) (hy : y' ≤ y) :
    |x - y| + |x' - y'| ≤ |x - y'| + |x' - y| := by
  rcases le_total x y with h1 | h1 <;> rcases le_total x' y' with h2 | h2 <;>
  rcases le_total x y' with h3 | h3 <;> rcases le_total x' y with h4 | h4 <;>
  simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, h1, h2, h3, h4] <;> linarith

/-- The ℓ¹ rearrangement inequality: pairing two non-increasing sequences in order minimizes the
sum of absolute differences. -/
theorem rearr {n : ℕ} (a b : Fin n → ℝ) (ha : Antitone a) (hb : Antitone b) :
    ∀ τ : Equiv.Perm (Fin n), ∑ i, |a i - b i| ≤ ∑ i, |a i - b (τ i)| := by
  intro τ
  induction hm : (Finset.univ.filter fun i => τ i ≠ i).card using Nat.strong_induction_on
    generalizing τ with
  | _ m ih =>
  by_cases hfix : ∀ i, τ i = i
  · exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [hfix i])
  push Not at hfix
  set S := Finset.univ.filter fun i => τ i ≠ i with hS
  obtain ⟨i1, hi1⟩ := hfix
  have hSne : S.Nonempty := ⟨i1, by simp [hS, hi1]⟩
  set i₀ := S.min' hSne with hi₀def
  have hi₀ : τ i₀ ≠ i₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have hbelow : ∀ l, l < i₀ → τ l = l := by
    intro l hl
    by_contra h
    exact (not_le.mpr hl) (S.min'_le l (by simp [hS, h]))
  set j := τ.symm i₀ with hjdef
  have hj : τ j = i₀ := τ.apply_symm_apply i₀
  have hji : i₀ < j := by
    rcases lt_trichotomy j i₀ with h | h | h
    · exfalso
      have h' := hbelow j h
      rw [h'] at hj
      exact h.ne hj
    · exfalso; rw [h] at hj; exact hi₀ hj
    · exact h
  have hτi₀ : i₀ < τ i₀ := by
    rcases lt_trichotomy (τ i₀) i₀ with h | h | h
    · exfalso
      exact hi₀ (τ.injective (hbelow _ h))
    · exact absurd h hi₀
    · exact h
  let τ' : Equiv.Perm (Fin n) := (Equiv.swap i₀ j).trans τ
  have hτ'i₀ : τ' i₀ = i₀ := by simp [τ', Equiv.swap_apply_left, hj]
  have hτ'j : τ' j = τ i₀ := by simp [τ', Equiv.swap_apply_right]
  have hτ'o : ∀ x, x ≠ i₀ → x ≠ j → τ' x = τ x := by
    intro x h1 h2
    simp [τ', Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hne : i₀ ≠ j := hji.ne
  have h1 : ∑ i, |a i - b (τ' i)| ≤ ∑ i, |a i - b (τ i)| := by
    have hsplit : ∀ f : Fin n → ℝ, (∀ x, x ≠ i₀ ∧ x ≠ j → f x = 0) →
        ∑ x, f x = f i₀ + f j := fun f hf => Fintype.sum_eq_add i₀ j hne hf
    have key := hsplit (fun i => |a i - b (τ' i)| - |a i - b (τ i)|) (by
      intro x ⟨h1, h2⟩
      simp only [hτ'o x h1 h2, sub_self])
    rw [Finset.sum_sub_distrib] at key
    have h4 := four_point (a i₀) (a j) (b i₀) (b (τ i₀)) (ha hji.le) (hb hτi₀.le)
    simp only [hτ'i₀, hτ'j, hj] at key
    linarith
  have h2 : (Finset.univ.filter fun i => τ' i ≠ i).card < m := by
    rw [← hm]
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [hS]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_cases hx1 : x = i₀
      · rw [hx1] at hx; exact absurd hτ'i₀ hx
      by_cases hx2 : x = j
      · rw [hx2, hj]; exact hne
      · rwa [hτ'o x hx1 hx2] at hx
    · intro hsub
      have := hsub (S.min'_mem hSne)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this hτ'i₀
  exact (ih _ h2 τ' rfl).trans h1

end B53

namespace B53

variable {d : ℕ}

/-- An orthonormal family of vectors. -/
def ON (w : Fin d → Fin d → ℂ) : Prop := ∀ i j, star (w i) ⬝ᵥ w j = if i = j then 1 else 0

lemma gen_high {A : Matrix (Fin d) (Fin d) ℂ} {w : Fin d → Fin d → ℂ} {a : Fin d → ℝ}
    (hw : ON w) (ha : ∀ j, A *ᵥ w j = (a j : ℂ) • w j) (i : Fin d)
    (hai : ∀ j, j ≤ i → a i ≤ a j) (x : Fin d → ℂ) (hx : IsUnitVec x)
    (ho : ∀ j, i < j → star (w j) ⬝ᵥ x = 0) : a i ≤ expect A x := by
  have h1 : (∑ j, ‖star (w j) ⬝ᵥ x‖ ^ 2) = 1 := (B53F.parseval hw x).trans hx
  rw [B53F.diagonal_form hw A a ha x]
  calc a i = ∑ j, a i * ‖star (w j) ⬝ᵥ x‖ ^ 2 := by rw [← Finset.mul_sum, h1, mul_one]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases le_or_gt j i with h | h
      · exact mul_le_mul_of_nonneg_right (hai j h) (sq_nonneg _)
      · simp [ho j h]

lemma gen_low {A : Matrix (Fin d) (Fin d) ℂ} {w : Fin d → Fin d → ℂ} {a : Fin d → ℝ}
    (hw : ON w) (ha : ∀ j, A *ᵥ w j = (a j : ℂ) • w j) (i : Fin d)
    (hai : ∀ j, i ≤ j → a j ≤ a i) (x : Fin d → ℂ) (hx : IsUnitVec x)
    (ho : ∀ j, j < i → star (w j) ⬝ᵥ x = 0) : expect A x ≤ a i := by
  have h1 : (∑ j, ‖star (w j) ⬝ᵥ x‖ ^ 2) = 1 := (B53F.parseval hw x).trans hx
  rw [B53F.diagonal_form hw A a ha x]
  calc _ ≤ ∑ j, a i * ‖star (w j) ⬝ᵥ x‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rcases le_or_gt i j with h | h
        · exact mul_le_mul_of_nonneg_right (hai j h) (sq_nonneg _)
        · simp [ho j h]
    _ = a i := by rw [← Finset.mul_sum, h1, mul_one]

/-- A non-increasing eigenvalue list attached to an orthonormal eigenbasis is the sorted
spectrum. -/
theorem spec_eq {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) {w : Fin d → Fin d → ℂ}
    {a : Fin d → ℝ} (hw : ON w) (ha : ∀ j, A *ᵥ w j = (a j : ℂ) • w j) (hanti : Antitone a) :
    spec A = a := by
  obtain ⟨u, hu⟩ := B53M.basis hA
  funext i
  apply le_antisymm
  · obtain ⟨x, hx, h1, h2⟩ := B53M.meet u w i
    exact (B53C.high_ray hA hu i x hx h1).trans (gen_low hw ha i (fun j hj => hanti hj) x hx h2)
  · obtain ⟨x, hx, h1, h2⟩ := B53M.meet w u i
    exact (gen_high hw ha i (fun j hj => hanti hj) x hx h1).trans (B53C.low_ray hA hu i x hx h2)

lemma expect_add (A B : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    expect (A + B) x = expect A x + expect B x := by
  simp [expect, Matrix.add_mulVec, dotProduct_add]

lemma expect_conj {Q A : Matrix (Fin d) (Fin d) ℂ} (hQ : Qᴴ = Q) (x : Fin d → ℂ) :
    expect (Q * A * Q) x = expect A (Q *ᵥ x) := by
  have h : star x ᵥ* Q = star (Q *ᵥ x) := by rw [Matrix.star_mulVec, hQ]
  rw [expect, expect, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, h]

lemma expect_eigen {X : Matrix (Fin d) (Fin d) ℂ} {y : Fin d → ℂ} {t : ℝ}
    (h : X *ᵥ y = (t : ℂ) • y) : expect X y = t * ∑ i, ‖y i‖ ^ 2 := by
  rw [expect, h, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, B53F.self_re]

lemma expect_one (x : Fin d → ℂ) : expect (1 : Matrix (Fin d) (Fin d) ℂ) x = ∑ i, ‖x i‖ ^ 2 := by
  rw [expect, Matrix.one_mulVec, B53F.self_re]

lemma expect_zero_vec (A : Matrix (Fin d) (Fin d) ℂ) : expect A 0 = 0 := by
  simp [expect]

lemma expect_nonneg {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) (x : Fin d → ℂ) :
    0 ≤ expect A x :=
  (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1

lemma spec_le_one {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ) (j : Fin d) :
    spec ρ j ≤ 1 := by
  have hs : ∑ i, spec ρ i = 1 := by rw [B53M.trace hρ.1.isHermitian, hρ.2, Complex.one_re]
  calc spec ρ j ≤ ∑ i, spec ρ i :=
        Finset.single_le_sum (fun i _ => B53M.nonneg hρ.1 i) (Finset.mem_univ j)
    _ = 1 := hs

lemma expect_le_norm {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ)
    (y : Fin d → ℂ) : expect ρ y ≤ ∑ i, ‖y i‖ ^ 2 := by
  obtain ⟨u, hu⟩ := B53M.basis hρ.1.isHermitian
  rw [B53F.expansion hu, ← B53F.parseval hu.1 y]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_of_le_one_left (sq_nonneg _) (spec_le_one hρ j)

lemma sumsq_eq_zero {y : Fin d → ℂ} (h : ∑ i, ‖y i‖ ^ 2 ≤ 0) : y = 0 := by
  have h0 : ∀ i ∈ Finset.univ, ‖y i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp
      (le_antisymm h (Finset.sum_nonneg fun i _ => sq_nonneg _))
  funext i
  have := h0 i (Finset.mem_univ i)
  simpa using this

section proj

variable {v : Fin d → Fin d → ℂ} {k : ℕ}

lemma P_basis (hv : ON v) (j : Fin d) :
    topProj v k *ᵥ v j = if j.val < k then v j else 0 := by
  rw [B53C.projApply]
  split_ifs with hj
  · rw [Finset.sum_eq_single_of_mem j (by simp [hj]), hv, if_pos rfl, one_smul]
    intro a _ ha
    rw [hv, if_neg ha, zero_smul]
  · apply Finset.sum_eq_zero
    intro a ha
    have : a ≠ j := fun h => hj (h ▸ (Finset.mem_filter.mp ha).2)
    rw [hv, if_neg this, zero_smul]

lemma P_twice (hv : ON v) (x : Fin d → ℂ) :
    topProj v k *ᵥ (topProj v k *ᵥ x) = topProj v k *ᵥ x := by
  rw [B53C.projApply v k x, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Matrix.mulVec_smul, P_basis hv, if_pos (Finset.mem_filter.mp hj).2]

lemma P_idem (hv : ON v) : topProj v k * topProj v k = topProj v k := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, P_twice hv]

lemma vec_expand (hv : ON v) (x : Fin d → ℂ) : x = ∑ j, (star (v j) ⬝ᵥ x) • v j := by
  funext a
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
    B53F.reconstruct hv x a

lemma P_fix (hv : ON v) (x : Fin d → ℂ) (h : ∀ j : Fin d, k ≤ j.val → star (v j) ⬝ᵥ x = 0) :
    topProj v k *ᵥ x = x := by
  conv_rhs => rw [vec_expand hv x]
  rw [B53C.projApply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rfl
  · rw [h j (not_lt.mp hj), zero_smul]

lemma P_kill (hv : ON v) (x : Fin d → ℂ) (h : ∀ j : Fin d, j.val < k → star (v j) ⬝ᵥ x = 0) :
    topProj v k *ᵥ x = 0 := by
  rw [B53C.projApply]
  apply Finset.sum_eq_zero
  intro j hj
  rw [h j (Finset.mem_filter.mp hj).2, zero_smul]

end proj

lemma herm_conj {Q A : Matrix (Fin d) (Fin d) ℂ} (hQ : Qᴴ = Q) (hA : A.IsHermitian) :
    (Q * A * Q).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, hA.eq, Matrix.mul_assoc]

end B53


namespace B53

variable {d : ℕ}

/-- The alignment estimate (Item 3 of Lemma 5.3, Eqs. (35)–(36)): for a projector `P` onto the
first `k` vectors of an orthonormal basis, the sorted spectrum of the pinching
`PρP + (1-P)ρ(1-P)` is within `2·d_TV(spec(ρ)_{≤k}, spec(PρP)_{≤k})` of `spec ρ`. -/
theorem item3 {ρ Bm : Matrix (Fin d) (Fin d) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ)
    {v : Fin d → Fin d → ℂ} (hv' : IsOrderedEigenbasis Bm v) (k : ℕ) :
    dTV (spec (topProj v k * ρ * topProj v k + (1 - topProj v k) * ρ * (1 - topProj v k)))
        (spec ρ) ≤ 2 * dTVTop k (spec ρ) (spec (topProj v k * ρ * topProj v k)) := by
  have hv : ON v := hv'.1
  set P := topProj v k with hPdef
  set Q : Matrix (Fin d) (Fin d) ℂ := 1 - P with hQdef
  have hPh : Pᴴ = P := B53C.projHerm v k
  have hQh : Qᴴ = Q := by rw [hQdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hPP : P * P = P := P_idem hv
  have hPQ : P * Q = 0 := by rw [hQdef, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hQP : Q * P = 0 := by rw [hQdef, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have hQQ : Q * Q = Q := by rw [hQdef, Matrix.sub_mul, Matrix.one_mul, hPQ, sub_zero]
  have hQx : ∀ x, Q *ᵥ x = x - P *ᵥ x := fun x => by rw [hQdef, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hρH : ρ.IsHermitian := hρ.1.isHermitian
  set M := P * ρ * P + Q * ρ * Q with hMdef
  have hMH : M.IsHermitian := (herm_conj hPh hρH).add (herm_conj hQh hρH)
  have hPH : P.IsHermitian := hPh
  set N := M + P + P with hNdef
  have hNH : N.IsHermitian := (hMH.add hPH).add hPH
  have hexM : ∀ x, expect M x = expect ρ (P *ᵥ x) + expect ρ (Q *ᵥ x) := fun x => by
    rw [hMdef, expect_add, expect_conj hPh, expect_conj hQh]
  have hexN : ∀ x, expect N x = expect M x + expect P x + expect P x := fun x => by
    rw [hNdef, expect_add, expect_add]
  have hexP : ∀ x, P *ᵥ x = x → expect P x = ∑ i, ‖x i‖ ^ 2 := fun x hx => by
    rw [expect, hx, B53F.self_re]
  have hexP0 : ∀ x, P *ᵥ x = 0 → expect P x = 0 := fun x hx => by
    rw [expect, hx]; simp
  obtain ⟨w, hw⟩ := B53M.basis hNH
  have hwON : ON w := hw.1
  set lam := spec N with hlam
  -- eigenvalues of `N` on the first block are at least `2`
  have hbig : ∀ i : Fin d, i.val < k → 2 ≤ lam i := by
    intro i hi
    obtain ⟨x, hx, h1, h2⟩ := B53M.meet v w i
    have hPx : P *ᵥ x = x := P_fix hv x fun j hj => h1 j (Fin.lt_def.mpr (by omega))
    have hQx0 : Q *ᵥ x = 0 := by rw [hQx, hPx, sub_self]
    have hlow := B53C.low_ray hNH hw i x hx h2
    have he : expect N x = expect ρ x + 1 + 1 := by
      rw [hexN, hexM, hPx, hQx0, expect_zero_vec, hexP x hPx, hx, add_zero]
    have hnn := expect_nonneg hρ.1 x
    linarith
  -- eigenvalues of `N` on the second block are at most `1`
  have hsmall : ∀ i : Fin d, k ≤ i.val → lam i ≤ 1 := by
    intro i hi
    obtain ⟨x, hx, h1, h2⟩ := B53M.meet w v i
    have hPx : P *ᵥ x = 0 := P_kill hv x fun j hj => h2 j (Fin.lt_def.mpr (by omega))
    have hQx1 : Q *ᵥ x = x := by rw [hQx, hPx, sub_zero]
    have hhigh := B53C.high_ray hNH hw i x hx h1
    have he : expect N x = expect ρ x := by
      rw [hexN, hexM, hPx, hQx1, expect_zero_vec, hexP0 x hPx]; ring
    have hle := expect_le_norm hρ x
    rw [hx] at hle
    linarith
  have hNw : ∀ i, N *ᵥ w i = ((lam i : ℝ) : ℂ) • w i := hw.2
  -- the first-block eigenvectors lie in the range of `P`
  have hmemP : ∀ i : Fin d, i.val < k → P *ᵥ w i = w i := by
    intro i hi
    set y := Q *ᵥ w i with hy
    have hQN : Q * N = Q * ρ * Q := by
      simp only [hNdef, hMdef, Matrix.mul_add, ← Matrix.mul_assoc, hQP, hQQ, Matrix.zero_mul,
        zero_add, add_zero]
    have hey : (Q * ρ * Q) *ᵥ y = ((lam i : ℝ) : ℂ) • y := by
      have h1 : (Q * N) *ᵥ w i = ((lam i : ℝ) : ℂ) • y := by
        rw [← Matrix.mulVec_mulVec, hNw, Matrix.mulVec_smul]
      rw [hQN] at h1
      rw [← h1, hy, Matrix.mulVec_mulVec, Matrix.mul_assoc (Q * ρ) Q Q, hQQ]
    have hQy : Q *ᵥ y = y := by rw [hy, Matrix.mulVec_mulVec, hQQ]
    have h1 := expect_eigen hey
    rw [expect_conj hQh, hQy] at h1
    have h2 := expect_le_norm hρ y
    have h3 := hbig i hi
    have h4 : 0 ≤ ∑ j, ‖y j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h0 : y = 0 := sumsq_eq_zero (by nlinarith)
    have : w i - P *ᵥ w i = 0 := by rw [← hQx]; exact h0
    exact (sub_eq_zero.mp this).symm
  -- the second-block eigenvectors lie in the kernel of `P`
  have hmemQ : ∀ i : Fin d, k ≤ i.val → P *ᵥ w i = 0 := by
    intro i hi
    set y := P *ᵥ w i with hy
    have hPN : P * N = P * ρ * P + P + P := by
      simp only [hNdef, hMdef, Matrix.mul_add, ← Matrix.mul_assoc, hPQ, hPP, Matrix.zero_mul,
        zero_add, add_zero]
    have hey : (P * ρ * P + 1 + 1) *ᵥ y = ((lam i : ℝ) : ℂ) • y := by
      have h1 : (P * N) *ᵥ w i = ((lam i : ℝ) : ℂ) • y := by
        rw [← Matrix.mulVec_mulVec, hNw, Matrix.mulVec_smul]
      rw [hPN] at h1
      rw [← h1, hy, Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.add_mul,
        Matrix.mul_assoc (P * ρ) P P, hPP, Matrix.one_mul]
    have hPy : P *ᵥ y = y := by rw [hy, Matrix.mulVec_mulVec, hPP]
    have h1 := expect_eigen hey
    rw [expect_add, expect_add, expect_conj hPh, hPy, expect_one] at h1
    have h2 := expect_nonneg hρ.1 y
    have h3 := hsmall i hi
    have h4 : 0 ≤ ∑ j, ‖y j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    exact sumsq_eq_zero (by nlinarith)
  -- eigenvalues of `M`
  set c : Fin d → ℝ := fun i => if i.val < k then lam i - 2 else lam i with hc
  have hMw : ∀ i, M *ᵥ w i = ((c i : ℝ) : ℂ) • w i := by
    intro i
    have h := hNw i
    rw [hNdef, Matrix.add_mulVec, Matrix.add_mulVec] at h
    by_cases hi : i.val < k
    · rw [hmemP i hi] at h
      have : M *ᵥ w i = ((lam i : ℝ) : ℂ) • w i - w i - w i := by rw [← h]; abel
      rw [this, hc]
      simp only [if_pos hi]
      push_cast
      rw [sub_smul, two_smul]; abel
    · rw [hmemQ i (not_lt.mp hi), add_zero, add_zero] at h
      rw [h, hc]
      simp only [if_neg hi]
  -- spectrum of the first block
  set c' : Fin d → ℝ := fun i => if i.val < k then lam i - 2 else 0 with hc'
  have hc'anti : Antitone c' := by
    intro i j hij
    simp only [hc']
    have hl := B53M.antitone hNH hij
    by_cases hj : j.val < k
    · have hi : i.val < k := lt_of_le_of_lt (Fin.le_def.mp hij) hj
      rw [if_pos hi, if_pos hj]; linarith
    · rw [if_neg hj]
      by_cases hi : i.val < k
      · rw [if_pos hi]; linarith [hbig i hi]
      · rw [if_neg hi]
  have hA1w : ∀ i, (P * ρ * P) *ᵥ w i = ((c' i : ℝ) : ℂ) • w i := by
    intro i
    by_cases hi : i.val < k
    · have hQw : Q *ᵥ w i = 0 := by rw [hQx, hmemP i hi, sub_self]
      have hz : (Q * ρ * Q) *ᵥ w i = 0 := by
        rw [← Matrix.mulVec_mulVec, hQw, Matrix.mulVec_zero]
      have h := hMw i
      rw [hMdef, Matrix.add_mulVec, hz, add_zero] at h
      rw [h, hc, hc']
      simp only [if_pos hi]
    · have hz : (P * ρ * P) *ᵥ w i = 0 := by
        rw [← Matrix.mulVec_mulVec, hmemQ i (not_lt.mp hi), Matrix.mulVec_zero]
      rw [hz, hc']
      simp only [if_neg hi, Complex.ofReal_zero, zero_smul]
  have hspecA1 : spec (P * ρ * P) = c' :=
    spec_eq (herm_conj hPh hρH) hwON hA1w hc'anti
  -- spectrum of the pinching: sort `c`
  set σ := Tuple.sort (fun i => -c i) with hσ
  have hσmono := Tuple.monotone_sort (fun i => -c i)
  have hcanti : Antitone (c ∘ σ) := by
    intro i j hij
    have := hσmono hij
    simp only [Function.comp_apply] at this ⊢
    linarith
  have hwσ : ON (w ∘ σ) := by
    intro i j
    simp only [Function.comp_apply]
    rw [hwON]
    by_cases h : i = j
    · simp [h]
    · rw [if_neg (fun h' => h (σ.injective h')), if_neg h]
  have hMwσ : ∀ j, M *ᵥ (w ∘ σ) j = (((c ∘ σ) j : ℝ) : ℂ) • (w ∘ σ) j := fun j => hMw (σ j)
  have hspecM : spec M = c ∘ σ := spec_eq hMH hwσ hMwσ hcanti
  -- traces
  have htrM : M.trace = ρ.trace := by
    rw [hMdef, Matrix.trace_add, Matrix.trace_mul_comm (P * ρ) P, ← Matrix.mul_assoc, hPP,
      Matrix.trace_mul_comm (Q * ρ) Q, ← Matrix.mul_assoc Q Q ρ, hQQ, ← Matrix.trace_add,
      ← Matrix.add_mul, hQdef, add_sub_cancel, Matrix.one_mul]
  have hsumc : ∑ i, c i = ∑ i, spec ρ i := by
    have h1 : ∑ i, spec M i = M.trace.re := B53M.trace hMH
    rw [hspecM] at h1
    simp only [Function.comp_apply] at h1
    rw [Equiv.sum_comp σ c] at h1
    rw [h1, htrM, B53M.trace hρH]
  -- interlacing on both blocks
  set α := spec ρ with hα
  have hup : ∀ i : Fin d, i.val < k → c i ≤ α i := by
    intro i hi
    have h := B53C.interlace hρ.1 hv' k i
    rw [hspecA1] at h
    simpa [hc, hc', hi] using h
  obtain ⟨u, hu⟩ := B53M.basis hρH
  have hlo : ∀ i : Fin d, k ≤ i.val → α i ≤ c i := by
    intro i hi
    obtain ⟨x, hx, h1, h2⟩ := B53M.meet u w i
    have hPx : P *ᵥ x = 0 := by
      rw [vec_expand hwON x, Matrix.mulVec_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [Matrix.mulVec_smul]
      rcases lt_or_ge j i with hj | hj
      · rw [h2 j hj, zero_smul]
      · rw [hmemQ j (le_trans hi (Fin.le_def.mp hj)), smul_zero]
    have hQx1 : Q *ᵥ x = x := by rw [hQx, hPx, sub_zero]
    have hlow : expect M x ≤ c i := by
      refine gen_low hwON hMw i ?_ x hx h2
      intro j hj
      have hj' : ¬ j.val < k := not_lt.mpr (le_trans hi (Fin.le_def.mp hj))
      have hi' : ¬ i.val < k := not_lt.mpr hi
      simp only [hc, if_neg hj', if_neg hi']
      exact B53M.antitone hNH hj
    have he : expect M x = expect ρ x := by
      rw [hexM, hPx, hQx1, expect_zero_vec, zero_add]
    have hhigh := B53C.high_ray hρH hu i x hx h1
    linarith
  -- rearrangement and bookkeeping
  have hre := B53.rearr α (c ∘ σ) (B53M.antitone hρH) hcanti σ.symm
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hre
  have hsplit : ∀ f : Fin d → ℝ, ∑ i, f i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), f i +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < k), f i :=
    fun f => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have habs : ∑ i, |α i - c i| =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (α i - c i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < k), (c i - α i) := by
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      exact abs_of_nonneg (sub_nonneg.mpr (hup i (Finset.mem_filter.mp hi).2))
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr (hlo i (not_lt.mp (Finset.mem_filter.mp hi).2)))
  have hbal : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < k), (c i - α i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (α i - c i) := by
    have h1 := hsplit (fun i => c i - α i)
    rw [Finset.sum_sub_distrib, hsumc, sub_self] at h1
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h1 ⊢
    linarith
  have htop : dTVTop k α (spec (P * ρ * P)) =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (α i - c i) := by
    rw [dTVTop, hspecA1]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    have hcc : c' i = c i := by simp [hc, hc', hi']
    rw [hcc]
    exact abs_of_nonneg (sub_nonneg.mpr (hup i hi'))
  rw [htop, dTV, hspecM]
  have hsym : ∑ i, |(c ∘ σ) i - α i| = ∑ i, |α i - c (σ i)| :=
    Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
  rw [hsym]
  linarith

end B53


namespace B53

variable {d : ℕ}

lemma antitone_threshold (f : Fin d → ℝ) (hf : Antitone f) (B : ℝ) (i : Fin d) :
    B ≤ f i ↔ i.val < (Finset.univ.filter fun j => B ≤ f j).card := by
  constructor
  · intro h
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j => B ≤ f j := by
      intro j hj
      simp only [Finset.mem_Iic] at hj
      simp [h.trans (hf hj)]
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hsub : (Finset.univ.filter fun j => B ≤ f j) ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]
      by_contra hji
      rw [not_lt] at hji
      exact absurd (hj.trans (hf hji)) (not_le.mpr hlt)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- The ordered eigenbasis built from Mathlib's eigenvector basis. -/
def obasis {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) : Fin d → Fin d → ℂ :=
  fun i => h.eigenvectorBasis (B53M.orderIndex d i)

lemma obasis_ordered {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    IsOrderedEigenbasis A (obasis h) := by
  let e := B53M.orderIndex d
  refine ⟨?_, ?_⟩
  · intro i j
    have hu := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M (e i) (e j))
      h.eigenvectorUnitary.property.1
    simpa [obasis, e, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply,
      h.eigenvectorUnitary_apply, dotProduct] using hu
  · intro i
    rw [B53M.ordered h]
    exact h.mulVec_eigenvectorBasis (e i)

/-- The bucketing projector is the projector onto the top `k` vectors of the ordered eigenbasis,
`k` the number of sorted eigenvalues `≥ B`. -/
lemma bucket_eq {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) (B : ℝ) :
    bucketProj A B =
      topProj (obasis h) (Finset.univ.filter fun j => B ≤ spec A j).card := by
  rw [bucketProj, dif_pos h, topProj, Finset.sum_filter]
  rw [← Equiv.sum_comp (B53M.orderIndex d)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hth := antitone_threshold (spec A) (B53M.antitone h) B i
  rw [← B53M.ordered h i]
  by_cases hi : B ≤ spec A i
  · rw [if_pos hi, if_pos (hth.mp hi)]
    congr 1
  · rw [if_neg hi, if_neg (fun h' => hi (hth.mpr h'))]

lemma card_lt (k : ℕ) (hk : k ≤ d) :
    (Finset.univ.filter (fun i : Fin d => i.val < k)).card = k := by
  have h : (Finset.univ.filter (fun i : Fin d => i.val < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ h
      exact Fin.ext h
    · intro j hj
      have hjk := Finset.mem_range.mp hj
      exact ⟨⟨j, hjk.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
  rw [h, Finset.card_range]

lemma rank_topProj {v : Fin d → Fin d → ℂ} (hv : ON v) (k : ℕ) (hk : k ≤ d) :
    (topProj v k).rank = k := by
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a b => v b a
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => if i.val < k then 1 else 0
  have hUU : Uᴴ * U = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := hv a b
    simpa [U, dotProduct, Matrix.conjTranspose_apply] using this
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
  have hdet1 : IsUnit U.det := by
    have h := congrArg Matrix.det hUU'
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact IsUnit.of_mul_eq_one _ h
  have hdet2 : IsUnit Uᴴ.det := by
    have h := congrArg Matrix.det hUU
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact IsUnit.of_mul_eq_one _ h
  have heq : topProj v k = U * D * Uᴴ := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, topProj, Matrix.sum_apply, U, D, Matrix.of_apply,
      Matrix.conjTranspose_apply, Finset.sum_filter, MixedCloning.Optimal.pure]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [heq, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet2,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet1, Matrix.rank_diagonal, Fintype.card_subtype]
  have hf : (Finset.univ.filter fun i : Fin d => (if i.val < k then (1 : ℂ) else 0) ≠ 0) =
      Finset.univ.filter (fun i : Fin d => i.val < k) := by
    ext i
    simp
  rw [hf, card_lt k hk]

lemma amgm (C δ x : ℝ) (hC : 1 ≤ C) (hδ : 0 ≤ δ) (hx : 0 ≤ x) :
    C * Real.sqrt (δ * (x + δ)) ≤ 26 * C ^ 2 * δ + 0.01 * x := by
  have hs := Real.sqrt_nonneg (δ * (x + δ))
  have hs2 := Real.sq_sqrt (show 0 ≤ δ * (x + δ) by positivity)
  have hR : 0 ≤ 26 * C ^ 2 * δ + 0.01 * x := by positivity
  have hC0 : 0 ≤ C := by linarith
  have hCs : 0 ≤ C * Real.sqrt (δ * (x + δ)) := mul_nonneg hC0 hs
  have hC1 : 1 ≤ C ^ 2 := by nlinarith
  have hC4' : C ^ 2 ≤ C ^ 4 := by nlinarith
  have hC4 : C ^ 2 ≤ 100 * C ^ 4 := by nlinarith
  have key : (C * Real.sqrt (δ * (x + δ))) ^ 2 ≤ (26 * C ^ 2 * δ + 0.01 * x) ^ 2 := by
    rw [mul_pow, hs2]
    nlinarith [sq_nonneg (24 * C ^ 2 * δ - 0.01 * x), mul_nonneg (sub_nonneg.mpr hC4) (sq_nonneg δ),
      mul_nonneg (mul_nonneg (sq_nonneg C) hδ) hx]
  exact (pow_le_pow_iff_left₀ hCs hR (by norm_num)).mp key

lemma expect_smul_vec (A : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) (y : Fin d → ℂ) :
    expect A ((t : ℂ) • y) = t ^ 2 * expect A y := by
  simp only [expect, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
    smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

lemma rel_lin {C : ℝ} {n : ℕ} {ρ ρh : Matrix (Fin d) (Fin d) ℂ} (hC : 1 ≤ C)
    (hρ : ρ.PosSemidef) (hrel : RelErr C n ρ ρh) (y : Fin d → ℂ) :
    |expect (ρh - ρ) y| ≤ 26 * C ^ 2 * (d / n : ℝ) * (∑ i, ‖y i‖ ^ 2) + 0.01 * expect ρ y := by
  have hs2 : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hs2.eq_or_lt with h0 | hpos
  · have : y = 0 := sumsq_eq_zero h0.symm.le
    subst this
    simp [expect_zero_vec]
  · set s2 := ∑ i, ‖y i‖ ^ 2 with hs2def
    set s := Real.sqrt s2 with hsdef
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    have hss : s ^ 2 = s2 := Real.sq_sqrt hpos.le
    set yh := ((s⁻¹ : ℝ) : ℂ) • y with hyh
    have hunit : IsUnitVec yh := by
      unfold IsUnitVec
      simp only [hyh, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, ← Finset.mul_sum]
      rw [← hs2def, inv_pow, hss, inv_mul_cancel₀ hpos.ne']
    have h := hrel yh hunit
    have hδ : 0 ≤ (d / n : ℝ) := by positivity
    have hx : 0 ≤ expect ρ yh := expect_nonneg hρ yh
    have h2 := amgm C (d / n) (expect ρ yh) hC hδ hx
    have h3 := h.trans h2
    rw [hyh, expect_smul_vec, expect_smul_vec, abs_mul, abs_of_nonneg (sq_nonneg _)] at h3
    rw [inv_pow, hss] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_add, ← mul_assoc s2 (0.01 : ℝ),
      mul_comm s2 (0.01 : ℝ), mul_assoc (0.01 : ℝ), ← mul_assoc s2 s2⁻¹,
      mul_inv_cancel₀ hpos.ne', one_mul] at h4
    linarith

lemma mixEst_herm {r n : ℕ} (v : Fin d × Fin r → ℂ) : (mixEst n v).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, mixEst, ptrace2, gpsEst, MixedCloning.Optimal.pure, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, star_sum, smul_eq_mul, star_sub, star_mul',
    Complex.star_def, map_div₀, map_add, Complex.conj_natCast, map_inv₀, Complex.conj_conj]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  · ring
  · simp only [Prod.mk.injEq]
    split_ifs with h1 h2 h2 <;> simp_all

end B53


namespace B53

variable {d : ℕ}

section opn
open scoped Matrix.Norms.L2Operator MatrixOrder

lemma opNorm_le_of_expect {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x, expect X x ≤ c * ∑ i, ‖x i‖ ^ 2) : opNorm X ≤ c := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have hsq : ∀ z : Fin d → ℂ, ∑ i, ‖(R *ᵥ z) i‖ ^ 2 = expect X z := by
    intro z
    rw [hR, expect, Matrix.star_eq_conjTranspose, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, B53F.self_re]
  have hRn : ‖R‖ ≤ Real.sqrt c := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg c)
    intro x
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul hc]
    apply Real.sqrt_le_sqrt
    have h1 := h (WithLp.ofLp x)
    rw [← hsq] at h1
    exact h1
  unfold opNorm
  rw [hR, Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose_mul_self]
  calc ‖R‖ * ‖R‖ ≤ Real.sqrt c * Real.sqrt c :=
        mul_le_mul hRn hRn (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = c := Real.mul_self_sqrt hc

end opn

end B53


namespace B53

variable {d : ℕ}

lemma dot_P {v : Fin d → Fin d → ℂ} (hv : ON v) (k : ℕ) (j : Fin d) (x : Fin d → ℂ) :
    star (v j) ⬝ᵥ (topProj v k *ᵥ x) = if j.val < k then star (v j) ⬝ᵥ x else 0 := by
  rw [B53C.projApply, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, hv j]
  rw [Finset.sum_filter]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
      simp
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b.val < k
    · have : j ≠ b := fun h => hj (h ▸ hb)
      simp [hb, this]
    · simp [hb]

lemma dot_Q {v : Fin d → Fin d → ℂ} (hv : ON v) (k : ℕ) (j : Fin d) (x : Fin d → ℂ) :
    star (v j) ⬝ᵥ ((1 - topProj v k) *ᵥ x) = if j.val < k then 0 else star (v j) ⬝ᵥ x := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dot_P hv]
  split_ifs <;> simp

/-- The deterministic content of Lemma 5.3: under the relative error bound, the three bucketing
guarantees hold. -/
theorem core {n : ℕ} (hn : 0 < n) {ρ ρh : Matrix (Fin d) (Fin d) ℂ}
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hρh : ρh.IsHermitian) (hrel : RelErr 432 n ρ ρh)
    {B ε : ℝ} (hB0 : 0 < B) (hB1 : B < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : (d / n : ℝ) ≤ B * ε ^ 2 / 10 ^ 9) :
    opNorm ((1 - bucketProj ρh B) * ρ * (1 - bucketProj ρh B)) ≤ 1.1 * B ∧
      (((bucketProj ρh B).rank : ℝ) ≤ 1.1 / B ∧
        dTVTop (bucketProj ρh B).rank (spec ρh) (spec ρ) ≤ ε) ∧
      dTV (spec (bucketProj ρh B * ρ * bucketProj ρh B +
          (1 - bucketProj ρh B) * ρ * (1 - bucketProj ρh B))) (spec ρ) ≤ ε := by
  set v := obasis hρh with hvdef
  have hv : IsOrderedEigenbasis ρh v := obasis_ordered hρh
  have hvON : ON v := hv.1
  set k := (Finset.univ.filter fun j => B ≤ spec ρh j).card with hkdef
  have hbk : bucketProj ρh B = topProj v k := bucket_eq hρh B
  have hkd : k ≤ d := by
    calc k ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_filter_le _ _
      _ = d := by simp
  have hrank : (bucketProj ρh B).rank = k := by rw [hbk]; exact rank_topProj hvON k hkd
  rw [hrank, hbk]
  have hthr : ∀ i : Fin d, (B ≤ spec ρh i ↔ i.val < k) :=
    fun i => antitone_threshold _ (B53M.antitone hρh) B i
  set δ := (d / n : ℝ) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hrl : ∀ y, |expect (ρh - ρ) y| ≤ 26 * 432 ^ 2 * δ * (∑ i, ‖y i‖ ^ 2) + 0.01 * expect ρ y :=
    fun y => rel_lin (by norm_num : (1:ℝ) ≤ 432) hρ.1 hrel y
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hδB : δ ≤ B / 10 ^ 9 := by
    calc δ ≤ B * ε ^ 2 / 10 ^ 9 := hδ
      _ ≤ B * 1 / 10 ^ 9 := by gcongr
      _ = B / 10 ^ 9 := by ring
  set P := topProj v k with hPdef
  have hPh : Pᴴ = P := B53C.projHerm v k
  have hQh : (1 - P)ᴴ = 1 - P := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  -- Item 1
  have item1 : opNorm ((1 - P) * ρ * (1 - P)) ≤ 1.1 * B := by
    apply opNorm_le_of_expect
    · have := hρ.1.mul_mul_conjTranspose_same (1 - P)
      rwa [hQh] at this
    · positivity
    · intro x
      set y := (1 - P) *ᵥ x with hy
      rw [expect_conj hQh]
      have hdy : ∀ j, star (v j) ⬝ᵥ y = if j.val < k then 0 else star (v j) ⬝ᵥ x :=
        fun j => dot_Q hvON k j x
      have h1 : expect ρh y ≤ B * ∑ i, ‖y i‖ ^ 2 := by
        rw [B53F.expansion hv, ← B53F.parseval hvON y, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hdy j]
        split_ifs with hj
        · simp
        · have hlt : spec ρh j < B := lt_of_not_ge fun h => hj ((hthr j).mp h)
          exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
      have h2 : ∑ i, ‖y i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2 := by
        rw [← B53F.parseval hvON y, ← B53F.parseval hvON x]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hdy j]
        split_ifs
        · simp
        · exact le_rfl
      have h3 := hrl y
      rw [B53C.subtract] at h3
      have h4 := expect_nonneg hρ.1 y
      have hs0 : 0 ≤ ∑ i, ‖y i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have h5 := mul_le_mul_of_nonneg_right hδB hs0
      have h6 := mul_le_mul_of_nonneg_left h2 hB0.le
      have h7 := neg_abs_le (expect ρh y - expect ρ y)
      nlinarith
  -- Item 2a
  have hev : ∀ i : Fin d, i.val < k → B / 1.1 ≤ expect ρ (v i) := by
    intro i hi
    have hb := (hthr i).mpr hi
    have he := B53C.eigen_expect hv i
    have hu := B53C.unit hv i
    have h3 := hrl (v i)
    rw [B53C.subtract, he, show (∑ j, ‖v i j‖ ^ 2) = 1 from hu, mul_one] at h3
    have h7 := le_abs_self (spec ρh i - expect ρ (v i))
    have h4 := expect_nonneg hρ.1 (v i)
    have h8 : 26 * 432 ^ 2 * δ ≤ 26 * 432 ^ 2 * (B / 10 ^ 9) := by gcongr
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.1)]
    nlinarith
  have hsumev : ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), expect ρ (v i) ≤ 1 := by
    obtain ⟨u, hu⟩ := B53M.basis hρ.1.isHermitian
    have h := B53F.bound hρ.1.isHermitian hu hvON k hkd
    refine h.trans ?_
    have hs : ∑ i, spec ρ i = 1 := by
      rw [B53M.trace hρ.1.isHermitian, hρ.2, Complex.one_re]
    rw [← hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => B53M.nonneg hρ.1 i)
  have hk11 : (k : ℝ) ≤ 1.1 / B := by
    have h := Finset.sum_le_sum (s := Finset.univ.filter (fun i : Fin d => i.val < k))
      (fun i hi => hev i (Finset.mem_filter.mp hi).2)
    rw [Finset.sum_const, card_lt k hkd, nsmul_eq_mul] at h
    have h2 := h.trans hsumev
    rw [le_div_iff₀ hB0]
    have : (k : ℝ) * (B / 1.1) * 1.1 = k * B := by ring
    nlinarith
  -- Items 2b and 3 via Lemma 5.4
  have hsymm : dTVTop k (spec ρh) (spec ρ) = dTVTop k (spec ρ) (spec ρh) := by
    unfold dTVTop
    congr 1
    exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
  have h3' := item3 hρ hv k
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · have hz : ∀ a b : Fin d → ℝ, dTVTop k a b = 0 := by
      intro a b
      unfold dTVTop
      rw [Finset.sum_eq_zero]
      · simp
      · intro i hi
        exact absurd (Finset.mem_filter.mp hi).2 (by omega)
    refine ⟨item1, ⟨hk11, by rw [hz]; exact hε0.le⟩, ?_⟩
    rw [hz] at h3'
    linarith
  · have h54 := lemma_5_4 432 d n hn ρ ρh hρ hρh hrel k hk1 hkd v hv
    have e1 : dTVTop k (spec ρ) (spec ρh) ≤
        2 * 432 * (Real.sqrt (2 * k * d / n) + 2 * k * d / n) := h54.1
    have e3 : dTVTop k (spec ρ) (spec (P * ρ * P)) ≤
        2 * (2 * 432 * (Real.sqrt (2 * k * d / n) + 2 * k * d / n)) := h54.2.2
    have hkδ : (k : ℝ) * δ ≤ 1.1 / B * (B * ε ^ 2 / 10 ^ 9) :=
      mul_le_mul hk11 hδ hδ0 (by positivity)
    have hsimp : 1.1 / B * (B * ε ^ 2 / 10 ^ 9) = 1.1 * ε ^ 2 / 10 ^ 9 := by
      field_simp
    have htt : (2 * k * d / n : ℝ) = 2 * ((k : ℝ) * δ) := by rw [hδdef]; ring
    have htle : (2 * k * d / n : ℝ) ≤ 2.2 * ε ^ 2 / 10 ^ 9 := by rw [htt]; nlinarith
    have hsq : Real.sqrt (2 * k * d / n) ≤ ε / 10 ^ 4 := by
      have : (2 * k * d / n : ℝ) ≤ (ε / 10 ^ 4) ^ 2 := by
        rw [div_pow]; nlinarith
      calc Real.sqrt (2 * k * d / n) ≤ Real.sqrt ((ε / 10 ^ 4) ^ 2) := Real.sqrt_le_sqrt this
        _ = ε / 10 ^ 4 := Real.sqrt_sq (by positivity)
    have htε : (2 * k * d / n : ℝ) ≤ ε / 10 ^ 4 := by nlinarith
    have he : 2 * 432 * (Real.sqrt (2 * k * d / n) + 2 * k * d / n) ≤ ε / 4 := by nlinarith
    refine ⟨item1, ⟨hk11, ?_⟩, ?_⟩
    · rw [hsymm]; linarith
    · linarith

end B53

theorem solution :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (d r n : ℕ) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀)
      (B ε : ℝ), 0 < B → B < 1 → 0 < ε → ε < 1 → C₂ * d / (B * ε ^ 2) ≤ n →
      mixJoint d r n ψ₀ {p |
        opNorm ((1 - bucketProj (mixEst n p.2) B) * ρ * (1 - bucketProj (mixEst n p.2) B)) ≤
            1.1 * B ∧
          (((bucketProj (mixEst n p.2) B).rank : ℝ) ≤ 1.1 / B ∧
            dTVTop (bucketProj (mixEst n p.2) B).rank (spec (mixEst n p.2)) (spec ρ) ≤ ε) ∧
          dTV (spec (bucketProj (mixEst n p.2) B * ρ * bucketProj (mixEst n p.2) B +
              (1 - bucketProj (mixEst n p.2) B) * ρ * (1 - bucketProj (mixEst n p.2) B)))
            (spec ρ) ≤ ε} ≥ ENNReal.ofReal 0.99 := by
  refine ⟨10 ^ 9, by norm_num, ?_⟩
  intro d r n hrd ρ hρ ψ₀ hψ₀ B ε hB0 hB1 hε0 hε1 hn
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      exfalso
      have h2 := hρ.2
      simp [Matrix.trace] at h2
    · exact h
  have hpos : (0 : ℝ) < 10 ^ 9 * d / (B * ε ^ 2) := by positivity
  have hnpos : 0 < n := by exact_mod_cast hpos.trans_le hn
  have hδ : (d / n : ℝ) ≤ B * ε ^ 2 / 10 ^ 9 := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
    rw [div_le_iff₀ (by positivity)] at hn
    rw [div_le_div_iff₀ hn' (by norm_num)]
    linarith
  refine le_trans (theorem_4_8 d r n hnpos hrd ρ hρ ψ₀ hψ₀) (measure_mono ?_)
  intro p hp
  exact B53.core hnpos hρ (B53.mixEst_herm p.2) hp hB0 hB1 hε0 hε1 hδ
