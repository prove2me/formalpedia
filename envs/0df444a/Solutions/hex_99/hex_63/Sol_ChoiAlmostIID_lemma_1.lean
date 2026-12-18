-- Prove2me | solution 1 for ChoiAlmostIID.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:05:41.663819+00:00
-- url     : https://prove2.me/submissions/95e71a89-aaac-4bdb-8f0b-602a3618ee47

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

open ChoiAlmostIID

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace L1

variable {a c : Type} [Fintype a] [DecidableEq a] [Fintype c] [DecidableEq c]

/-- The normalized vectorization as a linear map. -/
noncomputable def vecSitesL (n : ℕ) :
    Matrix (Fin n → c) (Fin n → a) ℂ →ₗ[ℂ] ((Fin n → c × a) → ℂ) where
  toFun := vecSites
  map_add' X Y := by funext z; simp [vecSites, mul_add]
  map_smul' r X := by funext z; simp [vecSites]; ring

private lemma permConj_apply' {n : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n → c) (Fin n → a) ℂ) (y : Fin n → c) (x : Fin n → a) :
    (permMat (c := c) π * M * (permMat (c := a) π)ᴴ) y x = M (y ∘ π) (x ∘ π) := by
  simp [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, ite_mul, mul_ite,
    Finset.sum_ite_eq']

private lemma permMat_mulVec' {n : ℕ} {e : Type} [Fintype e] [DecidableEq e]
    (π : Equiv.Perm (Fin n)) (f : (Fin n → e) → ℂ) :
    permMat (c := e) π *ᵥ f = fun x => f (x ∘ π) := by
  ext x
  simp [permMat, Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_eq']

private lemma vecSites_permConj {n : ℕ} (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n → c) (Fin n → a) ℂ) :
    vecSites (permMat (c := c) π * M * (permMat (c := a) π)ᴴ) =
      permMat (c := c × a) π *ᵥ vecSites M := by
  rw [permMat_mulVec']
  funext z
  simp only [vecSites, permConj_apply']
  rfl

private lemma sqrt_pow' (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : Real.sqrt (x ^ m) = Real.sqrt x ^ m := by
  rw [show x ^ m = (Real.sqrt x ^ m) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]]
  exact Real.sqrt_sq (by positivity)

private lemma sqrt_card_split {n m k : ℕ} (h : n = m + k) :
    ((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ) =
      ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) ^ m *
        ((Real.sqrt (Fintype.card (Fin k → a)) : ℝ) : ℂ) := by
  subst h
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [pow_add, Real.sqrt_mul (by positivity), sqrt_pow' _ (by positivity)]
  push_cast
  ring

private lemma sqrt_card_ne_zero [Nonempty a] (k : ℕ) :
    ((Real.sqrt (Fintype.card (Fin k → a)) : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
  exact_mod_cast Fintype.card_pos

/-- The vectorization of a block operator `V^{⊗m} ⊗ L` is `|V⟩⟩^{⊗m} ⊗ |L⟩⟩`. -/
private lemma vecSites_block {n m k : ℕ} (h : n = m + k) (V : Matrix c a ℂ)
    (L : Matrix (Fin k → c) (Fin k → a) ℂ) :
    vecSites (Matrix.of (fun y x =>
        (∏ i, V ((splitAt h c y).1 i) ((splitAt h a x).1 i)) *
          L (splitAt h c y).2 (splitAt h a x).2) : Matrix (Fin n → c) (Fin n → a) ℂ) =
      fun z => (∏ i, vec1 V ((splitAt h (c × a) z).1 i)) * vecSites L (splitAt h (c × a) z).2 := by
  funext z
  have e1 : ∀ i, V ((splitAt h c (fun j => (z j).1)).1 i) ((splitAt h a (fun j => (z j).2)).1 i) =
      V ((splitAt h (c × a) z).1 i).1 ((splitAt h (c × a) z).1 i).2 := fun i => rfl
  have e2 : L (splitAt h c (fun j => (z j).1)).2 (splitAt h a (fun j => (z j).2)).2 =
      L (fun j => ((splitAt h (c × a) z).2 j).1) (fun j => ((splitAt h (c × a) z).2 j).2) := rfl
  simp only [vecSites, vec1, Matrix.of_apply, e1, e2]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    sqrt_card_split h, mul_inv, inv_pow]
  ring

end L1

open L1 in
/-- Lemma 1, Eqs. (11)-(12), p. 7: vectorization identifies the operator defect set with the
vector defect set of `|V⟩⟩`, maps the spans onto each other, and carries `⟨·,·⟩_nHS` to the
Euclidean inner product. -/
theorem solution {a c : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype c] [DecidableEq c]
    [Nonempty c] (V : Matrix c a ℂ) (hV : IsIsometry V) (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) :
    vecSites '' opDefectSet n m V = defectSet n m (vec1 V) ∧
    vecSites '' (Submodule.span ℂ (opDefectSet n m V) : Set (Matrix (Fin n → c) (Fin n → a) ℂ)) =
      (Submodule.span ℂ (defectSet n m (vec1 V)) : Set ((Fin n → c × a) → ℂ)) ∧
    ∀ X ∈ Submodule.span ℂ (opDefectSet n m V), ∀ Y ∈ Submodule.span ℂ (opDefectSet n m V),
      star (vecSites X) ⬝ᵥ vecSites Y = nHS X Y := by
  have h1 : vecSites '' opDefectSet n m V = defectSet n m (vec1 V) := by
    ext v
    constructor
    · rintro ⟨K, ⟨k, h, π, L, rfl⟩, rfl⟩
      refine ⟨k, h, π, vecSites L, ?_⟩
      rw [vecSites_permConj, vecSites_block]
    · rintro ⟨k, h, π, ω, rfl⟩
      set s : ℂ := ((Real.sqrt (Fintype.card (Fin k → a)) : ℝ) : ℂ) with hs
      let L : Matrix (Fin k → c) (Fin k → a) ℂ := Matrix.of fun y x => s * ω (fun j => (y j, x j))
      have hL : vecSites L = ω := by
        funext w
        simp only [vecSites, L, Matrix.of_apply]
        rw [← hs, ← mul_assoc, inv_mul_cancel₀ (sqrt_card_ne_zero k), one_mul]
      refine ⟨_, ⟨k, h, π, L, rfl⟩, ?_⟩
      rw [vecSites_permConj, vecSites_block, hL]
  refine ⟨h1, ?_, ?_⟩
  · have := Submodule.map_span (vecSitesL (a := a) (c := c) n) (opDefectSet n m V)
    show (vecSitesL (a := a) (c := c) n) '' ↑(Submodule.span ℂ (opDefectSet n m V)) = _
    rw [← Submodule.map_coe, this]
    have h1' : ⇑(vecSitesL (a := a) (c := c) n) '' opDefectSet n m V = defectSet n m (vec1 V) := h1
    rw [h1']
  · intro X _ Y _
    let e : (Fin n → c × a) ≃ (Fin n → c) × (Fin n → a) :=
      { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun z => rfl
        right_inv := fun p => rfl }
    set s : ℂ := ((Real.sqrt (Fintype.card (Fin n → a)) : ℝ) : ℂ) with hs
    have hss : star s⁻¹ * s⁻¹ = ((Fintype.card (Fin n → a) : ℂ))⁻¹ := by
      rw [hs, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
      simp
    simp only [dotProduct, Pi.star_apply, vecSites, nHS, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← hs]
    calc ∑ z : Fin n → c × a, star (s⁻¹ * X (fun i => (z i).1) (fun i => (z i).2)) *
            (s⁻¹ * Y (fun i => (z i).1) (fun i => (z i).2))
        = ∑ z : Fin n → c × a, (fun p : (Fin n → c) × (Fin n → a) =>
            star (s⁻¹ * X p.1 p.2) * (s⁻¹ * Y p.1 p.2)) (e z) := rfl
      _ = ∑ p : (Fin n → c) × (Fin n → a), star (s⁻¹ * X p.1 p.2) * (s⁻¹ * Y p.1 p.2) :=
          Equiv.sum_comp e (fun p : (Fin n → c) × (Fin n → a) =>
            star (s⁻¹ * X p.1 p.2) * (s⁻¹ * Y p.1 p.2))
      _ = ∑ x : Fin n → a, ∑ y : Fin n → c, (star s⁻¹ * s⁻¹) * (star (X y x) * Y y x) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [star_mul]
          ring
      _ = _ := by
          rw [hss, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
