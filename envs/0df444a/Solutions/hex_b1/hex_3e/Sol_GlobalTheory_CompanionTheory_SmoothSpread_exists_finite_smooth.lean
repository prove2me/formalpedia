-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SmoothSpread.exists_finite_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T14:01:28.529813+00:00
-- url     : https://prove2.me/submissions/79a4abe2-843d-468e-8c11-72ddb70c61d9

import Mathlib
import Definitions.hex_86.hex_12.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CubeTheorem_SchemeModels
import Definitions.hex_ca.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothSpreadsOut
import Theorems.hex_1b.hex_08.Thm_GlobalTheory_CompanionTheory_SmoothSpread_exists_witness
import Theorems.hex_f8.hex_cb.Thm_GlobalTheory_CompanionTheory_SmoothSpread_formallySmooth_of_witness
import Theorems.hex_69.hex_1b.Thm_GlobalTheory_CompanionTheory_SmoothSpread_span_range_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothSpread
variable {R₀ R B : Type} [CommRing R₀] [CommRing R] [CommRing B] [Algebra R₀ R] [Algebra R₀ B]
namespace GlobalTheory.CompanionTheory.SmoothSpread
theorem _root_.solution [Algebra.FinitePresentation R₀ B] [Algebra.Smooth R (R ⊗[R₀] B)] :
    ∃ s : Set R, s.Finite ∧ ∀ A : Subalgebra R₀ R, s ⊆ A → Algebra.Smooth A (A ⊗[R₀] B) := by
  classical
  let P := Algebra.Presentation.ofFinitePresentation R₀ B
  let Q := P.baseChange R
  obtain ⟨h, h1, h2⟩ := exists_witness Q
  simp_rw [span_range_sq] at h2
  simp_rw [Ideal.mem_span_range_iff_exists_fun] at h1 h2
  choose c hc using h1
  choose d hd using h2
  refine ⟨(⋃ i, ((h i).coeffs : Set R)) ∪ (⋃ i, ⋃ j, ((c i j).coeffs : Set R)) ∪
    (⋃ i, ⋃ j, ((d i j).coeffs : Set R)), ?_, fun A hA ↦ ?_⟩
  · refine .union (.union ?_ ?_) ?_
    · exact Set.finite_iUnion fun i ↦ Finset.finite_toSet _
    · exact Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ Finset.finite_toSet _
    · exact Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦ Finset.finite_toSet _
  let M {ι : Type} : MvPolynomial ι A →+* MvPolynomial ι R := MvPolynomial.map (algebraMap A R)
  have hM {ι : Type} : Function.Injective (M (ι := ι)) :=
    MvPolynomial.map_injective _ Subtype.val_injective
  have hMX {ι : Type} (i : ι) : M (X i) = (X i : MvPolynomial ι R) := MvPolynomial.map_X _ _
  have lift {ι : Type} (p : MvPolynomial ι R) (hp : (p.coeffs : Set R) ⊆ A) : ∃ q, M q = p := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx ↦ ?_
    exact ⟨⟨x, hp hx⟩, rfl⟩
  have hh' (i) : ∃ q, M q = h i := lift _ fun x hx ↦
    hA (.inl (.inl (Set.mem_iUnion.mpr ⟨i, hx⟩)))
  have hc' (i j) : ∃ q, M q = c i j := lift _ fun x hx ↦
    hA (.inl (.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hx⟩⟩)))
  have hd' (i j) : ∃ q, M q = d i j := lift _ fun x hx ↦
    hA (.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hx⟩⟩))
  choose h' hh' using hh'
  choose c' hc' using hc'
  choose d' hd' using hd'
  let Q' := P.baseChange A
  have hrel (j) : M (Q'.relation j) = Q.relation j := by
    simp [Q, Q', M, Algebra.Presentation.baseChange_relation, MvPolynomial.map_map,
      ← IsScalarTower.algebraMap_eq]
  have : Algebra.FormallySmooth A (A ⊗[R₀] B) := by
    refine formallySmooth_of_witness Q' h' (fun i ↦ ?_) (fun j ↦ ?_)
    · rw [Ideal.mem_span_range_iff_exists_fun]
      refine ⟨c' i, hM ?_⟩
      simp only [map_sum, map_mul, map_sub, hc', hrel, hh', hMX]
      exact hc i
    · rw [span_range_sq, Ideal.mem_span_range_iff_exists_fun]
      refine ⟨d' j, hM ?_⟩
      have hMa (q : MvPolynomial _ A) : M (aeval h' q) = aeval h (M q) := by
        induction q using MvPolynomial.induction_on with
        | C a => simp [M, MvPolynomial.algebraMap_apply]
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp =>
          simp only [map_mul, aeval_X, hp, hh', hMX]
      simp only [map_sum, map_mul, hd', hrel, hMa, hd j]
  exact ⟨inferInstance, inferInstance⟩
end GlobalTheory.CompanionTheory.SmoothSpread
