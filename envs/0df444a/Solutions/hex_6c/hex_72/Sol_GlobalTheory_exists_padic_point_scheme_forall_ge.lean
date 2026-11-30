-- Prove2me | solution 1 for GlobalTheory.exists_padic_point_scheme_forall_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:09:32.705249+00:00
-- url     : https://prove2.me/submissions/e9b00b51-1a5a-468f-851d-f18f38ef25ff

import Mathlib
import Definitions.hex_57.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeEqBotOrMaximalIdealOfIsFieldAway
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_charZero_integralClosure_padicInt
import Theorems.hex_72.hex_1c.Thm_GlobalTheory_exists_padic_point_forall_ge
import Theorems.hex_b0.hex_48.Thm_GlobalTheory_finiteType_int_sections
import Theorems.hex_6b.hex_d0.Thm_GlobalTheory_charZero_sections_of_flat
import Theorems.hex_d5.hex_77.Thm_GlobalTheory_mem_primeIdealOf_iff_evaluation_eq_zero
import Theorems.hex_76.hex_51.Thm_GlobalTheory_apply_genericPoint_eq_of_charZero
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing TensorProduct
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory
theorem _root_.solution {Z : Scheme.{0}} [IsIntegral Z]
    (π : Z ⟶ Spec (.of ℤ)) [Flat π] [LocallyOfFiniteType π] {z : Z} (hz : IsClosed ({z} : Set Z))
    (hp : (p : Z.residueField z) = 0) (U : Z.Opens) (hU : (U : Set Z).Nonempty) :
    ∃ K₀ : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K₀ ∧
      ∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K], K₀ ≤ K →
        ∃ y : Spec (.of (integralClosure ℤ_[p] K)) ⟶ Z,
          y (closedPoint (integralClosure ℤ_[p] K)) = z ∧ y (genericPoint _) ∈ U ∧
            π (y (genericPoint _)) = genericPoint _ := by
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z) trivial
  haveI : Nonempty V := ⟨⟨z, hzV⟩⟩
  haveI := finiteType_int_sections π hV
  haveI := charZero_sections_of_flat π hV
  haveI := hV.primeIdealOf_isMaximal_of_isClosed ⟨z, hzV⟩ hz
  obtain ⟨x, hxU, hxV⟩ := nonempty_preirreducible_inter U.isOpen V.isOpen hU ⟨z, hzV⟩
  obtain ⟨f, hfU, hxf⟩ := hV.exists_basicOpen_le (V := U) ⟨x, hxU⟩ hxV
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hxf
  obtain ⟨K₀, hK₀, H⟩ := exists_padic_point_forall_ge (p := p)
    (hV.primeIdealOf ⟨z, hzV⟩).asIdeal
    ((mem_primeIdealOf_iff_evaluation_eq_zero hV hzV _).mpr (by simpa using hp)) hf
  refine ⟨K₀, hK₀, fun K _ h => ?_⟩
  obtain ⟨y, hy, hyf⟩ := H K h
  refine ⟨Spec.map (CommRingCat.ofHom y) ≫ hV.fromSpec, ?_, ?_, ?_⟩
  · refine (Scheme.Hom.comp_apply _ _ _).trans ?_
    exact (congrArg hV.fromSpec (PrimeSpectrum.ext hy)).trans (hV.fromSpec_primeIdealOf ⟨z, hzV⟩)
  · apply hfU
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage, hV.fromSpec_preimage_basicOpen,
      genericPoint_eq_bot_of_affine]
    exact hyf
  · haveI : CharZero (integralClosure ℤ_[p] K) := charZero_integralClosure_padicInt
    rw [← Scheme.Hom.comp_apply]
    exact apply_genericPoint_eq_of_charZero _
end GlobalTheory
