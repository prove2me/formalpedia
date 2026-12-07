-- Prove2me | solution 1 for GlobalTheory.CrysEval.evE_frob2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:13:02.514672+00:00
-- url     : https://prove2.me/submissions/9800e78f-d1fc-4fc2-ae9b-2b52f806e315

import Mathlib
import Definitions.hex_b4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomExtDense
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedTwoVariableSubringSubsetGeneratorSetStatement
import Definitions.hex_1d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobMemPPSetCongrStatement
import Definitions.hex_04.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittPowerSeriesMemDividedPowerSeriesGeStatement
import Definitions.hex_a9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TaylorShiftFrobeniusMemDividedTwoVariableGeneratStatement
import Definitions.hex_d7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorialMulCoeffMemDividedPowerSeriesSubringStatement
import Definitions.hex_0a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdPolyEvaluationOfMemDividedTwoVariableSetStatement
import Definitions.hex_05.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPolynomialApproxDividedTwoVariableSetStatement
import Definitions.hex_ca.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineEvalRingHomFrobeniusTaylor
import Theorems.hex_b5.hex_57.Thm_GlobalTheory_CrysEval_evE_iotaD
import Theorems.hex_9a.hex_b3.Thm_GlobalTheory_CrysEval_evE_of_eq
import Theorems.hex_8c.hex_a3.Thm_GlobalTheory_CrysEval_fP_C
import Theorems.hex_b4.hex_67.Thm_GlobalTheory_CrysEval_fP_X
import Theorems.hex_84.hex_6b.Thm_GlobalTheory_CrysEval_frobenius_teich_mul
import Theorems.hex_a0.hex_48.Thm_GlobalTheory_CrysEval_frobenius_teich
import Theorems.hex_e9.hex_20.Thm_GlobalTheory_CrysEval_evE_ext
import Theorems.hex_8a.hex_6f.Thm_GlobalTheory_CrysEval_bivariateFrobenius_bivariateEmbedding_CC
import Theorems.hex_b3.hex_04.Thm_GlobalTheory_CrysEval_bivariateFrobenius_bivariateEmbedding_CX
import Theorems.hex_08.hex_62.Thm_GlobalTheory_CrysEval_bivariateFrobenius_bivariateEmbedding_X
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysEval
variable {l : ℕ} [hl : Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O)
variable (ϖ : PiSys l e) (g : ↥(GK (ϖ.field a)))
variable (sh : K⟦X⟧ →+* K⟦X⟧⟦X⟧)
  (hsh : ∀ (f : K⟦X⟧) (i : ℕ), (i.factorial : K⟦X⟧) * coeff i (sh f) = (PowerSeries.derivative K)^[i] f)
  (φ₂ : K⟦X⟧⟦X⟧ →+* K⟦X⟧⟦X⟧) (hφC : ∀ f : K⟦X⟧, φ₂ (PowerSeries.C f) = PowerSeries.C (frob K l f))
  (hφsh : ∀ f : K⟦X⟧, φ₂ (sh f) = sh (frob K l f))
include hsh hφC hφsh
namespace GlobalTheory.CrysEval
theorem _root_.solution : (evE t ϖ g).comp ((frob2 φ₂).restrict (PPd t K e) (PPd t K e)
    fun _ hF => bivariateFrobenius_mem_dividedSubring t sh hsh φ₂ hφC hφsh hF) = (frobC l).toRingHom.comp (evE t ϖ g) := by
  refine evE_ext t _ _ fun b => ?_
  have key : ∀ b b' : Bp l a, frob2 φ₂ (iotaP K t b) = iotaP K t b' →
      fP a ϖ (g : GQ l) b' = frobC l (fP a ϖ (g : GQ l) b) →
      ((evE t ϖ g).comp ((frob2 φ₂).restrict (PPd t K e) (PPd t K e)
        fun _ hF => bivariateFrobenius_mem_dividedSubring t sh hsh φ₂ hφC hφsh hF)) (iotaD K t b) =
      ((frobC l).toRingHom.comp (evE t ϖ g)) (iotaD K t b) := fun b b' h1 h2 => by
    have hm : frob2 φ₂ (iotaP K t b) ∈ PPd t K e :=
      bivariateFrobenius_mem_dividedSubring t sh hsh φ₂ hφC hφsh (Subring.subset_closure (iotaP_mem t b))
    change evE t ϖ g ⟨frob2 φ₂ (iotaP K t b), hm⟩ = frobC l (evE t ϖ g (iotaD K t b))
    rw [evE_of_eq t ϖ g hm b' h1, evE_iotaD, h2]
  let H₁ := ((evE t ϖ g).comp ((frob2 φ₂).restrict (PPd t K e) (PPd t K e)
    fun _ hF => bivariateFrobenius_mem_dividedSubring t sh hsh φ₂ hφC hφsh hF)).comp (iotaD K t)
  let H₂ := ((frobC l).toRingHom.comp (evE t ϖ g)).comp (iotaD K t)
  have hC : H₁.comp Polynomial.C = H₂.comp Polynomial.C := by
    refine Polynomial.ringHom_ext (fun w => ?_) ?_
    · refine key _ _ (bivariateFrobenius_bivariateEmbedding_CC t sh hsh φ₂ hφC hφsh w) ?_
      rw [fP_C, fP_C, Polynomial.coe_C, Polynomial.coe_C, PiSys.ev_C, PiSys.ev_C, wA_sigma,
        GlobalTheory.AcrisPrism.frobC_ainfToAcris]
    · refine key _ _ (bivariateFrobenius_bivariateEmbedding_CX t sh hsh φ₂ hφC hφsh) ?_
      rw [fP_C, fP_C, Polynomial.coe_pow, Polynomial.coe_X, map_pow, PiSys.ev_X,
        GlobalTheory.AcrisPrism.frobC_ainfToAcris, frobenius_teich, map_pow]
  have h := Polynomial.ringHom_ext (f := H₁) (g := H₂) (fun q => RingHom.congr_fun hC q) (by
    refine key _ _ (bivariateFrobenius_bivariateEmbedding_X t sh hsh φ₂ hφC hφsh) ?_
    rw [map_sub, map_pow, map_pow, map_add, fP_C, fP_X, Polynomial.coe_X, PiSys.ev_X,
      GlobalTheory.AcrisPrism.frobC_ainfToAcris]
    have e1 : WittVector.frobenius (ϖ.mu (g : GQ l) * ϖ.teich) =
        ((1 + ϖ.mu (g : GQ l)) * ϖ.teich) ^ l - ϖ.teich ^ l := by
      rw [show ϖ.mu (g : GQ l) * ϖ.teich = (1 + ϖ.mu (g : GQ l)) * ϖ.teich - ϖ.teich by ring, map_sub,
        frobenius_teich_mul, frobenius_teich]
    rw [e1, map_sub, map_pow, map_pow, map_mul, map_mul, map_add, map_one]
    ring)
  exact RingHom.congr_fun h b
end GlobalTheory.CrysEval
