-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.prod_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:26:29.320838+00:00
-- url     : https://prove2.me/submissions/425e685d-90cf-4f84-87b7-6903ea82bd4f

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation
import Theorems.hex_98.hex_4d.Thm_GlobalTheory_CompanionTheory_GodementFE_norm_chC
import Theorems.hex_a3.hex_ec.Thm_GlobalTheory_CompanionTheory_GodementFE_measurable_chC
import Theorems.hex_87.hex_10.Thm_GlobalTheory_CompanionTheory_GodementFE_wt_int
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.GodementFE
theorem _root_.solution (G : ℂ → ℂ → ℂ) (hG : Measurable fun p : ℂ × ℂ => G p.1 p.2) (C : ℝ)
    (hb : ∀ x ξ, ‖G x ξ‖ ≤ C * (dd x * dd ξ)) (p q : ℤ) (s s' : ℂ)
    (h0 : 0 < s.re) (h1 : s.re < 1) (h0' : 0 < s'.re) (h1' : s'.re < 1) :
    Integrable (fun z : ℂˣ × ℂˣ => G z.1 z.2 * chC p s z.1 * chC q s' z.2) (mulC.prod mulC) := by
  have hv : Measurable (Units.val : ℂˣ → ℂ) := val_measEmb.measurable
  have hW := ((wt_int s.re h0 h1).mul_prod (wt_int s'.re h0' h1')).const_mul C
  refine hW.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · have m1 : Measurable fun z : ℂˣ × ℂˣ => G z.1 z.2 :=
      hG.comp ((hv.comp measurable_fst).prodMk (hv.comp measurable_snd))
    have m2 : Measurable fun z : ℂˣ × ℂˣ => chC p s z.1 := (measurable_chC p s).comp measurable_fst
    have m3 : Measurable fun z : ℂˣ × ℂˣ => chC q s' z.2 := (measurable_chC q s').comp measurable_snd
    exact ((m1.mul m2).mul m3).aestronglyMeasurable
  · rw [norm_mul, norm_mul, norm_chC, norm_chC]
    have h := hb z.1 z.2
    have a1 : 0 ≤ ‖((z.1 : ℂˣ) : ℂ)‖ ^ (2 * s.re) := by positivity
    have a2 : 0 ≤ ‖((z.2 : ℂˣ) : ℂ)‖ ^ (2 * s'.re) := by positivity
    calc _ ≤ C * (dd z.1 * dd z.2) * ‖((z.1 : ℂˣ) : ℂ)‖ ^ (2 * s.re) * ‖((z.2 : ℂˣ) : ℂ)‖ ^ (2 * s'.re) := by gcongr
      _ = _ := by ring
end GlobalTheory.CompanionTheory.GodementFE
