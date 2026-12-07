-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.shear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:33.157681+00:00
-- url     : https://prove2.me/submissions/3710a7b6-a871-4074-adfd-63e029abf43c

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation
import Theorems.hex_2d.hex_44.Thm_GlobalTheory_CompanionTheory_GodementFE_mp_inv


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
theorem _root_.solution (H : ℂˣ × ℂˣ → ℂ) (hH : Integrable H (mulC.prod mulC)) :
    ∫ a, ∫ t, H (t * a, t⁻¹) ∂mulC ∂mulC = ∫ x, ∫ ξ, H (x, ξ) ∂mulC ∂mulC := by
  have p1 : MeasurePreserving (fun z : ℂˣ × ℂˣ => (z.2, z.1)) (mulC.prod mulC) (mulC.prod mulC) :=
    Measure.measurePreserving_swap
  have p2 := measurePreserving_prod_mul (mulC) (mulC)
  have p4 : MeasurePreserving (fun z : ℂˣ × ℂˣ => (z.1, z.2⁻¹)) (mulC.prod mulC) (mulC.prod mulC) :=
    (MeasurePreserving.id mulC).prod mp_inv
  have hT : MeasurePreserving (fun z : ℂˣ × ℂˣ => (z.2 * z.1, z.2⁻¹)) (mulC.prod mulC) (mulC.prod mulC) :=
    ((p4.comp p1).comp p2).comp p1
  have hI : Integrable (fun z : ℂˣ × ℂˣ => H (z.2 * z.1, z.2⁻¹)) (mulC.prod mulC) :=
    hT.integrable_comp hH.aestronglyMeasurable |>.2 hH
  rw [← integral_prod _ hH, ← integral_prod (fun z : ℂˣ × ℂˣ => H (z.2 * z.1, z.2⁻¹)) hI]
  conv_rhs => rw [← hT.map_eq]
  rw [integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hH.aestronglyMeasurable)]
end GlobalTheory.CompanionTheory.GodementFE
