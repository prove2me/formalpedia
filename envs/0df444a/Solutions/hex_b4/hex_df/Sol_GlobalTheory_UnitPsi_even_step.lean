-- Prove2me | solution 1 for GlobalTheory.UnitPsi.even_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:49:25.98392+00:00
-- url     : https://prove2.me/submissions/2da65452-f8bd-4a5c-beb8-96acda11dcfc

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_4c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalFunctionOfHomomorphismStatement
import Definitions.hex_8d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescalePsiEvenTauBimultIffStatement
import Definitions.hex_12.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomEvenDefectBimultiplicativePeriods
import Definitions.hex_0c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfRankOne
import Definitions.hex_27.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitValEqMul
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiScalarsRelationsUpToBaseUnits
import Definitions.hex_c6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationRescaleTauBimultExistsStatement
import Definitions.hex_47.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalFunctionLiftUnitsStatement
import Definitions.hex_0a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiScalingIntegralRescaleStatement
import Definitions.hex_c7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationRescaleEvenBimultExists
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e7.hex_07.Thm_GlobalTheory_DefectHom_exists_evenDefect_hom
import Theorems.hex_94.hex_86.Thm_GlobalTheory_PolDeg_evenDefect_one_iff
import Theorems.hex_fa.hex_9c.Thm_GlobalTheory_PolDeg_evenDefect_rescale
import Theorems.hex_09.hex_9b.Thm_GlobalTheory_T_cubical_function_of_homomorphism
import Theorems.hex_cb.hex_ca.Thm_GlobalTheory_T_rescale_psi_even_tau_bimult_iff
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.UnitPsi
namespace GlobalTheory.UnitPsi
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (D : DegPre R) (hB : D.TauBimult) :
    ∃ g : D.X → (FractionRing R)ˣ, (GlobalTheory.PolDeg.rescale D g).PsiEven ∧ (GlobalTheory.PolDeg.rescale D g).TauBimult := by
  obtain ⟨h, hh, hE⟩ := GlobalTheory.DefectHom.exists_evenDefect_hom R D hB
  obtain ⟨k, hk3, hkn⟩ := GlobalTheory.T.cubical_function_of_homomorphism D.X (FractionRing R)ˣ (fun a => (h a)⁻¹) (fun a b => by rw [hh, mul_inv])
  refine ⟨k, ?_, ((GlobalTheory.T.rescale_psi_even_tau_bimult_iff R D k).2 hB).2 hk3⟩
  have e := GlobalTheory.PolDeg.evenDefect_rescale D h k hE
  have e1 : (fun χ : D.X => h χ * k (-χ) * (k χ)⁻¹) = fun _ => 1 := by
    funext χ
    rw [hkn χ, mul_inv_cancel_left, mul_inv_cancel]
  rw [e1] at e
  exact (GlobalTheory.PolDeg.evenDefect_one_iff _).1 e
end GlobalTheory.UnitPsi
