-- Prove2me | solution 1 for PositivityTheory.PRW.SatakeDual.act_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:05:38.22167+00:00
-- url     : https://prove2.me/submissions/bf4f758e-176f-403e-9036-3f9388a285c7

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
import Definitions.hex_72.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterGLStarEqInvOfUnitarisable
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_03.hex_4d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitarisableLocalReps_IsUnitarisableLocRep
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_b0.hex_20.Thm_GlobalTheory_CompanionTheory_DualAct_invT_finGL
import Theorems.hex_33.hex_63.Thm_GlobalTheory_CompanionTheory_DualAct_invT_infGL
import Theorems.hex_16.hex_81.Thm_GlobalTheory_CompanionTheory_DualAct_invT_toUnits
import Theorems.hex_99.hex_0b.Thm_GlobalTheory_CompanionTheory_DualAct_lieD_star_invT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.UnitaryBC
open scoped GlobalTheory.CuspRep.CuspidalL2GL
open PositivityTheory PositivityTheory.PRW PositivityTheory.PRW.SatakeDual
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.PRW.SatakeDual
theorem _root_.solution (o : Op E a) {y ψ : Sm E a} (hy : ∀ g, y.1 g = star (ψ.1 (invT a (Ad E) g))) (g : GA E a) :
    (act o y).1 g = star ((act (invTOp o) ψ).1 (invT a (Ad E) g)) := by
  cases o with
  | fin k =>
    change y.1 (g * finGL E a k) = star (ψ.1 (invT a (Ad E) g * finGL E a (invT a (Af E) k)))
    rw [hy, map_mul, GlobalTheory.CompanionTheory.DualAct.invT_finGL]
  | cpt k =>
    change y.1 (g * infGL E a (Unitary.toUnits k)) =
      star (ψ.1 (invT a (Ad E) g * infGL E a (Unitary.toUnits (barK k))))
    rw [hy, map_mul, GlobalTheory.CompanionTheory.DualAct.invT_infGL, GlobalTheory.CompanionTheory.DualAct.invT_toUnits]
  | lie X =>
    have e : y.1 = fun g => star (ψ.1 (invT a (Ad E) g)) := funext hy
    change lieD X y.1 g = star (lieD (toL (-(Matrix.of X)ᵀ)) ψ.1 (invT a (Ad E) g))
    rw [e, GlobalTheory.CompanionTheory.DualAct.lieD_star_invT X ψ.2 g]
end PositivityTheory.PRW.SatakeDual
