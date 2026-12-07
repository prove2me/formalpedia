-- Prove2me | solution 1 for GlobalTheory.VacStab.locPart_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:54:03.344497+00:00
-- url     : https://prove2.me/submissions/bddea86d-41b9-4b71-879e-3133eb04bee2

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_c8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonSplitPlaceStabilizerFixesLatticeVacuumStatement
import Definitions.hex_b3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCartanInvOneSplitStab
import Definitions.hex_e5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalVCutIdemOfNotMem
import Definitions.hex_c8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryAdelicCharOfHeckeChar
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_b4.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_MuValFix
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Theorems.hex_d7.hex_47.Thm_GlobalTheory_VacStab_actO_actO_inv
import Theorems.hex_cd.hex_64.Thm_GlobalTheory_VacStab_actO_locPart_mem
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_14.hex_21.Thm_GlobalTheory_AdelicLatMove_actO_actO_inv
import Theorems.hex_f5.hex_da.Thm_GlobalTheory_FinWeilForm_actO_actO_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VacStab
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.VacStab
theorem _root_.solution (V W : HSp D) (LV : Set (Fin V.rank → D.host.E)) (LW : Set (Fin W.rank → D.host.E))
    (v : HeightOneSpectrum (𝓞 D.host.F)) {ε : AF D.host.F} (hε : IsPlaceIdem D v ε) {k : GA D W}
    (hk : ∀ u, u ∈ (latO V W LV LW fun _ => True) ↔ actO V W 1 k u ∈ latO V W LV LW fun _ => True) (u : WO V W) :
    u ∈ (latO V W LV LW fun _ => True) ↔ actO V W 1 (locPart W v k) u ∈ latO V W LV LW fun _ => True := by
  refine ⟨fun hu => actO_locPart_mem V W LV LW v hε hu ((hk u).1 hu), fun hu => ?_⟩
  have h := actO_locPart_mem V W LV LW v hε (k := k⁻¹) hu ((hk _).2 (by rwa [actO_actO_inv]))
  have e := actO_actO_inv V W (locPart W v k)⁻¹ u
  rw [inv_inv] at e
  rwa [map_inv, e] at h
end GlobalTheory.VacStab
