-- Prove2me | solution 1 for GlobalTheory.CrisInj.exists_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:22:44.892831+00:00
-- url     : https://prove2.me/submissions/14e38b8a-e5ff-4c57-983f-bd4ed4223726

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
import Definitions.hex_12.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodTensorMapInjective
import Theorems.hex_37.hex_66.Thm_GlobalTheory_CrisInj_coe_thetaW
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_50.Thm_GlobalTheory_AinfK_Kunr_fK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrisInj
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
namespace GlobalTheory.CrisInj
theorem _root_.solution (y : ↥(K0 K)) : ∃ w s : W0 K, s ≠ 0 ∧
    algebraMap ↥(K0 K) ↥K.1 y * oK K (algebraMap (W0 K) ↥(OL K) s) = oK K (algebraMap (W0 K) ↥(OL K) w) := by
  have hy : (y : Om l) ∈ Kunr l (fK K) := by rw [Kunr_fK]; exact y.2
  obtain ⟨w, s, hs, h⟩ := GlobalTheory.TameFrob.exists_frac l (fK K) ⟨y, hy⟩
  refine ⟨w, s, hs, Subtype.ext ?_⟩
  rw [← coe_thetaW, ← coe_thetaW] at h
  exact h
end GlobalTheory.CrisInj
