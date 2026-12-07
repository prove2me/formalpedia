-- Prove2me | solution 1 for GlobalTheory.WittCompat.exists_unramified_witt_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:23:07.237782+00:00
-- url     : https://prove2.me/submissions/7d355b69-943d-4b37-a0db-4a9750dd5b5f

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_51.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalPeriodRingsSectionEqAinfToBdRPlus
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisPrescribedUnramifiedKummer
import Definitions.hex_56.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedWittElementEq
import Theorems.hex_74.hex_48.Thm_GlobalTheory_WittCompat_u_eq_aB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_50.Thm_GlobalTheory_AinfK_Kunr_fK
import Theorems.hex_89.hex_23.Thm_GlobalTheory_BKReal_intToOC_thetaW
import Theorems.hex_62.hex_7c.Thm_GlobalTheory_MemLoc_FitsEx_exists_fits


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
open GlobalTheory GlobalTheory.WittCompat
namespace GlobalTheory.WittCompat
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (K : FinExt l) (w : W0 K),
    ∃ c : ↥(K0 K), algebraMap ↥(K0 K) ↥K.1 c = oK K (thetaW (fK K) K w) ∧
      algebraMap ↥(K0 K) P.R.B c = T.eB.symm (Per.aB l (wA l (fK K) w)) := by
  intro l _ P AI T K w
  obtain ⟨C, hC⟩ := GlobalTheory.MemLoc.FitsEx.exists_fits l P AI T
  have h1 : ((Per.θ l (wA l (fK K) w) : Per.OC l) : ℂ_[l]) =
      algebraMap (Om l) ℂ_[l] ((oK K (thetaW (fK K) K w) : ↥K.1) : Om l) :=
    (congrArg (fun y : Per.OC l => (y : ℂ_[l])) (intToOC_thetaW (fK K) K w)).symm
  have h2 : ((Per.θ l (wA l (fK K) w) : Per.OC l) : ℂ_[l]) =
      algebraMap (Om l) ℂ_[l] (GlobalTheory.TameFrob.iotaO l (fK K) w) :=
    (congrArg (fun y : Per.OC l => (y : ℂ_[l])) (intToOC_thetaW (fK K) (unrExt l (fK K)) w)).symm
  have h3 : ((oK K (thetaW (fK K) K w) : ↥K.1) : Om l) = GlobalTheory.TameFrob.iotaO l (fK K) w :=
    (algebraMap (Om l) ℂ_[l]).injective (h1.symm.trans h2)
  have hm : ((oK K (thetaW (fK K) K w) : ↥K.1) : Om l) ∈ K0 K := by
    rw [h3, ← Kunr_fK K]
    exact GlobalTheory.TameFrob.iotaO_mem l (fK K) w
  refine ⟨⟨_, hm⟩, Subtype.ext rfl, ?_⟩
  rw [RingEquiv.eq_symm_apply]
  exact (hC.u ⟨_, hm.2⟩).trans (u_eq_aB l (fK K) C w ⟨_, hm.2⟩ h1)
end GlobalTheory.WittCompat
