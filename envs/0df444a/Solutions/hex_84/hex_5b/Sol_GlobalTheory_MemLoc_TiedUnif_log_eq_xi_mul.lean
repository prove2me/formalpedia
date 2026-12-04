-- Prove2me | solution 1 for GlobalTheory.MemLoc.TiedUnif.log_eq_xi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:18:42.556976+00:00
-- url     : https://prove2.me/submissions/da1c9361-3cda-4faf-a760-72c2269b4590

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_c7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemDeRhamFiltrationIffXiPow
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Theorems.hex_78.hex_12.Thm_GlobalTheory_MemLoc_TiedUnif_mu_eq
import Theorems.hex_94.hex_b7.Thm_GlobalTheory_MemLoc_TiedUnif_theta_piOne
import Theorems.hex_c2.hex_fb.Thm_GlobalTheory_MemLoc_TiedUnif_theta_xi
import Theorems.hex_36.hex_fd.Thm_GlobalTheory_MemLoc_TiedUnif_mu_sub_log
import Theorems.hex_1a.hex_15.Thm_GlobalTheory_MemLoc_Model_mu_eq
import Theorems.hex_fa.hex_fd.Thm_GlobalTheory_MemLoc_Model_theta_xi
import Theorems.hex_d8.hex_7e.Thm_GlobalTheory_MemLoc_filtration_eq_xi_pow
import Theorems.hex_17.hex_f0.Thm_GlobalTheory_MemLoc_thetaD_props
import Theorems.hex_6e.hex_79.Thm_ReciprocityTheory_PGsh_Ainf_theta_xi
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi



set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.TiedUnif
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.TiedUnif
theorem _root_.solution {e : Per.Fl l} (he : IsEps e) {y : Per.BdRp l} (hy : Per.IsLog l e y) :
    ∃ v : Per.BdRp l, IsUnit v ∧ y = aDp l (xi e) * v := by
  obtain ⟨w, hw⟩ := ((filtration_eq_xi_pow l e he).1 2 _).1 (mu_sub_log he hy)
  refine ⟨aDp l (piOne e) - aDp l (xi e) * w, (thetaD_props l).2.2.1 _ ?_, ?_⟩
  · rw [map_sub, map_mul, theta_xi he, zero_mul, sub_zero]
    exact theta_piOne he
  · rw [mu_eq, map_mul] at hw
    linear_combination -hw
end GlobalTheory.MemLoc.TiedUnif
