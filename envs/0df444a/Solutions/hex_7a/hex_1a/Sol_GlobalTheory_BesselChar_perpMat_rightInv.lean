-- Prove2me | solution 1 for GlobalTheory.BesselChar.perpMat_rightInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:16:20.191065+00:00
-- url     : https://prove2.me/submissions/749bf43e-da12-4e00-ab08-03561805d368

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_59.hex_dd.Thm_GlobalTheory_BesselChar_exists_leftInv
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_AutFunCounterexample_gram_det_ne
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {D : D7}
local infixl:70 " *ₘ " => HMul.hMul
namespace GlobalTheory.BesselChar
theorem _root_.solution (B : HSp D) {ρ : ℕ} (e : Matrix (Fin B.rank) (Fin ρ) D.host.E)
    (he : LinearIndependent D.host.E e.transpose) :
    ∃ G : Matrix (Fin B.rank) (Fin ρ) D.host.E, perpMat B e * G = 1 := by
  obtain ⟨L, hL⟩ := exists_leftInv e he
  have hu : IsUnit B.gram.det := (GlobalTheory.AutFunCounterexample.gram_det_ne B).isUnit
  refine ⟨B.gram⁻¹ * Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) L, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B.gram, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul, ← Formalism.UG.cT_mul, hL,
    Formalism.UG.cT_one]
end GlobalTheory.BesselChar
