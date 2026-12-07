-- Prove2me | solution 2 for GlobalTheory.FamilyTieProof.chiFac_mod1All
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:49:39.507649+00:00
-- url     : https://prove2.me/submissions/72e973da-1508-44ce-9c91-29063d80c267

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_fd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumMovedThetaVacuum
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_6c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaVectorIsVacuumEvenRanksStatement
import Definitions.hex_cb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelDetIdealSelfDualNormOneStatement
import Definitions.hex_38.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterModulusOneAllEmbeddingsStatement
import Definitions.hex_42.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyEqTensorPowerVacuum
import Theorems.hex_ad.hex_0b.Thm_GlobalTheory_FamilyTieProof_detn1
import Theorems.hex_7b.hex_ef.Thm_GlobalTheory_FamilyTieProof_chin1
import Theorems.hex_f0.hex_bf.Thm_P2M_GlobalTheory_FamilyTieProof_mod1All_mul__970d3b10f14d
import Theorems.hex_6a.hex_37.Thm_GlobalTheory_FamilyTieProof_mod1All_zpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.FamilyTieProof
namespace GlobalTheory.FamilyTieProof
theorem _root_.solution (D : D7) (χ : TaylorLogMetric.IdE D → ℂ) (hχ : TaylorLogMetric.IsChi D χ) (N N' : ℕ)
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (hA : TaylorLogMetric.admitted D N N' L L') : StandardLatticesGL3.Mod1All (Base.chiFac (D := D) χ N N' L L') :=
  mod1All_mul' (mod1All_zpow (chin1 D χ hχ _ (detn1 D N L hA.2.2.1)) _)
    (mod1All_zpow (chin1 D χ hχ _ (detn1 D N' L' hA.2.2.2)) _)
end GlobalTheory.FamilyTieProof
