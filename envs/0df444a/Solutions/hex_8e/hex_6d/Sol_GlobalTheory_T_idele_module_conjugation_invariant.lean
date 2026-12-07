-- Prove2me | solution 1 for GlobalTheory.T.idele_module_conjugation_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:03:22.452874+00:00
-- url     : https://prove2.me/submissions/b9d6e2e4-cd66-4269-8b52-32c624301ea1

import Mathlib
import Definitions.hex_fd.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleConjugationInvariant
import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_5e.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleConjugationInvariantStatement
import Theorems.hex_5c.hex_fe.Thm_GlobalTheory_CompanionTheory_SW_ModConj_ideleModule_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ x : (AF F ⊗[F] E)ˣ, (IdeleGroup.ideleModule E (GroundTheory.BlockD.ThmBHecke.ideleEquiv F E (Units.map (sigR (AF F) σ).toMonoidHom x)) : ℝ) = (IdeleGroup.ideleModule E (GroundTheory.BlockD.ThmBHecke.ideleEquiv F E x) : ℝ) := by
  first | exact @GlobalTheory.CompanionTheory.SW.ModConj.ideleModule_conj | exact GlobalTheory.CompanionTheory.SW.ModConj.ideleModule_conj | (intros; apply GlobalTheory.CompanionTheory.SW.ModConj.ideleModule_conj <;> assumption)
end _root_.GlobalTheory.T
