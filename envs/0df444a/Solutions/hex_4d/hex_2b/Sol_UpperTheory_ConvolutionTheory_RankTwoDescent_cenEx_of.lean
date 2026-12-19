-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.RankTwoDescent.cenEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:18:11.532946+00:00
-- url     : https://prove2.me/submissions/a1945a77-ab9e-4b77-af29-cb6966e15954

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_NormChar
import Definitions.hex_83.hex_0b.Def_Development_AutomorphicArithmetic_WhittakerHecke_CentralCharGaloisInvariantOfConjInv
import Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_c1.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_InfinitePlaceGluing_CenExOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f3.hex_4c.Thm_GlobalTheory_CuspRep_Central_exists_hasCentChar
import Theorems.hex_75.hex_e4.Thm_UpperTheory_ConvolutionTheory_R2_scalar_comm
import Theorems.hex_22.hex_79.Thm_UpperTheory_ConvolutionTheory_RankTwoDescent_A_normChar_of_inv
import Theorems.hex_ee.hex_63.Thm_UpperTheory_centralChar_galois_invariant_of_conjInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.ConvolutionTheory.RankTwoDescent
namespace UpperTheory.ConvolutionTheory.RankTwoDescent
theorem _root_.solution :
    CenEx := by
  intro E _ _ _ hE P hP
  obtain ⟨ω, hω⟩ := GlobalTheory.CuspRep.Central.exists_hasCentChar (GlobalTheory.CuspRep.CG.mk P)
  obtain ⟨χ, hχ⟩ := UpperTheory.ConvolutionTheory.RankTwoDescent.A.normChar_of_inv hE ω (UpperTheory.centralChar_galois_invariant_of_conjInv E P ω hω hP)
  refine ⟨χ, fun f hf z g => ?_⟩
  have h1 := (GlobalTheory.CuspRep.CuspSub.hasCentral_iff (π := P) (ω := ω)).2 hω z f hf
  have h2 := congrFun (congrArg Subtype.val h1) g
  rw [GlobalTheory.CuspRep.scalar_comm, ← hχ z]
  exact h2
end UpperTheory.ConvolutionTheory.RankTwoDescent
