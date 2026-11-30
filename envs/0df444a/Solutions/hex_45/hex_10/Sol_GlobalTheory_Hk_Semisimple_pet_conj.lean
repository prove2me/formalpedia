-- Prove2me | solution 1 for GlobalTheory.Hk.Semisimple.pet_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:26:33.169638+00:00
-- url     : https://prove2.me/submissions/cd1f3d88-e567-4d5e-ad35-2f06322b4180

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamondStatement
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCuspFormGamma1InterGamma0Statement
import Definitions.hex_05.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumDiamondOperatorUnitaryStatement
import Definitions.hex_87.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumSelfPosGamma1InterGammaStatement
import Definitions.hex_7e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumSesquilinearHermitianStatement
import Definitions.hex_56.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumHeckeTAdjointStatement
import Definitions.hex_dd.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitCuspFormStatement
import Definitions.hex_9a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitSemisimpleCuspForms
import Theorems.hex_17.hex_41.Thm_GlobalTheory_T_peterssonCosetIntegralSum_sesquilinear_hermitian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.Semisimple
variable {N l : ℕ} {k : ℤ}
local notation "P" => GlobalTheory.Hk.pet (GlobalTheory.Hk.lev N l) k
namespace GlobalTheory.Hk.Semisimple
theorem _root_.solution (hN : 0 < N) (hl : 0 < l) (f g : CuspForm (GlobalTheory.Hk.lev N l) k) :
    P ⇑g ⇑f = (starRingEnd ℂ) (P ⇑f ⇑g) :=
  (GlobalTheory.T.peterssonCosetIntegralSum_sesquilinear_hermitian N l k hN hl f g 0 0).2
end GlobalTheory.Hk.Semisimple
