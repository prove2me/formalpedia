-- Prove2me | solution 1 for P2M_GlobalTheory_Hk_lev_finiteIndex__6b3426bf6cbe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:55.5276+00:00
-- url     : https://prove2.me/submissions/1ec0dc8c-a2c0-4a0d-bfd5-f136be83cc16

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_9e.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_CocycleCoefficients_PetAdjQuot
import Definitions.hex_cc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeterssonCosetIntegralSumSesquilinearHermitian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk
namespace GlobalTheory.Hk
theorem _root_.solution (N l : ℕ) (hN : 0 < N) (hl : 0 < l) : (lev N l).FiniteIndex := by
  haveI : NeZero N := ⟨hN.ne'⟩
  haveI : NeZero l := ⟨hl.ne'⟩
  unfold lev
  infer_instance
end GlobalTheory.Hk
