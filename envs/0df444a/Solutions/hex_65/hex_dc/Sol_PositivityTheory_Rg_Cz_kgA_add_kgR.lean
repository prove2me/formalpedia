-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.kgA_add_kgR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:07:43.433388+00:00
-- url     : https://prove2.me/submissions/ad6893f9-fa04-45de-a2c5-3ad2990d10a1

import Definitions.hex_1e.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgCoordAtEmbOfNe
import Definitions.hex_20.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_KugaGluing_KgLieOpComm
import Theorems.hex_d6.hex_e5.Thm_PositivityTheory_Rg_Cz_kgA_apply
import Theorems.hex_15.hex_32.Thm_PositivityTheory_Rg_Cz_kgR_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (π : CuspSub E a) (Ξ : AlgRep E a) (σ : ℝ)
namespace PositivityTheory.Rg.Cz
theorem _root_.solution (X : Lie E a) : kgA π Ξ σ X + kgR π Ξ σ X = tensorLie π Ξ X := by
  rw [kgA_apply, kgR_apply]
  show _ = (lieOp π X).rTensor _ + (Matrix.toLin' (Ξ.dmat X)).lTensor _
  rw [add_add_add_comm, ← add_smul, neg_mul, neg_add_cancel, zero_smul, add_zero]
end PositivityTheory.Rg.Cz
