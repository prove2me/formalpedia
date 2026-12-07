-- Prove2me | solution 1 for GlobalTheory.PDivLat.RowSpace.rowMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:17:26.817872+00:00
-- url     : https://prove2.me/submissions/d018f791-99b5-4e7f-b129-a39a169c1399

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_1d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfGhostThetaFrobIterValuesXiMuPadicStatement
import Definitions.hex_0a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfTeichmullerMinusOneDvdOfGhostComponentsZeroStatement
import Definitions.hex_d1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularOfMulEqSmul
import Definitions.hex_80.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeEqRowSpaceOfSandwichDatum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.PDivLat GlobalTheory.PDivLat.RowSpace
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]
namespace GlobalTheory.PDivLat.RowSpace
theorem _root_.solution {G : PDivGroup p O} {h : ℕ} (F : Matrix (Fin h) (Fin h) (Ainf p O))
    (e : G.Tate ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (r : Fin h → Ainf p O) (t : G.Tate) :
    rowMap F e r t = r ⬝ᵥ (F *ᵥ toA e t) := rfl
end GlobalTheory.PDivLat.RowSpace
