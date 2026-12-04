-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.lamT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:21:58.935882+00:00
-- url     : https://prove2.me/submissions/cda9ea0d-98a3-453a-a122-ed36474b2302

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
variable (B i)
namespace GlobalTheory.LvT.Built.ValLat
theorem _root_.solution : PtModel.lamT B.ch i = B.lam i := by
  funext τ
  have h : ((i * (D.R.t + 1) / 2 : ℕ) : ℤ) = (i : ℤ) * (((D.R.t + 1) / 2 : ℕ) : ℤ) := by
    obtain ⟨c, hc⟩ := D.R.t_odd
    have h2 : D.R.t + 1 = 2 * (c + 1) := by omega
    rw [h2, Nat.mul_div_cancel_left _ two_pos, mul_left_comm, Nat.mul_div_cancel_left _ two_pos, Nat.cast_mul]
  unfold PtModel.lamT
  rw [h]
  rfl
end GlobalTheory.LvT.Built.ValLat
