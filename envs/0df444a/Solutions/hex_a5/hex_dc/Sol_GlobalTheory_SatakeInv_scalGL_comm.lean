-- Prove2me | solution 1 for GlobalTheory.SatakeInv.scalGL_comm
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T03:08:10.025705+00:00
-- url     : https://prove2.me/submissions/7170a714-627b-4fa3-a68a-544e45361b6a

import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GlobalTheory.SatakeInv Matrix
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open Matrix
variable {K : Type} [Field K] {r : ℕ}
theorem _root_.solution (c : Kˣ) (g : GL (Fin r) K) : scalGL c * g = g * scalGL c  := by
  apply Units.ext
  show Matrix.scalar (Fin r) (c : K) * (g : Matrix (Fin r) (Fin r) K) = (g : Matrix (Fin r) (Fin r) K) * Matrix.scalar (Fin r) (c : K)
  exact (Matrix.scalar_commute (c : K) (fun x => Commute.all _ _) _).eq

