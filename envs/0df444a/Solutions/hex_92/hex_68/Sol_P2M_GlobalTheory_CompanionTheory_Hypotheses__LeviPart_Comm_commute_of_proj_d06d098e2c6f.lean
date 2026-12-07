-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_commute_of_proj_d06d098e2c6f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:44:07.197486+00:00
-- url     : https://prove2.me/submissions/f1d5d7be-8e72-4cb3-918a-cf4ce3feee78

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {R : Type} [CommRing R] {m : Type} [Fintype m] [DecidableEq m]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
theorem _root_.solution {x y P Q : Matrix m m R} (hPQ : P + Q = 1) (hxP : x * P = P * x) (hxQ : x * Q = Q)
    (hyP : y * P = P) (hyQ : y * Q = Q * y) : x * y = y * x := by
  have e1 : x * y = x * P + Q * y := by
    calc x * y = x * y * (P + Q) := by rw [hPQ, Matrix.mul_one]
      _ = x * (y * P) + (x * Q) * y := by
        rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc x y Q, hyQ, ← Matrix.mul_assoc x Q y]
      _ = x * P + Q * y := by rw [hyP, hxQ]
  have e2 : y * x = x * P + Q * y := by
    calc y * x = y * x * (P + Q) := by rw [hPQ, Matrix.mul_one]
      _ = (y * P) * x + y * Q := by
        rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc y x Q, hxP, hxQ, ← Matrix.mul_assoc]
      _ = x * P + Q * y := by rw [hyP, hyQ, hxP]
  rw [e1, e2]
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
