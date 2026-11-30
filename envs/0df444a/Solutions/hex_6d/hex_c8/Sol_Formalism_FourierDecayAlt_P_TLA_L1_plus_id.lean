-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.L1.plus_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:03:50.801706+00:00
-- url     : https://prove2.me/submissions/3969e502-b09b-4d16-8e6d-c258af40a59f

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.L1
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.L1
theorem _root_.solution {R : Type*} [Ring R] (e00 e01 e11 K T l0m E x xi lz m01 : R) (h01 : e00 + e11 = 1)
    (k0 : K * e00 = e00 * K) (k1 : K * e01 = e01 * K) (k3 : K * e11 = e11 * K) (t0 : T * e00 = e00 * T)
    (hxi : xi * x = 1) (hl : xi * l0m = l0m * xi) (hk : xi * K = K * xi) :
    l0m + K * (e00 * (E - (xi * E * x - E) + T) + e01 * m01 + e11 * (xi * E * x)) - lz =
      (l0m + K * E - lz) + (K * T * e00 + K * (e01 * m01) +
        (e11 - e00) * (xi * (lz * x - x * lz) + xi * (l0m + K * E - lz) * x - (l0m + K * E - lz))) := by
  have hΔ : xi * (lz * x - x * lz) + xi * (l0m + K * E - lz) * x - (l0m + K * E - lz) =
      K * (xi * E * x) - K * E := by
    have h2 : xi * (l0m + K * E - lz) * x = l0m * (xi * x) + K * (xi * E * x) - xi * lz * x := by
      rw [mul_sub, mul_add, ← mul_assoc xi K, hk, hl]; noncomm_ring
    rw [h2, hxi, mul_sub, ← mul_assoc xi x, hxi]; noncomm_ring
  rw [hΔ]
  have e : K * E = (e00 + e11) * (K * E) := by rw [h01, one_mul]
  have h3 : K * (e00 * (E - (xi * E * x - E) + T) + e01 * m01 + e11 * (xi * E * x)) =
      e00 * (K * (E - (xi * E * x - E) + T)) + K * (e01 * m01) + e11 * (K * (xi * E * x)) := by
    rw [mul_add, mul_add, ← mul_assoc K e00, k0, ← mul_assoc K e11, k3]; simp only [mul_assoc]
  rw [h3, mul_assoc K T e00, t0, ← mul_assoc K e00, k0]
  rw [show e11 = 1 - e00 by rw [← h01]; abel]
  noncomm_ring
end Formalism.FourierDecayAlt.P.TLA.L1
