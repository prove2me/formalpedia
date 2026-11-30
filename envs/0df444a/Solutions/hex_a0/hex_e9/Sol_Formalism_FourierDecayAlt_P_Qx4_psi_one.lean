-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx4.psi_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T16:24:52.181424+00:00
-- url     : https://prove2.me/submissions/184aaa7d-caa0-49e7-8e10-d3d74bda5a02

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_35.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Theorems.hex_c5.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx4_psi_mul
import Theorems.hex_26.hex_f9.Thm_Formalism_FourierDecayAlt_P_Qx4_psi_ne
import Theorems.hex_81.hex_b6.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
local notation "⟪" u ", " v "⟫" => herm (Hpk k r) u v
variable {l : Fin r}
local notation "𝐞" => bvec (eI k r l)
local notation "𝐬" => bvec (esI k r l)
namespace Formalism.FourierDecayAlt.P.Qx4
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) : psi k r z cStd (1 : Mx k r) = 1 := by
  have h := psi_mul hz (WeylGroupFacts.mem_n_one (k := k) (r := r)) WeylGroupFacts.mem_n_one
  rw [Matrix.one_mul] at h
  exact (mul_eq_left₀ (psi_ne _)).1 h.symm
end Formalism.FourierDecayAlt.P.Qx4
