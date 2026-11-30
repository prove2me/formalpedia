-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.mixed_not_off_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:40:13.015948+00:00
-- url     : https://prove2.me/submissions/62e0c69f-703f-420a-9ef3-70bb4dbf8046

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_f4.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_contra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
variable {l j : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l)
  {ρ σ : M.Ty P} (hσ : Off (ee j + -ee l) ρ σ)
include hl hj hjl hσ
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {δ : ℕ → ℤ} (h : δ j ≤ 0) : ¬ Off δ ρ σ := by
  refine off_contra hσ hj ?_
  rw [show (ee j + -ee l) j = 1 by simp [ee, hjl]]; omega
end Formalism.FourierDecayAlt.P.NFx4.SX
