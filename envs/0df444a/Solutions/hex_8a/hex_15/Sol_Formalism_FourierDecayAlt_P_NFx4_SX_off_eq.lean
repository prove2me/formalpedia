-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.off_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:07:42.413266+00:00
-- url     : https://prove2.me/submissions/9d0cf779-30c7-4d95-9877-1521a09e187c

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {δ δ' : ℕ → ℤ} {ρ σ : M.Ty P} (h : Off δ ρ σ) (h' : Off δ' ρ σ) :
    ∀ m ∈ Icc 1 (P.k - 1), δ m = δ' m := by
  intro m hm; rw [Finset.mem_Icc] at hm
  have e1 := h ⟨m - 1, by omega⟩; have e2 := h' ⟨m - 1, by omega⟩
  simp only at e1 e2
  have e : δ (m - 1 + 1) = δ' (m - 1 + 1) := by linarith
  rwa [show m - 1 + 1 = m by omega] at e
end Formalism.FourierDecayAlt.P.NFx4.SX
