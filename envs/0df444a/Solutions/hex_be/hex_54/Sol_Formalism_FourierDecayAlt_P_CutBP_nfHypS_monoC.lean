-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.nfHypS_monoC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:23:17.208315+00:00
-- url     : https://prove2.me/submissions/f413d208-ca0e-4682-8b3e-8fa3c8e21826

import Definitions.hex_a5.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreNS
import Definitions.hex_87.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopForm
import Definitions.hex_1b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDom
import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_c4.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFHypS
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_96.hex_47.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_hX


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution {Cb C c : ℝ} {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
    {p : KB.Pl P Wp Wq} {f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} {A₀ : ℝ} {p₀ : ℕ} {χ : ℝ → ℝ} {N : ℕ}
    (hH : NFHypS Cb C p f A₀ p₀ χ N) (hc : c ≤ C) : NFHypS Cb c p f A₀ p₀ χ N := by
  unfold NFHypS NFHyp at *
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ := hH
  refine ⟨⟨h1, h2, h3, h4, le_trans ?_ h5, h6⟩, h7, h8⟩
  have hX : 0 ≤ ((P.r : ℝ) + 1) ^ 4 := by positivity
  have hY : 0 ≤ (N : ℝ) * (2 * (P.r : ℝ) + P.k + 1) ^ 2 + (2 * (P.r : ℝ) + P.k + 1) ^ 3 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hX) hY
end Formalism.FourierDecayAlt.P.CutBP
