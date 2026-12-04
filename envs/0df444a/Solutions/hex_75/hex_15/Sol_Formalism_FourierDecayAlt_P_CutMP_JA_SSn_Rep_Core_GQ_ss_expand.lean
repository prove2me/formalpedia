-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ.ss_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:09.62569+00:00
-- url     : https://prove2.me/submissions/72eb8e22-2acf-4aaf-af3a-e97f6ed257ff

import Definitions.hex_97.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFCut
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_90.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCRadSpSmooth
import Definitions.hex_62.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGQQSSFSS
import Theorems.hex_7b.hex_2f.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_decomp__8b95d52c3023
import Theorems.hex_75.hex_0a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_blk_zero
import Theorems.hex_5d.hex_22.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_projected_block_lower_sum
import Theorems.hex_41.hex_23.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_GQ_xEx_yl_ne
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_03.hex_d3.Thm_Formalism_FourierDecayAlt_P_NFx2_blk_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [Algebra ℂ A]
variable (κ : (M.Ty P → ℂ) →ₐ[ℂ] A) (S : ℕ → A)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
theorem _root_.solution (hR : Rai κ S) (hP : P.OK) (T B : ℂ → A) (hB : ∀ Y f, Commute (κ f) (B Y))
    (hT : ∀ Y, T Y = B Y + ∑ j ∈ Finset.Icc 1 (P.k - 1), S j * κ (fun π => M.xEx P {j} π Y))
    {l : ℕ} (hl : l ∈ Finset.Icc 1 (P.k - 1)) :
    S l = ∑ ρ', ∑ ρ, if M.Up P l ρ ρ' then
      (M.xEx P {l} ρ ((yl l ρ : ℝ) : ℂ))⁻¹ • (pj κ ρ' * T ((yl l ρ : ℝ) : ℂ) * pj κ ρ) else 0 := by
  conv_lhs => rw [decomp' κ (S l)]
  refine Finset.sum_congr rfl fun ρ' _ => Finset.sum_congr rfl fun ρ _ => ?_
  split_ifs with hU
  · rw [hT, projected_block_lower_sum κ S hR (hB _) hl hU, smul_smul, inv_mul_cancel₀ (xEx_yl_ne hP hl ρ), one_smul]
  · exact blk_zero κ S hR hU
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.GQ
