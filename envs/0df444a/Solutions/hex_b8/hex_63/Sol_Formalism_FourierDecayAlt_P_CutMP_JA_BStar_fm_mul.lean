-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.fm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:17:30.18153+00:00
-- url     : https://prove2.me/submissions/b3466892-4c69-4d53-8bcb-a01716e87a58

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_6b.hex_26.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_mul
import Theorems.hex_bc.hex_a4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_sum
import Theorems.hex_e0.hex_8a.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_multiplierPair_mul
import Theorems.hex_72.hex_35.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_multiplierPair_sum
import Theorems.hex_73.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_mul
import Theorems.hex_3c.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_mul
import Theorems.hex_2b.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution {a b : A P (DQ P)} (ha : FM P a) (hb : FM P b) : FM P (a * b) := by
  intro π π''
  choose βa Ca hpa hCa using ha
  choose βb Cb hpb hCb using hb
  refine ⟨∑ π', βa π π' * βb π' π'', ∑ π', max (Ca π π') 0 * max (Cb π' π'') 0, ?_, fun q => ?_⟩
  · rw [Matrix.mul_apply, cjD_sum, ← multiplierPair_sum]
    refine Finset.sum_congr rfl fun π' _ => ?_
    rw [hpa, hpb, multiplierPair_mul, cjD_mul]
  · rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π' _ => ?_)
    rw [map_mul, norm_mul]
    exact mul_le_mul ((hCa π π' q).trans (le_max_left _ _)) ((hCb π' π'' q).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
