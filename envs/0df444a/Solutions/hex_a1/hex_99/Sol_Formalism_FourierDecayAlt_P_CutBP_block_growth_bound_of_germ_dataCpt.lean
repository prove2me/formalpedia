-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.block_growth_bound_of_germ_dataCpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T23:45:44.902503+00:00
-- url     : https://prove2.me/submissions/deed522a-6b25-4d59-b9cc-038510dac2b7

import Lean
import Definitions.hex_ed.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptManual
import Definitions.hex_c4.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptCopy
import Definitions.hex_af.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMainCpt
import Theorems.hex_69.hex_38.Thm_Formalism_FourierDecayAlt_P_CutBP_block_growth_bound_of_positive_germ
import Theorems.hex_d5.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutBP_germAtPD_of_parts
import Theorems.hex_14.hex_92.Thm_Formalism_FourierDecayAlt_P_CutBP_posAt_of_cptCpt
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutBP
namespace _root_.Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (hA : P5.ThmPActualCpt) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
    (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (G : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (K N : ℕ) (Cb : ℝ)
    (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (hG : KB.CptCoef p.T.base G) (hnn : ∀ y, 0 < nn y)
    (hC : GermContAll) (hL : GermDataLowAllCpt) (hT : GermDataTopAllCpt) (hM : PropGMean) : TBB.BlockGrowthBound p nn G Y K N :=
  block_growth_bound_of_positive_germ p nn G Y K N (posAt_of_cptCpt hA p nn G Y N (fun y => (hnn y).le) hG)
    (germAtPD_of_parts p nn G Y K N (hC Wp Wq P p nn G Y K N Cb hCb hG hnn) (hL hA Wp Wq P p nn G Y K N Cb hCb hG hnn)
      (hT hA Wp Wq P p nn G Y K N Cb hCb hG hnn) hM)
end _root_.Formalism.FourierDecayAlt.P.CutBP
end Formalism.FourierDecayAlt.P.CutBP
