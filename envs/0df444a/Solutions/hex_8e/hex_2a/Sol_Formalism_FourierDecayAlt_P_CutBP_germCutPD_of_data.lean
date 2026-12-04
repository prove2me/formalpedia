-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.germCutPD_of_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:20:06.004047+00:00
-- url     : https://prove2.me/submissions/adf8baa4-4c73-49f6-9d4b-d080e63490f2

import Definitions.hex_7f.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermMean
import Definitions.hex_f1.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermContinuityAllLevels
import Definitions.hex_41.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermFin
import Theorems.hex_ad.hex_de.Thm_Formalism_FourierDecayAlt_P_CutBP_germCutPD_of_parts
import Theorems.hex_ca.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutBP_germ_continuity_all_levels
import Theorems.hex_36.hex_fc.Thm_Formalism_FourierDecayAlt_P_CutBP_germ_mean_property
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
theorem _root_.solution (hA : P5.ThmPActual) {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
    (p : KB.Pl P Wp Wq) (nn χ : ℝ → ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) (K N : ℕ) (Cb : ℝ)
    (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (hF : KB.CptCoef p.T.base F) (hχ : C6.IsCut0 χ)
    (hnn : ∀ y, 0 < nn y) (hL : GermDataLowAll) (hT : GermDataTopAll) : GermCutPD p nn χ F Y K N :=
  germCutPD_of_parts hA p nn χ F Y K N Cb hCb hF hχ hnn germ_continuity_all_levels hL hT germ_mean_property
end Formalism.FourierDecayAlt.P.CutBP
