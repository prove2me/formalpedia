-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FormNormSumIdentities.gamLev_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:01:53.28829+00:00
-- url     : https://prove2.me/submissions/851d5c4a-d4a3-4ad0-9d63-cc655691d368

import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_f6.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermConstant
import Theorems.hex_c7.hex_16.Thm_P2M_Formalism_FourierDecayAlt_P_FormNormSumIdentities_rd_pos__7ffb79bce484
import Theorems.hex_bd.hex_c4.Thm_P2M_Formalism_FourierDecayAlt_P_Jx5_rd_pos__157dd2cb063d
import Theorems.hex_64.hex_f7.Thm_P2M_Formalism_FourierDecayAlt_P_PBD_rd_pos__cb5bba46fb5e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt MeasureTheory NumberField
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.FormNormSumIdentities
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (i : ℕ) :
    0 ≤ D.GamLev S.G.k S.G.r (D.kapG (S.g : ℝ) (S6.rd E)) (D.deG (S.g : ℝ) (S6.rd E)) i := by
  have hrd := (rd_pos' (E := E)).le
  have hg : (0 : ℝ) ≤ (S.g : ℝ) := Nat.cast_nonneg _
  unfold D.GamLev
  refine Finset.prod_nonneg fun l _ => div_nonneg (zpow_nonneg ?_ _) ?_
  · unfold D.kapG; positivity
  · unfold D.deG; positivity
end Formalism.FourierDecayAlt.P.FormNormSumIdentities
