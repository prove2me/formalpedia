-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierSz.glob_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:47:39.249371+00:00
-- url     : https://prove2.me/submissions/ac1e3673-fa63-4dba-a79a-7c8993f6cafb

import Mathlib
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_de.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupremumAIsMajorant
import Definitions.hex_e5.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierSizes
import Theorems.hex_c1.hex_10.Thm_Formalism_L2_SG_Pf_CarrierSz_g_pos
import Theorems.hex_ad.hex_62.Thm_Formalism_L2_SG_Pf_CarrierSz_long_cut_num

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierSz
open Formalism.FourierDecayAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.L2.SG.Pf.CarrierSz
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) {C' Cl Cg cb Cu cT CT : ℝ} (h : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT)
    (hCl : ClCut 0 ≤ Cl) (S : C.HidaSetting E Wp Wq) (hr : S.G.r = D.R.rS) (hDel : S.G.Del = (D.s.Del : ℝ))
    (hv : S.G.v = D.host.v) (hg1 : S.G.g1 = D.host.g 0) (hg2 : S.G.g2 = D.host.g 1) :
    0 < S.G.g ∧ 0 < S.G.v ∧ 0 < S.G.lenI := by
  have hc := (long_cut_num D large₂ h 0 le_rfl hCl).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hv1, -⟩ := h
  have hp := g_pos D
  refine ⟨?_, ?_, ?_⟩
  · unfold Sz.Glob.g
    rw [hg1, hg2]
    exact mul_pos (by exact_mod_cast hp.1) (by exact_mod_cast hp.2)
  · rw [hv]; linarith
  · unfold Sz.Glob.lenI
    rw [hDel]
    have : (0 : ℝ) < 6 * (20 * ((D.R.rS : ℝ) + 1)) ^ 3 + 6 * (20 * ((D.R.rS : ℝ) + 1)) := by positivity
    linarith
end Formalism.L2.SG.Pf.CarrierSz
