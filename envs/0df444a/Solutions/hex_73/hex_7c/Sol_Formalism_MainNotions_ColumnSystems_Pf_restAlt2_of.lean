-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restAlt2_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:35:20.803888+00:00
-- url     : https://prove2.me/submissions/21df1a2b-cf9a-4cdc-ba50-c17e5ce4c7c7

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Theorems.hex_af.hex_f4.Thm_Formalism_MainNotions_ColumnSystems_Pf_rank_alternative_lower
import Theorems.hex_e0.hex_9d.Thm_Formalism_MainNotions_ColumnSystems_Pf_threshold_standard_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_30.hex_f2.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_and
import Theorems.hex_72.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} (hSeg : RestSegLow) (hDim : DimHHAt) (hCZ : CharZeroAt) : RemainderSegmentBoundSecond D := by
  refine TransportedAlt.mono ?_ (threshold_standard_one.and hSeg)
  rintro C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc ⟨hs, hseg⟩
  refine ⟨3, by norm_num, fun Ckap hCk => ?_⟩
  intro X _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ jO w hS hH hc m hm
  have hD1 : D1num X := ⟨hS.1.prime, hS.1.five_le, hS.1.two_le, hS.1.even⟩
  have h := hs X hD1 hH hc
  have := hCZ X.p X.n' W Qq O Kf ι σ jO w hS
  have hd := hDim Kf X.n' X.m X.TT X.aT X.bT (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _))
  exact rank_alternative_lower h hCk hm
    (fun j => (segRank O X.p X.m (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (segAPlus X.TT X.aT j) m : ℝ))
    (fun j => Nat.cast_nonneg _) _ (by rw [hd]; push_cast; rfl)
    (fun j hr => hseg X W Qq O Kf ι σ jO w hS hH hc j m hm hr)
end Formalism.MainNotions.ColumnSystems.Pf
