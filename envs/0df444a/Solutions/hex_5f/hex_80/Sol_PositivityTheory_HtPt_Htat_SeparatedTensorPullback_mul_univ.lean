-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.SeparatedTensorPullback.mul_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:08:55.780245+00:00
-- url     : https://prove2.me/submissions/b6ede5e2-3e91-4944-a02f-f77b2908922a

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_78.hex_a2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfSec
import Definitions.hex_fb.hex_79.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfMul
import Theorems.hex_0a.hex_6a.Thm_PositivityTheory_HtPt_Htat_SeparatedTensorPullback_sec_prod_zero
import Theorems.hex_2e.hex_df.Thm_PositivityTheory_HtPt_Htat_SeparatedTensorPullback_pull
import Theorems.hex_dc.hex_c5.Thm_PositivityTheory_HtPt_Htat_SeparatedTensorPullback_appTop_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.SeparatedTensorPullback
variable {R : Type} [CommRing R] [IsDomain R]
variable {T : Type} [CommGroup T]
namespace PositivityTheory.HtPt.Htat.SeparatedTensorPullback
theorem _root_.solution [Finite T] (Γ : QFGroup R T) (χ : T →* Rˣ) (s : Γ(Γ.G.left, ⊤))
    (hs : Γ.HasValues s (fun t => ((χ t : Rˣ) : R))) :
    (fst Γ.G Γ.G * snd Γ.G Γ.G).left.appTop s =
      (fst Γ.G Γ.G).left.appTop s * (snd Γ.G Γ.G).left.appTop s := by
  rw [← sub_eq_zero]
  refine sec_prod_zero Γ _ fun a b => ?_
  rw [map_sub, map_mul, pull, pull, pull, comp_mul, lift_fst, lift_snd, ← map_mul, appTop_pt Γ s _ hs,
    appTop_pt Γ s _ hs, appTop_pt Γ s _ hs, ← map_mul, ← map_mul, map_mul χ, Units.val_mul, sub_self]
end PositivityTheory.HtPt.Htat.SeparatedTensorPullback
