-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_chartIntegral_flat_c0e008d21732
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:06:58.486132+00:00
-- url     : https://prove2.me/submissions/955f2069-ed3c-41fb-abfa-b1330097d206

import Mathlib
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_96.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_InhabitantsExt
import Theorems.hex_68.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtInhabitants_piece_flat_783012ee46db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtInhabitants
namespace GroundTheory.Heights₂.Heights.EffectiveHS.ExtInhabitants
theorem _root_.solution (f : Fin (flatAtlas 1).n → (Fin 1 → ℂ) → ℝ≥0∞) :
    chartIntegral (flatAtlas 1) f = ∫⁻ y, f c0 y := by
  unfold chartIntegral
  rw [Fintype.sum_subsingleton _ c0, piece_flat, Measure.restrict_univ]
  simp
end GroundTheory.Heights₂.Heights.EffectiveHS.ExtInhabitants
