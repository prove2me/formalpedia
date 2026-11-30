-- Prove2me | solution 1 for GlobalTheory.QuadricSection.measurable_sectMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:13:44.364965+00:00
-- url     : https://prove2.me/submissions/d8f2530d-f4b1-4e89-a0e2-170de0f8bb97

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Theorems.hex_ab.hex_93.Thm_GlobalTheory_QuadricSection_measurable_qrefl
import Theorems.hex_c7.hex_72.Thm_GlobalTheory_QuadricSection_measurable_qf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory GlobalTheory.QuadricSection
open GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
open MeasureTheory Matrix
namespace GlobalTheory.QuadricSection
namespace _root_.GlobalTheory.QuadricSection
theorem _root_.solution {P Q : ℕ} (β : ℝ) (x₀ : _root_.GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding.Sp P Q)
    (i j : Fin P ⊕ Fin Q) :
    Measurable fun y => _root_.GlobalTheory.QuadricSection.sectMat β x₀ y i j := by
  classical
  have hset1 : MeasurableSet {y : _root_.GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding.Sp P Q | _root_.GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding.qf y = β} :=
    _root_.GlobalTheory.QuadricSection.measurable_qf (measurableSet_singleton β)
  have hcoef : Measurable fun y : _root_.GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding.Sp P Q =>
      _root_.GlobalTheory.QuadricSection.coef (_root_.Formalism.UG.Jpq P Q) x₀ y := by
    refine Continuous.measurable ?_
    unfold _root_.GlobalTheory.QuadricSection.coef
    exact (continuous_star.comp (continuous_const.sub continuous_id)).dotProduct continuous_const
  have hset2 : MeasurableSet {y : _root_.GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding.Sp P Q |
      _root_.GlobalTheory.QuadricSection.coef (_root_.Formalism.UG.Jpq P Q) x₀ y = 0} :=
    hcoef (measurableSet_singleton 0)
  have heq : (fun y => _root_.GlobalTheory.QuadricSection.sectMat β x₀ y i j) = fun y =>
      if _root_.GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding.qf y = β then
        (if _root_.GlobalTheory.QuadricSection.coef (_root_.Formalism.UG.Jpq P Q) x₀ y = 0 then
          -_root_.GlobalTheory.QuadricSection.qrefl (_root_.Formalism.UG.Jpq P Q) x₀ (-y) i j
        else _root_.GlobalTheory.QuadricSection.qrefl (_root_.Formalism.UG.Jpq P Q) x₀ y i j)
      else (1 : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) i j := by
    funext y
    unfold _root_.GlobalTheory.QuadricSection.sectMat
    split_ifs <;> rfl
  rw [heq]
  refine Measurable.ite hset1 (Measurable.ite hset2 ?_ ?_) measurable_const
  · exact ((_root_.GlobalTheory.QuadricSection.measurable_qrefl _ x₀ i j).comp measurable_neg).neg
  · exact _root_.GlobalTheory.QuadricSection.measurable_qrefl _ x₀ i j
end _root_.GlobalTheory.QuadricSection
end GlobalTheory.QuadricSection
