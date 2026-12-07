-- Prove2me | solution 1 for PositivityTheory.ThKF0.weil_rep_rapid_decay_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:44:33.645452+00:00
-- url     : https://prove2.me/submissions/c83c4346-8a75-4c04-92fe-0a0aeb2c9268

import Definitions.hex_22.hex_e4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFinal
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Definitions.hex_03.hex_45.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFin
import Definitions.hex_bc.hex_dc.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSob
import Definitions.hex_a3.hex_19.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowTr
import Definitions.hex_97.hex_50.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepresentationPointwiseArchimedeanDecayBound
import Theorems.hex_1f.hex_65.Thm_PositivityTheory_ThKF0_Grow_derivOK
import Theorems.hex_40.hex_9c.Thm_PositivityTheory_ThKF0_Grow_finInv
import Theorems.hex_8d.hex_90.Thm_PositivityTheory_ThKF0_Grow_htBd
import Theorems.hex_2a.hex_6b.Thm_PositivityTheory_ThKF0_Grow_sob_of
import Theorems.hex_26.hex_0f.Thm_PositivityTheory_ThKF0_Grow_trBd
import Theorems.hex_73.hex_f9.Thm_PositivityTheory_ThKF0_Grow_weil_rep_rapid_decay_of_growth
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
namespace PositivityTheory.ThKF0
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ Φ ∈ schA F (Fin n × Fin d), ∀ N : ℕ, ∃ (C : ℝ) (k : ℕ), ∀ g h (x : Fin n × Fin d → AF F),
    ‖om (g, h) Φ x‖ * (1 + ‖fun i => evI F (x i)‖) ^ N ≤ C * ((ht g : ℝ) * ht h) ^ k :=
  PositivityTheory.ThKF0.Grow.weil_rep_rapid_decay_of_growth PositivityTheory.ThKF0.Grow.htBd PositivityTheory.ThKF0.Grow.finInv
    (PositivityTheory.ThKF0.Grow.sob_of PositivityTheory.ThKF0.Grow.derivOK) PositivityTheory.ThKF0.Grow.trBd
end PositivityTheory.ThKF0
