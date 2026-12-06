-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Dense.hl_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T19:29:08.607378+00:00
-- url     : https://prove2.me/submissions/76e37ea0-91a5-4359-8a05-5641399d07a6

import Mathlib
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_c0.hex_36.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RealInvL
import Theorems.hex_79.hex_10.Thm_PositivityTheory_RL_Der_hl_schwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal ENNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {κ : Type} [Fintype κ]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem _root_.solution (a : V) (L : V →L[ℝ] ℝ) (f : 𝓢(V, ℂ)) (t : ℝ) : ∃ G : 𝓢(V, ℂ), ∀ x, G x = hl a L t f x := by
  first
  | exact (PositivityTheory.RL.Der.hl_schwartz a L f t)
  | (intros; exact (PositivityTheory.RL.Der.hl_schwartz a L f t))
  | (apply PositivityTheory.RL.Der.hl_schwartz <;> first | assumption | infer_instance)
