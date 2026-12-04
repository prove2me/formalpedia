-- Prove2me | solution 1 for GlobalTheory.SBSpan.IsBox.inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:27:57.266981+00:00
-- url     : https://prove2.me/submissions/8e68f456-887a-4d4a-81c6-1e5403d3583f

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
import Theorems.hex_4a.hex_7a.Thm_GlobalTheory_SBSpan_isOpen_intG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SBSpan
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SBSpan
namespace IsBox
theorem _root_.solution {ι : Type} [Finite ι] {B : ι → ∀ v : Pl F, AddSubgroup (Fv F v)} (hB : ∀ j, IsBox (B j)) :
    IsBox (fun v => intG v ⊓ ⨅ j, B j v) := by
  refine ⟨fun v => ?_, fun v => inf_le_left, ?_⟩
  · rw [AddSubgroup.coe_inf, AddSubgroup.coe_iInf]
    exact (isOpen_intG v).inter (isOpen_iInter_of_finite fun j => (hB j).1 v)
  · filter_upwards [Filter.eventually_all.2 fun j => (hB j).2.2] with v hv
    exact inf_eq_left.2 (le_iInf fun j => (hv j).ge)
end IsBox
end GlobalTheory.SBSpan
