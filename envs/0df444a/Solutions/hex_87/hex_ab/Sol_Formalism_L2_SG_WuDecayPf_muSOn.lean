-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.muSOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:32:22.845249+00:00
-- url     : https://prove2.me/submissions/f462f687-33ef-4c42-9a8c-a83ac8e795ef

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_24.hex_79.Thm_Formalism_L2_SG_WuDecayPf_mul_mem_sinfU
import Theorems.hex_54.hex_99.Thm_Formalism_L2_SG_WuDecayPf_isClosed_sinfU
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution (u : D.what₂.Word) : MuSOn X u := by
  have : SigmaFinite (X.muN u) := (X.muN_haar u).1
  have : SigmaFinite (X.muH u) := (X.muH_haar u).1
  have hN0 : ∀ᵐ x ∂(X.muN u), x ∈ X.NinfU u := ae_iff.2 (X.muN_haar u).2.2.1
  have hH0 : ∀ᵐ x ∂(X.muH u), x ∈ Hset X.B.I (Set.range (fun c => crdOf X.B.I X.ιE X.bas (X.eX c)) ∪
      Set.range (fun c => crdOf X.B.I X.ιE X.bas (X.fY c)) ∪ {crdOf X.B.I X.ιE X.bas (X.zu u)}) :=
    ae_iff.2 (X.muH_haar u).2.2.1
  have hN : ∀ᵐ p ∂((X.muN u).prod (X.muH u)), p.1 ∈ X.NinfU u :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hN0
  have hH : ∀ᵐ p ∂((X.muN u).prod (X.muH u)), p.2 ∈ Hset X.B.I (Set.range (fun c => crdOf X.B.I X.ιE X.bas (X.eX c)) ∪
      Set.range (fun c => crdOf X.B.I X.ιE X.bas (X.fY c)) ∪ {crdOf X.B.I X.ιE X.bas (X.zu u)}) :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hH0
  unfold MuSOn muS
  refine (ae_map_iff measurable_mul.aemeasurable ?_).2 ?_
  · exact (isClosed_sinfU X u).measurableSet
  · filter_upwards [hN, hH] with p h1 h2
    exact mul_mem_sinfU X u _ _ h1 h2
end Formalism.L2.SG.WuDecayPf
