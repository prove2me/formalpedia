-- Prove2me | solution 1 for GlobalTheory.AutFunCounterexample.GfC_inf_GinfC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:42:22.461401+00:00
-- url     : https://prove2.me/submissions/fdda6f19-6c0d-432f-9824-1badedc00b4e

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Theorems.hex_56.hex_0c.Thm_GlobalTheory_AutFunCounterexample_GA_ext
import Theorems.hex_a5.hex_80.Thm_GlobalTheory_AutFunCounterexample_tens_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AutFunCounterexample
open Matrix Formalism.UG
variable {D : D7}
namespace GlobalTheory.AutFunCounterexample
theorem _root_.solution (V : HSp D) {g : GA D V} (h₁ : g ∈ GfC V) (h₂ : g ∈ GinfC V) : g = 1 := by
  apply GA_ext
  have a := congrArg Units.val (MonoidHom.mem_ker.1 h₁)
  have b := congrArg Units.val (MonoidHom.mem_ker.1 h₂)
  exact tens_inj (F := D.host.F) (E := D.host.E) (A := Ainf D.host.F) (B := Af D.host.F) _ a b
end GlobalTheory.AutFunCounterexample
