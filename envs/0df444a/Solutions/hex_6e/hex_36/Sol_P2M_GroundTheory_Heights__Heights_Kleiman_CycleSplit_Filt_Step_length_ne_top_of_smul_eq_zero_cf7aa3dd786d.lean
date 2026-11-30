-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CycleSplit_Filt_Step_length_ne_top_of_smul_eq_zero_cf7aa3dd786d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:40:26.45282+00:00
-- url     : https://prove2.me/submissions/79ddb8b9-5b20-4a97-bf3a-982e85336fe3

import Mathlib
import Definitions.hex_f1.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CycleSplitFiltStepSt
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
import Definitions.hex_d1.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSurjectiveClosed
import Definitions.hex_e7.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCycleSplitFiltStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CycleSplit GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.Filt GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.Filt.Step
namespace GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.Filt.Step
theorem _root_.solution {S : Type u} [CommRing S] {T : Type w} [AddCommGroup T] [Module S T]
    [Module.Finite S T] (𝔪 : Ideal S) [𝔪.IsMaximal] (h : ∀ a ∈ 𝔪, ∀ t : T, a • t = 0) :
    Module.length S T ≠ ⊤ := by
  let := Ideal.Quotient.field 𝔪
  have hT : Module.IsTorsionBySet S T 𝔪 := by
    intro t a
    exact h a a.2 t
  let : Module (S ⧸ 𝔪) T := hT.module
  have : IsScalarTower S (S ⧸ 𝔪) T := hT.isScalarTower
  have : Module.Finite (S ⧸ 𝔪) T := Module.Finite.of_restrictScalars_finite S (S ⧸ 𝔪) T
  rw [Module.length_eq_of_surjective (R := S ⧸ 𝔪) (M := T) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top
end GroundTheory.Heights₂.Heights.Kleiman.CycleSplit.Filt.Step
