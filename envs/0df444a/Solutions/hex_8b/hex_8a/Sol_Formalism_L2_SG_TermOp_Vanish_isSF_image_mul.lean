-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.isSF_image_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:00:45.253063+00:00
-- url     : https://prove2.me/submissions/3da5bad6-defc-4df7-b234-60936786752f

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution {S S' : Set G} (z : G) (hS : ∀ s, s ∈ S' ↔ z⁻¹ * s * z ∈ S) {Ω : Set G}
    (hΩ : IsSF S Ω) : IsSF S' ((fun x => z * x) '' Ω) := by
  obtain ⟨hm, hcov, hstr⟩ := hΩ
  refine ⟨(measurableEmbedding_mulLeft z).measurableSet_image.2 hm, ?_, ?_⟩
  · intro x
    obtain ⟨s, hs, hsx⟩ := hcov (z⁻¹ * x)
    refine ⟨z * s * z⁻¹, (hS _).2 (by rw [show z⁻¹ * (z * s * z⁻¹) * z = s by group]; exact hs), s * (z⁻¹ * x), hsx, ?_⟩
    show z * (s * (z⁻¹ * x)) = z * s * z⁻¹ * x
    group
  · rintro x ⟨y, hy, rfl⟩ s hs ⟨y', hy', hyy⟩
    have hyy' : z * y' = s * (z * y) := hyy
    have h1 : z⁻¹ * s * z ∈ S := (hS s).1 hs
    have e : (z⁻¹ * s * z) * y = y' := by
      calc (z⁻¹ * s * z) * y = z⁻¹ * (s * (z * y)) := by group
        _ = z⁻¹ * (z * y') := by rw [hyy']
        _ = y' := by group
    have h3 := hstr y hy _ h1 (by rw [e]; exact hy')
    calc s = z * (z⁻¹ * s * z) * z⁻¹ := by group
      _ = 1 := by rw [h3]; group
end Formalism.L2.SG.TermOp.Vanish
