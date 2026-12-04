-- Prove2me | solution 1 for GlobalTheory.MomT.ThShape.reps_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:37:35.043635+00:00
-- url     : https://prove2.me/submissions/da0f621a-dc1a-4c92-9349-1e21dcdd7188

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ThShape
variable {H V : Type} [AddCommGroup H] [AddCommGroup V]
namespace GlobalTheory.MomT.ThShape
theorem _root_.solution (f : H →+ V) (hf : Function.Injective f) {Λ B : AddSubgroup H} {R : Finset H} (hR : IsReps Λ B R) :
    IsReps (Λ.map f) (B.map f) (R.map ⟨f, hf⟩) := by
  obtain ⟨h1, h2, h3⟩ := hR
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact ⟨y, h1 y hy, rfl⟩
  · intro x hx x' hx' h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hx'
    obtain ⟨l, hl, e⟩ := h
    have : l = y - y' := hf (by rw [map_sub]; exact e)
    rw [h2 y hy y' hy' (this ▸ hl)]
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, h⟩ := h3 y hy
    exact ⟨f x, Finset.mem_map.2 ⟨x, hx, rfl⟩, y - x, h, map_sub f y x⟩
end GlobalTheory.MomT.ThShape
