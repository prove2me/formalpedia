-- Prove2me | solution 1 for GroundTheory.ProfCoh.isZero_groupCohomology_one_galUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:01:51.761164+00:00
-- url     : https://prove2.me/submissions/939d9be2-cb18-4fe2-bf26-2dc0149c19f6

import Mathlib
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_45.hex_49.Def_GroundTheory_ProfiniteCohomology_AdditiveHilbert
import Definitions.hex_69.hex_f3.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_UnitsInflationCochainsFHomApply
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory CategoryTheory.Limits groupCohomology IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (K E : Type u) [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] : IsZero (groupCohomology (galUnits.{u} K E) 1) := by
  have hz : ∀ x : groupCohomology (galUnits.{u} K E) 1, x = 0 := fun x =>
    H1_induction_on x fun f => by
      rw [H1π_eq_zero_iff]
      have hf := (mem_cocycles₁_iff (A := galUnits.{u} K E) f).1 f.2
      obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
        (fun σ => Additive.toMul (α := Eˣ) (f σ)) fun g h =>
          congrArg (Additive.toMul (α := Eˣ)) (hf g h)
      exact ⟨Additive.ofMul β, funext fun σ => congrArg (Additive.ofMul (α := Eˣ)) (hβ σ)⟩
  have : Subsingleton (groupCohomology (galUnits.{u} K E) 1) := ⟨fun a b => by rw [hz a, hz b]⟩
  exact ModuleCat.isZero_of_subsingleton _
end GroundTheory.ProfCoh
