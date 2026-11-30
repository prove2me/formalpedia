-- Prove2me | solution 1 for PositivityTheory.HtPt.Rh.afLat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:37:50.941287+00:00
-- url     : https://prove2.me/submissions/7a4b6d68-c3d9-4485-b2d2-9be13d79f96a

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_6d.hex_71.Def_ReciprocityTheory_DualLattices_ExistsSmulMemOfMemSpan
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
import Definitions.hex_f9.hex_fa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FormMemLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rh
variable {C : Type} [Field C] (R : Type) [CommRing R] [Algebra R C]
variable {R}
namespace PositivityTheory.HtPt.Rh
theorem _root_.solution (p : ℕ) {ι : Type} [Fintype ι] (M : Submodule R ((ι → ZMod p) → C)) :
    afLat p M = (M ⊔ pFun R p _).comap (toC C R _ ∘ₗ formR R p ι) := by
  ext l
  rw [Submodule.mem_comap, Submodule.mem_sup]
  change (∃ g ∈ M, ∀ x, g x - algebraMap R C (∑ i, l i * ((x i).val : R)) ∈ pInt R p) ↔ _
  have hf : (toC C R _ ∘ₗ formR R p ι) l = fun x => algebraMap R C (∑ i, l i * ((x i).val : R)) := rfl
  rw [hf]
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, fun x => algebraMap R C (∑ i, l i * ((x i).val : R)) - g x, ?_, ?_⟩
    · rw [pFun, Submodule.mem_pi]
      intro x _
      have := neg_mem (h x)
      rwa [neg_sub] at this
    · funext x
      simp
  · rintro ⟨g, hg, z, hz, he⟩
    refine ⟨g, hg, fun x => ?_⟩
    have hx : z x ∈ pInt R p := (Submodule.mem_pi.mp hz) x (Set.mem_univ x)
    have e : g x - algebraMap R C (∑ i, l i * ((x i).val : R)) = - z x := by
      rw [← congrFun he x]
      simp
    rw [e]
    exact neg_mem hx
end PositivityTheory.HtPt.Rh
