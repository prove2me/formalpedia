-- Prove2me | solution 1 for GlobalTheory.WeilVacCollapse.eq_zero_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:50.834784+00:00
-- url     : https://prove2.me/submissions/75f4da27-af2c-4112-8b4c-38819c177c15

import Mathlib
import Definitions.hex_8e.hex_bf.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilUnr
import Definitions.hex_44.hex_3b.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_SymplHAddRight
import Theorems.hex_fb.hex_44.Thm_GlobalTheory_WeilVacCollapse_heis_heis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.WeilVacCollapse
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.WeilVacCollapse
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (L : AddSubgroup (WA V W))
    {u u' : WA V W} (hu : u ∈ L) (hu' : u' ∈ L) (hne : ψ (symplH V W u u') ≠ 1)
    (f : WA V W → ℂ) (hf : ∀ x ∈ L, Heisenberg₂ ψ V W x f = f) : f = 0 := by
  funext w
  have h := heis_heis ψ V W u u' f w
  rw [hf u' hu', hf u hu, hf _ (L.add_mem hu hu')] at h
  have : (ψ (symplH V W u u') - 1) * f w = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) hne
  · exact h1
end GlobalTheory.WeilVacCollapse
