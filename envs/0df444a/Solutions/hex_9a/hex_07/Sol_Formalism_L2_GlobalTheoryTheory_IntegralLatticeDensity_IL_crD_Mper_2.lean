-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL.crD_Mper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:00:16.591613+00:00
-- url     : https://prove2.me/submissions/6c4dd724-6db2-486c-a74e-13601eee08ca

import Mathlib
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_e3.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EpEqOneIff
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Theorems.hex_7f.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_crD_shift
import Theorems.hex_8d.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_ep_mul_conj
import Theorems.hex_98.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IL_ep_eq_one_iff
import Theorems.hex_83.hex_a6.Thm_UpperTheory_Reformulated_B_Qj15_ep_eq_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open scoped Pointwise ENNReal Function
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
theorem _root_.solution (T : Tor D) {La₁ La₂ : AddSubgroup (VC D N N')} {G : VC D N N' → ℂ}
    (hG : G ∈ ThSp D T La₁) (hZ : ∀ x ∈ La₂, ∀ y ∈ La₂, ∃ b : ℤ, (Hf D T x y).im = b)
    {x x' : VC D N N'} (hx : x ∈ La₂) (hx' : x' ∈ La₂) :
    ∀ m ∈ La₁ ⊓ La₂, ∀ z, crD T (trm T G x) (trm T G x') (z + m) =
      crD T (trm T G x) (trm T G x') z := by
  intro m hm z
  rw [crD_shift T hG hm.1, ep_mul_conj]
  obtain ⟨b, hb⟩ := hZ (x - x') (La₂.sub_mem hx hx') m hm.2
  rw [hb, (ep_eq_one_iff _).2 ⟨b, rfl⟩, one_mul]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IL
