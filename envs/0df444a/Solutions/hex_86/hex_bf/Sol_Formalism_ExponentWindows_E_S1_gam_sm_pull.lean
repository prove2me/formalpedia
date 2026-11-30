-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.gam_sm_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:32:41.024299+00:00
-- url     : https://prove2.me/submissions/de913c9c-a2b0-4613-8604-b175f04f5667

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_91.hex_e8.Thm_Formalism_ExponentWindows_E_S1_mem_sm
import Theorems.hex_9e.hex_57.Thm_Formalism_ExponentWindows_E_S1_gam_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution (h1 : ∀ i, ∀ v ∈ L.N i, L.γ i v - v ∈ sm X (L.N i)) (c : ZMod n) (k : ℕ)
    {f : PowerSeries O} (hf : B.γ f ∈ Ideal.span {f}) {v : V} (hv : v ∈ sm f (L.pull c k)) :
    L.γ (c + (k : ZMod n)) v ∈ sm f (L.pull c k) := by
  obtain ⟨u, hu, rfl⟩ := mem_sm.1 hv
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hf
  refine mem_sm.2 ⟨a • L.γ (c + (k : ZMod n)) u, Submodule.smul_mem _ _ (gam_pull L h1 c k hu), ?_⟩
  rw [L.γ_semi, ← ha, smul_smul, mul_comm]
end Formalism.ExponentWindows.E.S1
