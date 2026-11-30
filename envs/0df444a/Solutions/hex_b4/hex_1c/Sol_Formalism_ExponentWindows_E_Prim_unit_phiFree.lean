-- Prove2me | solution 1 for Formalism.ExponentWindows.E.Prim.unit_phiFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:25:14.646903+00:00
-- url     : https://prove2.me/submissions/c236acc3-ae9e-45f6-b12a-72ad6c40e183

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Theorems.hex_ec.hex_7f.Thm_Formalism_ExponentWindows_E_Prim_basePhiFree
import Theorems.hex_dc.hex_29.Thm_Formalism_ExponentWindows_E_Prim_ell_nonunit
import Theorems.hex_c3.hex_7e.Thm_Formalism_ExponentWindows_E_Prim_unit_phiIt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Base O} {n : ℕ}
  [NeZero n]
namespace Formalism.ExponentWindows.E.Prim
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {e : ℕ} (hB : PrimBase B ϖ e)
    {V₀ : Type} [AddCommGroup V₀] [Module (PowerSeries O) V₀] {L₀ : Lat B n V₀} {e₀ : V₀}
    (hU : PrimUnit L₀ e₀) (i : ZMod n) (k : ℕ) : L₀.PhiFree i k := by
  haveI := hB.complete
  have hl := ell_nonunit hϖ hB.one_le_e hB.assoc
  have h1 : 1 ≤ B.ℓ := by have := hB.three_le; omega
  obtain ⟨hspan, hfree⟩ := basePhiFree hl hB.e3 h1 k
  refine ⟨B.ℓ ^ k, fun t => X ^ (t : ℕ), hspan, ?_⟩
  intro m hm hsum t
  have hm' : ∀ t, ∃ a : PowerSeries O, a • e₀ = m t := fun t => by
    have := hm t
    rwa [hU.N_eq i, Submodule.mem_span_singleton] at this
  choose a' ha' using hm'
  have hz : (∑ t : Fin (B.ℓ ^ k), X ^ (t : ℕ) * (⇑B.φ)^[k] (a' t)) • e₀ = 0 := by
    rw [Finset.sum_smul, ← hsum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← ha' t, unit_phiIt hU.φ_fix, mul_smul]
  have := hfree a' (hU.tors _ hz) t
  rw [← ha' t, this, zero_smul]
end Formalism.ExponentWindows.E.Prim
