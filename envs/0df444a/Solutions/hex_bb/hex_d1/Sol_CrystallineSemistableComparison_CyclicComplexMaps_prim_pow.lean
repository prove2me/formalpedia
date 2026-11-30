-- Prove2me | solution 1 for CrystallineSemistableComparison.CyclicComplexMaps.prim_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:35:52.789589+00:00
-- url     : https://prove2.me/submissions/eb5d867f-17a7-4653-adca-318bc19e6fcf

import Mathlib
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Definitions.hex_7f.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ReductionLemmas
import Theorems.hex_25.hex_c3.Thm_CrystallineSemistableComparison_CyclicComplexMaps_cyc_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison CrystallineSemistableComparison.CyclicComplexMaps
open GlobalTheory.EtC
namespace CrystallineSemistableComparison.CyclicComplexMaps
theorem _root_.solution {Q q : ℕ} [NeZero Q] (h : q ∣ Q) {A : Type} [CommRing A] (ζ : Prim Q A) :
    ∃ ξ : Prim q A, ξ.1 = ζ.1 ^ (Q / q) := by
  have hQ : Q ≠ 0 := NeZero.ne Q
  refine ⟨Subtype.mk (ζ.1 ^ (Q / q)) ⟨?_, ?_⟩, rfl⟩
  · have hmul : (q : A) * ((Q / q : ℕ) : A) = (Q : A) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' h]
    exact isUnit_of_mul_isUnit_left (by rw [hmul]; exact ζ.2.1)
  · obtain ⟨r, hr⟩ := cyc_dvd Q q hQ h
    have h0 : Polynomial.aeval ζ.1 ((Polynomial.cyclotomic q ℤ).comp (Polynomial.X ^ (Q / q))) = 0 := by
      rw [hr, map_mul, ζ.2.2, zero_mul]
    rwa [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X] at h0
end CrystallineSemistableComparison.CyclicComplexMaps
