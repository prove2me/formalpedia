-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DiscriminantUnit.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:14:35.055382+00:00
-- url     : https://prove2.me/submissions/5d09621b-936e-4edc-a12b-690ec7b0423d

import Mathlib
import Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
import Definitions.hex_d6.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticConditionFour

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiscriminantUnit
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.DiscriminantUnit
theorem _root_.solution {S : Type*} [CommRing S] (σS : S →+* S) (hinv : ∀ a, σS (σS a) = a) {u t w : S}
    (hu : σS u = -u) (ht : σS t = t) (h2 : t * 2 = 1) (hw : w * u = 1) :
    IsUnit (u - σS u) ∧ ∀ a, ∃ x y, σS x = x ∧ σS y = y ∧ a = x + y * u := by
  have hσw : σS w = -w := by
    have h1 : σS w * σS u = 1 := by rw [← map_mul, hw, map_one]
    rw [hu] at h1
    linear_combination (-w) * h1 - (σS w) * hw
  refine ⟨isUnit_iff_exists_inv.2 ⟨t * w, ?_⟩, fun a => ⟨(a + σS a) * t, (a - σS a) * t * w, ?_, ?_, ?_⟩⟩
  · rw [hu]
    linear_combination (w * u) * h2 + hw
  · rw [map_mul, map_add, hinv, ht]
    ring
  · rw [map_mul, map_mul, map_sub, hinv, ht, hσw]
    ring
  · linear_combination (-a) * h2 - (a - σS a) * t * hw
end GlobalTheory.CompanionTheory.DiscriminantUnit
