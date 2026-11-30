-- Prove2me | solution 1 for GlobalTheory.Published.PoitouTate.Model.inv_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:19:09.583811+00:00
-- url     : https://prove2.me/submissions/0bac4645-3318-4c0f-8e05-37b41e96509f

import Mathlib
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
import Theorems.hex_37.hex_40.Thm_GlobalTheory_Published_PoitouTate_Model_exists_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PoitouTate GlobalTheory.Published.PoitouTate.Model
namespace GlobalTheory.Published.PoitouTate.Model
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] {l : ℕ} [hl : Fact l.Prime] {r : ℕ} (hr : 0 < r) {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ (l ^ r)) {inv inv' : InvFam F Ω l r} (h : IsLocalInvariants ζ inv)
    (h' : IsLocalInvariants ζ inv') {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
    (hA : IsPlaceOver A v) : inv A = inv' A := by
  obtain ⟨x, hx⟩ := exists_eq_one hr hζ hA
  refine LinearMap.ext fun w => ?_
  have e : w = inv A w • x := (h.1 A v hA).1.1 (by
    rw [map_smul, hx _ (h.1 A v hA).2, smul_eq_mul, mul_one])
  conv_rhs => rw [e, map_smul, hx _ (h'.1 A v hA).2, smul_eq_mul, mul_one]
end GlobalTheory.Published.PoitouTate.Model
