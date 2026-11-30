-- Prove2me | solution 1 for GlobalTheory.PoitouTateConj.conjBack_mem_Dec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:40:51.042454+00:00
-- url     : https://prove2.me/submissions/c6cac612-8ed3-4aa1-8271-52702df58ceb

import Mathlib
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_0a.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CardH2GaussianField_d26bba19cb1ae273
import Definitions.hex_1b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PoitouTateDualityOfNormalised
import Theorems.hex_16.hex_be.Thm_GlobalTheory_PoitouTateConj_apply_conjBack
import Theorems.hex_86.hex_bc.Thm_GlobalTheory_PoitouTateConj_mem_Dec_of_forall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Pointwise
open GlobalTheory GlobalTheory.PoitouTateConj
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
variable (σ : Ω ≃+* Ω) (τ : F ≃+* F) (hστ : ∀ x, σ (algebraMap F Ω x) = algebraMap F Ω (τ x))
  {A A' : ValuationSubring Ω} (hA : ∀ x, σ x ∈ A' ↔ x ∈ A)
include hA
omit hA
include hA
namespace GlobalTheory.PoitouTateConj
theorem _root_.solution {g : G F Ω} (hg : g ∈ Dec (F := F) A') :
    conjBack σ τ hστ g ∈ Dec (F := F) A :=
  mem_Dec_of_forall fun x => by
    rw [← hA, apply_conjBack, apply_mem_iff_of_mem_Dec hg, hA]
end GlobalTheory.PoitouTateConj
