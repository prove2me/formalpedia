-- Prove2me | solution 2 for GlobalTheory.Whittaker.not_isGeneric_detRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:37:17.267032+00:00
-- url     : https://prove2.me/submissions/49d6313b-2ac6-4d14-bd8d-dec325c5d5b5

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Theorems.hex_77.hex_99.Thm_GlobalTheory_Whittaker_isGeneric_iff_isGenericFor
import Theorems.hex_53.hex_97.Thm_GlobalTheory_LocGL_isGeneric_iff_isGenericFor
import Theorems.hex_75.hex_ad.Thm_GlobalTheory_LocGL_not_isGenericFor_detRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.Whittaker
variable {k : Type} [Field k] {N : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.Whittaker
theorem _root_.solution {ψ : AddChar k Circle} (hψ : ψ ≠ 1) (hN : 2 ≤ N) (χ : kˣ →* ℂˣ) :
    ¬ IsGeneric ψ (detRep (Fin N) χ) := fun h =>
  GlobalTheory.LocGL.not_isGenericFor_detRep hψ hN χ ((isGeneric_iff_isGenericFor _ _).1 h)
end GlobalTheory.Whittaker
