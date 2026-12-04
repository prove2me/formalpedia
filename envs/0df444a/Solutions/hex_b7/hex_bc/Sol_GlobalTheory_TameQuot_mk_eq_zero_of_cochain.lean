-- Prove2me | solution 1 for GlobalTheory.TameQuot.mk_eq_zero_of_cochain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:28:28.765248+00:00
-- url     : https://prove2.me/submissions/c0b80c48-a517-463d-9e48-a2b1f3d4f909

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
noncomputable section
set_option linter.unusedSectionVars false
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {l : ℕ} [Fact l.Prime] {n : ℕ} {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
omit [IsAlgClosure F Ω]
namespace GlobalTheory.TameQuot
theorem _root_.solution (f : Z2 (muDec F A l n)) (c : Dec (F := F) A → ZMod (l ^ n))
    (hc : Continuous c) (h : ∀ g k, muDec F A l n g (c k) - c (g * k) + c g = f.1 (g, k)) :
    (Submodule.Quotient.mk f : H2 (muDec F A l n)) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 ((separated_dvr_second_cohomology_mem _ _).2 ⟨c, hc, funext fun p => h p.1 p.2⟩)
end GlobalTheory.TameQuot
