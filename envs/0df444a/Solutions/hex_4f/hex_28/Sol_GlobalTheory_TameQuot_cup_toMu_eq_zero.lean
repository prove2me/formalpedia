-- Prove2me | solution 1 for GlobalTheory.TameQuot.cup_toMu_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:00:09.060354+00:00
-- url     : https://prove2.me/submissions/c37f2dba-581e-4767-9afb-fb1c91de24c4

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_b7.hex_bc.Thm_GlobalTheory_TameQuot_mk_eq_zero_of_cochain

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
variable (hμ : ∀ g : Dec (F := F) A, cycMod F Ω l n g.1 = 1)
include hμ
omit [IsAlgClosure F Ω]
namespace GlobalTheory.TameQuot
theorem _root_.solution (B : Z1 (trivDec F A l n) × Z1 (trivDec F A l n))
    (c : Dec (F := F) A → ZMod (l ^ n)) (hc : Continuous c)
    (h : ∀ g k, c k - c (g * k) + c g = B.1.1 g * B.2.1 k) :
    cupMu F A l n (Submodule.Quotient.mk B.1) (Submodule.Quotient.mk (toMu hμ B.2)) = 0 :=
  mk_eq_zero_of_cochain _ c hc fun g k => by
    rw [muDec_apply hμ, h, cupCocycleZ1Z1_apply, muDec_apply hμ]; rfl
end GlobalTheory.TameQuot
