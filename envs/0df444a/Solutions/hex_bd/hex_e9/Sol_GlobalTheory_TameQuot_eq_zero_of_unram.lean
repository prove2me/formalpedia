-- Prove2me | solution 1 for GlobalTheory.TameQuot.eq_zero_of_unram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:25:19.677727+00:00
-- url     : https://prove2.me/submissions/69dcd1f4-680d-4f6a-8c10-a816beff7382

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_a2.hex_55.Thm_GlobalTheory_TameQuot_closure_frob_sup_Ine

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
omit [Fact l.Prime]
namespace GlobalTheory.TameQuot
theorem _root_.solution (hA : IsPlaceOver A v) (z : Z1 (trivDec F A l n))
    (hz : ∀ g : Dec (F := F) A, g.1 ∈ Ine (F := F) A → z.1 g = 0) {φ : Dec (F := F) A}
    (hφ : IsFrob A (normV v) φ.1) (h : z.1 φ = 0) : z = 0 := by
  have h4 : ⊤ ≤ (homOf z).ker := by
    rw [← closure_frob_sup_Ine F Ω A v hA φ hφ]
    exact Subgroup.topologicalClosure_minimal _ (sup_le (Subgroup.zpowers_le.2 h)
      fun σ hσ => hz σ hσ) ((isClosed_discrete {0}).preimage z.2.1)
  exact Subtype.ext (funext fun g => h4 (Subgroup.mem_top g))
end GlobalTheory.TameQuot
