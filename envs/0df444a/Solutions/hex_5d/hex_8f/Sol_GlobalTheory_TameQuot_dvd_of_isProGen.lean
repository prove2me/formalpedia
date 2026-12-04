-- Prove2me | solution 1 for GlobalTheory.TameQuot.dvd_of_isProGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:40:29.748712+00:00
-- url     : https://prove2.me/submissions/2103b010-bab5-4519-a339-4c393844572c

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_3c.hex_95.Thm_GlobalTheory_TameQuot_eq_zero_of_mem_ineKer
import Theorems.hex_a4.hex_15.Thm_GlobalTheory_TameQuot_ineKer_le_Ine
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec
import Theorems.hex_f2.hex_95.Thm_ReciprocityTheory_Gal_isClosed_Dec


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
namespace GlobalTheory.TameQuot
theorem _root_.solution (z : Z1 (trivDec F A l n)) {γ σ : Dec (F := F) A}
    (hγ : IsProGen F A l γ.1) (hσ : σ.1 ∈ Ine (F := F) A) : z.1 γ ∣ z.1 σ := by
  let S : Subgroup (Dec (F := F) A) :=
    (AddSubgroup.toSubgroup (Ideal.span {z.1 γ}).toAddSubgroup).comap (homOf z)
  have hS : IsClosed (S : Set (Dec (F := F) A)) :=
    (isClosed_discrete (Ideal.span {z.1 γ} : Set (ZMod (l ^ n)))).preimage z.2.1
  have hc : IsClosed ((S.map (Dec (F := F) A).subtype : Subgroup (G F Ω)) : Set (G F Ω)) :=
    (isClosed_Dec A).isClosedEmbedding_subtypeVal.isClosedMap _ hS
  have h1 : Subgroup.zpowers (γ : G F Ω) ⊔ ineKer F A l ≤ S.map (Dec (F := F) A).subtype := by
    refine sup_le (Subgroup.zpowers_le.2 ⟨γ, Ideal.mem_span_singleton_self _, rfl⟩) fun τ hτ => ?_
    refine ⟨⟨τ, Ine_le_Dec A (ineKer_le_Ine A l hτ)⟩, ?_, rfl⟩
    change z.1 _ ∈ Ideal.span {z.1 γ}
    rw [eq_zero_of_mem_ineKer z (σ := ⟨τ, _⟩) hτ]
    exact zero_mem _
  obtain ⟨τ, hτ, e⟩ := Subgroup.topologicalClosure_minimal _ h1 hc (hγ.2 hσ)
  obtain rfl : τ = σ := Subtype.ext e
  exact Ideal.mem_span_singleton.1 hτ
end GlobalTheory.TameQuot
