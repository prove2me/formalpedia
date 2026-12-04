-- Prove2me | solution 1 for GlobalTheory.TameQuot.index_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:40:41.504429+00:00
-- url     : https://prove2.me/submissions/769d9989-d5d8-468e-855e-4d9c943bd345

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_c5.hex_6f.Thm_GlobalTheory_TameQuot_exists_openNormal_le
import Theorems.hex_a0.hex_cb.Thm_GlobalTheory_TameQuot_exists_coprime_pow_of_mem_ineKer
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_50.hex_30.Thm_GlobalTheory_IsKroneckerChar_ne_one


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
namespace GlobalTheory.TameQuot
theorem _root_.solution : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 F)), IsPlaceOver A v → ((l : ℕ) : 𝓞 F) ∉ v.asIdeal → ∀ U : Subgroup (ineKer F A l), U.Normal → IsOpen (U : Set (ineKer F A l)) → U.index.Coprime l := by
  intro F Ω _ _ _ _ _ l _ A v hA hl U hn hU
  have : IsGalois F Ω := IsAlgClosure.isGalois F Ω
  obtain ⟨H, hH, hHo, hHU⟩ := exists_openNormal_le hU
  have := Subgroup.quotient_finite_of_isOpen _ hHo
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : U.FiniteIndex := Subgroup.finiteIndex_of_le (H := H.subgroupOf _) fun σ hσ => hHU σ hσ
  refine ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun h => ?_).symm
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := ineKer F A l ⧸ U) l h
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨m, hm, h⟩ := exists_coprime_pow_of_mem_ineKer hA hl hH hHo σ.2
  have h1 : (QuotientGroup.mk σ : _ ⧸ U) ^ m = 1 := (QuotientGroup.eq_one_iff _).2 (hHU (σ ^ m) h)
  rw [← orderOf_dvd_iff_pow_eq_one, hx] at h1
  exact (Fact.out : l.Prime).ne_one (Nat.Coprime.eq_one_of_dvd hm.symm h1)
end GlobalTheory.TameQuot
