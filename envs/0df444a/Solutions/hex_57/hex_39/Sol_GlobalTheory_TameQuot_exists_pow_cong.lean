-- Prove2me | solution 1 for GlobalTheory.TameQuot.exists_pow_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:59:48.333556+00:00
-- url     : https://prove2.me/submissions/53bbef0a-9163-4e31-89dc-4217e7f91b7b

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_27.hex_d7.Thm_GlobalTheory_TameQuot_exists_pow_of_finite
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_83.hex_e8.Thm_ReciprocityTheory_Gal_primeBelow_smul
import Theorems.hex_9d.hex_72.Thm_ReciprocityTheory_Gal_under_primeBelow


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
open scoped Pointwise
namespace GlobalTheory.TameQuot
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)} (hA : IsPlaceOver A v)
    {g : G F Ω} (hg : g ∈ Dec (F := F) A) (X : Finset (IntCl F Ω)) :
    ∃ i : ℕ, ∀ b ∈ X, A.valuation (g b - (b : Ω) ^ normV v ^ i) < 1 := by
  classical
  set Q := primeBelow (F := F) A with hQ
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : Q.LiesOver v.asIdeal := ⟨(under_primeBelow hA).symm⟩
  have : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 F) Q
    (by rw [show Ideal.comap (algebraMap (𝓞 F) (IntCl F Ω)) Q = v.asIdeal from
      under_primeBelow hA]; exact v.isMaximal)
  let : Field (IntCl F Ω ⧸ Q) := Ideal.Quotient.field Q
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  have : Algebra.IsIntegral (𝓞 F ⧸ v.asIdeal) (IntCl F Ω ⧸ Q) :=
    Ideal.Quotient.algebra_isIntegral_of_liesOver Q v.asIdeal
  have : Algebra.IsAlgebraic (𝓞 F ⧸ v.asIdeal) (IntCl F Ω ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  have hgQ : g ∈ MulAction.stabilizer (G F Ω) Q := by
    show g • Q = Q
    rw [hQ, ← primeBelow_smul, mem_Dec.1 hg]
  obtain ⟨i, hi⟩ := exists_pow_of_finite
    (Ideal.Quotient.stabilizerHom Q v.asIdeal (G F Ω) ⟨g, hgQ⟩) (X.image (Ideal.Quotient.mk Q))
  refine ⟨i, fun b hb => ?_⟩
  have h1 : Ideal.Quotient.mk Q (g • b) = _ := hi _ (Finset.mem_image_of_mem _ hb)
  have h2 : g • b - b ^ normV v ^ i ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, h1, Fintype.card_eq_nat_card]
    exact sub_self _
  exact h2
end GlobalTheory.TameQuot
