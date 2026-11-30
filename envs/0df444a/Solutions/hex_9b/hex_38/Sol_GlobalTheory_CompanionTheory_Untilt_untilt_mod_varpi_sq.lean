-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Untilt.untilt_mod_varpi_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:01:23.363895+00:00
-- url     : https://prove2.me/submissions/4da0a983-aa17-489c-b050-7df7654087e2

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_31.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComparableQuotientOfValuation
import Definitions.hex_d2.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectivePreservesClosednessComparability
import Definitions.hex_ec.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpSurjectiveKerSpan
import Definitions.hex_03.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimeRootValuationQuotient
import Theorems.hex_3a.hex_21.Thm_CrystallineSemistableComparison_PAlg_frob_bijective
import Theorems.hex_7a.hex_cc.Thm_CrystallineSemistableComparison_PAlg_sharp_pi
import Theorems.hex_50.hex_41.Thm_GlobalTheory_CompanionTheory_SurjPass_absolutely_closed_comparable_surjective
import Theorems.hex_1f.hex_d1.Thm_GlobalTheory_CompanionTheory_Untilt_sharp_map_surjective_ker
import Theorems.hex_64.hex_f8.Thm_GlobalTheory_CompanionTheory_ValQuot_valuation_comparable_quotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Untilt
namespace GlobalTheory.CompanionTheory.Untilt
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l), A.IsTest →
    ∃ ϖ : A.U, ϖ ^ l = (l : A.U) ∧ R.Val0 (A.U ⧸ Ideal.span {ϖ ^ 2}) ∧
      R.Aic (A.U ⧸ Ideal.span {ϖ ^ 2}) := by
  intro l _ A hA
  obtain ⟨t, ht⟩ := A.frob_bijective.2 A.pi
  have ht' : t ^ l = A.pi := ht
  have hpow : A.sharp t ^ l = (l : A.U) := by
    rw [← map_pow, ht', A.sharp_pi]
  refine ⟨A.sharp t, hpow, ?_⟩
  have hle : Ideal.span {(l : A.U) ^ 1} ≤ Ideal.span {A.sharp t ^ 2} := by
    rw [pow_one, ← hpow]
    exact Ideal.span_singleton_le_span_singleton.2
      (pow_dvd_pow _ (Fact.out : l.Prime).two_le)
  obtain ⟨hsurj, hker⟩ := sharp_map_surjective_ker A
  let g : A.A →+* A.U ⧸ Ideal.span {A.sharp t ^ 2} :=
    (Ideal.Quotient.factor hle).comp A.aToU1
  have hg : Function.Surjective g :=
    (Ideal.Quotient.factor_surjective hle).comp hsurj
  have hπ : ∀ a ∈ Ideal.span {A.pi}, g a = 0 := fun a ha => by
    rw [← hker] at ha
    change Ideal.Quotient.factor hle (A.aToU1 a) = 0
    rw [RingHom.mem_ker.1 ha, map_zero]
  let g' : A.A ⧸ Ideal.span {A.pi} →+* A.U ⧸ Ideal.span {A.sharp t ^ 2} :=
    Ideal.Quotient.lift _ g hπ
  have hg' : Function.Surjective g' := Ideal.Quotient.lift_surjective_of_surjective _ hπ hg
  exact ⟨(GlobalTheory.CompanionTheory.SurjPass.absolutely_closed_comparable_surjective g' hg').2
      (GlobalTheory.CompanionTheory.ValQuot.valuation_comparable_quotient A.pi hA.2),
    (GlobalTheory.CompanionTheory.SurjPass.absolutely_closed_comparable_surjective g hg).1 hA.1⟩
end GlobalTheory.CompanionTheory.Untilt
