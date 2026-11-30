-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RootsLC.exists_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:07:12.202131+00:00
-- url     : https://prove2.me/submissions/22b49692-2583-4aae-951b-c2fa184c855d

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRing
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_a4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIdempotentLiftTiltStatement
import Definitions.hex_9c.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnity
import Theorems.hex_00.hex_0c.Thm_GlobalTheory_CompanionTheory_ValIntClosed_exists_eq_of_isIntegral
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootsLC
namespace GlobalTheory.CompanionTheory.RootsLC
theorem _root_.solution {S : Type} [CommRing S] (ϖ : S) (h0 : ϖ ∈ nonZeroDivisors S) (hV : R.Val ϖ)
    (n : ℕ) (t : S) (ht : t * t = ϖ ^ n * t) : ∃ y, ϖ ^ n * y = t ∧ y * y = y := by
  let L := Localization.Away ϖ
  let v : L := IsLocalization.Away.invSelf ϖ
  have hv : algebraMap S L ϖ * v = 1 := IsLocalization.Away.mul_invSelf ϖ
  have hvn : algebraMap S L ϖ ^ n * v ^ n = 1 := by rw [← mul_pow, hv, one_pow]
  have hinj : Function.Injective (algebraMap S L) :=
    IsLocalization.injective _ (M := Submonoid.powers ϖ) (Submonoid.powers_le.2 h0)
  have htt : algebraMap S L t * algebraMap S L t = algebraMap S L ϖ ^ n * algebraMap S L t := by
    rw [← map_mul, ht, map_mul, map_pow]
  set x : L := algebraMap S L t * v ^ n with hx
  have hxx : x * x = x := by
    rw [hx]
    linear_combination v ^ n * v ^ n * htt + algebraMap S L t * v ^ n * hvn
  have hint : IsIntegral S x := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub (Polynomial.degree_X_le.trans_lt (by norm_num))
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      linear_combination hxx
  obtain ⟨y, hy⟩ := GlobalTheory.CompanionTheory.ValIntClosed.exists_eq_of_isIntegral ϖ h0 hV x hint
  refine ⟨y, hinj ?_, hinj ?_⟩
  · rw [map_mul, map_pow, hy, hx]
    linear_combination algebraMap S L t * hvn
  · rw [map_mul, hy, hxx]
end GlobalTheory.CompanionTheory.RootsLC
