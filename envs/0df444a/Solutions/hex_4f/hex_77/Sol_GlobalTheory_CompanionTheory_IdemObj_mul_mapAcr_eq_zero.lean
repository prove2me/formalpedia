-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IdemObj.mul_mapAcr_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:18:56.249683+00:00
-- url     : https://prove2.me/submissions/9a9b2490-bfab-4808-8bb0-50ca518b62c4

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_10.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversal
import Theorems.hex_16.hex_44.Thm_GlobalTheory_CompanionTheory_IdemObj_acrisZero_surjective_of_surjective
import Theorems.hex_2e.hex_2a.Thm_CrystallineSemistableComparison_PAlg_algebraMap_WL_injective
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IdemObj
variable {l : ℕ} [Fact l.Prime]
variable {A B : PAlg l}
namespace GlobalTheory.CompanionTheory.IdemObj
theorem _root_.solution (f : A ⟶ B) (hs : Function.Surjective (Hom.f f)) (E : A.W)
    (hE : ∀ w : A.W, WittVector.map (Hom.f f) w = 0 → E * w = 0) (n : ℕ) (x : A.Acr n)
    (hx : mapAcr f n x = 0) : A.toAcr n E * x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h0 : B.mkAcr n ((pdOk_hom f).acr0 y) = 0 := hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨y₁, rfl⟩ := acrisZero_surjective_of_surjective f hs c
  have hz : (pdOk_hom f).acr0 (y - y₁ * (l : A.Acr0) ^ n) = 0 := by
    rw [map_sub, map_mul, map_pow, map_natCast, hc, sub_self]
  have hz' : awayW (Hom.f f) (y - y₁ * (l : A.Acr0) ^ n).1 = 0 := congrArg Subtype.val hz
  obtain ⟨⟨w, s⟩, hw⟩ := IsLocalization.surj (Submonoid.powers (l : A.W)) (y - y₁ * (l : A.Acr0) ^ n).1
  have hw0 : WittVector.map (Hom.f f) w = 0 := by
    apply B.algebraMap_WL_injective
    have hw' : (y - y₁ * (l : A.Acr0) ^ n).1 * algebraMap A.W (WL l A.A) s = algebraMap A.W (WL l A.A) w := hw
    rw [map_zero, ← awayW_algebraMap, ← hw', map_mul, hz', zero_mul]
  have hEz : algebraMap A.W (WL l A.A) E * (y - y₁ * (l : A.Acr0) ^ n).1 = 0 := by
    have hu : IsUnit (algebraMap A.W (WL l A.A) s) := IsLocalization.map_units _ s
    apply hu.mul_right_cancel
    have hw' : (y - y₁ * (l : A.Acr0) ^ n).1 * algebraMap A.W (WL l A.A) s = algebraMap A.W (WL l A.A) w := hw
    rw [zero_mul, mul_assoc, hw', ← map_mul, hE w hw0, map_zero]
  have hEz' : algebraMap A.W A.Acr0 E * (y - y₁ * (l : A.Acr0) ^ n) = 0 := Subtype.ext hEz
  have hfin : algebraMap A.W A.Acr0 E * y = (algebraMap A.W A.Acr0 E * y₁) * (l : A.Acr0) ^ n := by
    rw [mul_sub, sub_eq_zero] at hEz'
    rw [hEz', mul_assoc]
  change A.mkAcr n (algebraMap A.W A.Acr0 E) * A.mkAcr n y = 0
  rw [← map_mul, hfin]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
end GlobalTheory.CompanionTheory.IdemObj
