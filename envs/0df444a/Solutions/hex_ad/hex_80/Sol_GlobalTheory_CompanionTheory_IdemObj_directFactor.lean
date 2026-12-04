-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IdemObj.directFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T03:09:02.892721+00:00
-- url     : https://prove2.me/submissions/236646aa-b21d-46c9-bafd-abd9798ea399

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_10.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversal
import Theorems.hex_fa.hex_5a.Thm_GlobalTheory_CompanionTheory_IdemObj_aic_quot
import Theorems.hex_91.hex_09.Thm_GlobalTheory_CompanionTheory_IdemObj_teich_mul_eq_zero
import Theorems.hex_a5.hex_9e.Thm_GlobalTheory_CompanionTheory_IdemObj_val_quot
import Theorems.hex_35.hex_ba.Thm_GlobalTheory_CompanionTheory_IdemObj_mapAcr_surjective
import Theorems.hex_4f.hex_77.Thm_GlobalTheory_CompanionTheory_IdemObj_mul_mapAcr_eq_zero
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
namespace GlobalTheory.CompanionTheory.IdemObj
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (e : A.A), IsIdempotentElem e → ∃ (A' : PAlg l) (lam : A ⟶ A'), (A.IsTest → A'.IsTest) ∧ PAlg.Hom.f lam e = 1 ∧ (∀ (B : PAlg l) (ψ : A ⟶ B), PAlg.Hom.f ψ e = 1 → ∃! χ : A' ⟶ B, lam ≫ χ = ψ) ∧ ∀ n, Function.Surjective (mapAcr lam n) ∧ ∀ x, mapAcr lam n x = 0 → A.toAcr n (WittVector.teichmuller l e) * x = 0 := by
  intro l _ A e he
  have hs : Function.Surjective (Hom.f (proj A he)) := Ideal.Quotient.mk_surjective
  refine ⟨obj A he, proj A he, fun h => ⟨aic_quot h.1, val_quot A he h.2⟩, mk_e, ?_, fun n =>
    ⟨mapAcr_surjective _ hs n, mul_mapAcr_eq_zero _ hs _ (fun w hw => teich_mul_eq_zero he w hw) n⟩⟩
  intro B ψ hψ
  have hk : ∀ a ∈ Ideal.span {1 - e}, Hom.f ψ a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_sub, map_one, hψ, sub_self, mul_zero]
  have hcomm : (Ideal.Quotient.lift _ (Hom.f ψ) hk).comp (obj A he).s = B.s := by
    have := Hom.comm ψ
    exact this
  refine ⟨⟨Ideal.Quotient.lift _ (Hom.f ψ) hk, hcomm⟩, Hom.ext (RingHom.ext fun x => rfl), fun χ hχ => Hom.ext ?_⟩
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x => ?_)
  exact RingHom.congr_fun (congrArg Hom.f hχ) x
end GlobalTheory.CompanionTheory.IdemObj
