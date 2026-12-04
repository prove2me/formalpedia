-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IdemObj.val_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:19:00.215556+00:00
-- url     : https://prove2.me/submissions/04852252-83be-4667-8979-d5965d0dce10

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_10.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversal
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IdemObj
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.IdemObj
theorem _root_.solution (A : PAlg l) {e : A.A} (he : IsIdempotentElem e) (h : A.VAL) : (obj A he).VAL := by
  intro f g ⟨N, hN⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hN
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hpi : (obj A he).pi = Ideal.Quotient.mk (Ideal.span {1 - e}) A.pi := rfl
  rw [hpi] at hab
  have hab' : Ideal.Quotient.mk (Ideal.span {1 - e}) (a * f + b * g) = Ideal.Quotient.mk (Ideal.span {1 - e}) (A.pi ^ N) := by
    rw [map_add, map_mul, map_mul, map_pow]; exact hab
  rw [mk_eq_iff he] at hab'
  have hmem : A.pi ^ N ∈ Ideal.span {e * f + (1 - e), e * g} := by
    refine Ideal.mem_span_pair.2 ⟨e * a + (1 - e) * A.pi ^ N, b, ?_⟩
    have e2 : e * e = e := he.eq
    have : (e * a + (1 - e) * A.pi ^ N) * (e * f + (1 - e)) + b * (e * g)
        = e * (a * f + b * g) + (e * e - e) * (a * f) + (e - e * e) * (a + A.pi ^ N * f) + (1 - 2 * e + e * e) * A.pi ^ N := by ring
    rw [this, hab', e2]; ring
  obtain ⟨u, hu, h1, h2⟩ := h _ _ ⟨N, hmem⟩
  refine ⟨Ideal.Quotient.mk _ u, hu.map (Ideal.Quotient.mk _), ?_, ?_⟩
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h1
    refine Ideal.mem_span_singleton.2 ⟨Ideal.Quotient.mk _ c, ?_⟩
    have := congrArg (Ideal.Quotient.mk (Ideal.span {1 - e})) hc
    simpa only [map_mul, map_add, map_sub, map_one, mk_e, sub_self, add_zero, one_mul] using this
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h2
    refine Ideal.mem_span_singleton.2 ⟨Ideal.Quotient.mk _ c, ?_⟩
    have := congrArg (Ideal.Quotient.mk (Ideal.span {1 - e})) hc
    simpa only [map_mul, map_add, map_sub, map_one, mk_e, sub_self, add_zero, one_mul] using this
end GlobalTheory.CompanionTheory.IdemObj
