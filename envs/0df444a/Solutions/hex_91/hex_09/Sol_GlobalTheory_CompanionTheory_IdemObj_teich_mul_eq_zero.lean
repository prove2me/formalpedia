-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IdemObj.teich_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:18:58.328339+00:00
-- url     : https://prove2.me/submissions/2f5a236b-b617-4cd7-8752-f23e16a049a0

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_10.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentLocalizationUniversal
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller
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
variable {R : Type} [CommRing R] {e : R}
namespace GlobalTheory.CompanionTheory.IdemObj
theorem _root_.solution {l : ℕ} [Fact l.Prime] (he : IsIdempotentElem e) (x : WittVector l R)
    (hx : WittVector.map (Ideal.Quotient.mk (Ideal.span {1 - e})) x = 0) :
    WittVector.teichmuller l e * x = 0 := by
  have h1 : WittVector.map (Ideal.Quotient.mk (Ideal.span {1 - e})) (WittVector.teichmuller l e * x) = 0 := by
    rw [map_mul, hx, mul_zero]
  have h2 : WittVector.map (Ideal.Quotient.mk (Ideal.span {e})) (WittVector.teichmuller l e * x) = 0 := by
    have : Ideal.Quotient.mk (Ideal.span {e}) e = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [map_mul, WittVector.map_teichmuller, this, WittVector.teichmuller_zero, zero_mul]
  ext i
  have c1 := congrArg (fun w => WittVector.coeff w i) h1
  have c2 := congrArg (fun w => WittVector.coeff w i) h2
  simp only [WittVector.map_coeff, WittVector.zero_coeff] at c1 c2
  rw [WittVector.zero_coeff]
  have a1 := (mk_eq_zero_iff he _).1 c1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 c2)
  rw [← hc, mul_left_comm, he.eq, mul_comm] at a1
  rw [← hc, mul_comm c e, a1]
end GlobalTheory.CompanionTheory.IdemObj
