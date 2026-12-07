-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.primeSetTwoBounds.colT_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:51.132878+00:00
-- url     : https://prove2.me/submissions/e6d37913-ac2c-4901-8143-1a02ac1eb9bd

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_14.hex_a7.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_PrimePairSetSecond
import Theorems.hex_14.hex_84.Thm_PositivityTheory_AdelicQuotientData_primeSetTwoBounds_blkU_unipotent_zero
import Theorems.hex_a6.hex_05.Thm_PositivityTheory_AdelicQuotientData_primeSetTwoBounds_lastRow_unipotent_mul
import Theorems.hex_28.hex_be.Thm_GlobalTheory_CuspGeneric_avg_const_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.primeSetTwoBounds
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
variable {ψ : AddChar (Ad E) ℂ}
namespace PositivityTheory.AdelicQuotientData.primeSetTwoBounds
theorem _root_.solution {C : Set (Fin k → Ad E)} {f : GA E k → ℂ} (hZ : ∀ g, lastRow g ∉ C → f g = 0) (j : ℕ) :
    ∀ g, lastRow g ∉ C → colT ψ j f g = 0 := by
  intro g hg
  unfold colT coefF
  have e : (fun x : UnipotentBlockColumnIndex k j j → Ad E => ψ (-dot (eLast k j) x) * f (blkU x * g)) =
      fun x => (0 : ℂ) * ψ (-dot (eLast k j) x) := by
    funext x
    rw [hZ _ (by rwa [lastRow_unipotent_mul _ _ (blkU_unipotent_zero x)]), mul_zero, zero_mul]
  rw [e, avg_const_mul, zero_mul]
end PositivityTheory.AdelicQuotientData.primeSetTwoBounds
