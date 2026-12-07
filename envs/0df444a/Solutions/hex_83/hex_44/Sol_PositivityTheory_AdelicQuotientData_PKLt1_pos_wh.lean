-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.PKLt1.pos_wh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:07:03.040045+00:00
-- url     : https://prove2.me/submissions/307f2b4a-d385-4f28-8725-9bc3f7d30519

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_a9.hex_5e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentZeroOfLevel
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
open PositivityTheory.AdelicQuotientData.PKLt1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m k : ℕ}
namespace PositivityTheory.AdelicQuotientData.PKLt1
theorem _root_.solution (hP2 : P2) {a : ℕ} (ha : 1 ≤ a) {ψ : AddChar (Ad E) ℂ} (hψ : StdPsi ψ) {φ : XB E a}
    (hφ : Good ψ (a - 1) (φ : GA E a → ℂ)) {n : GA E a} (hn : UU 0 n) (h : GA E a) :
    Wh ψ φ (n * h) = psN ψ n * Wh ψ φ h := by
  obtain ⟨h1, -, h3, h4, -, h6, -⟩ := hP2 E a ψ hψ
  have hpre : Pre ψ 0 (whit ψ (a - 1) (φ : GA E a → ℂ)) := h4 (a - 1) (by omega) _ (h6 _ _ hφ)
  exact h1 0 _ hpre n (h3 n hn) h
end PositivityTheory.AdelicQuotientData.PKLt1
