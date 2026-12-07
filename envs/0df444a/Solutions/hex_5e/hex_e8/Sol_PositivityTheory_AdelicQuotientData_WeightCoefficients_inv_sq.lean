-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.WeightCoefficients.inv_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:11:39.816481+00:00
-- url     : https://prove2.me/submissions/3ef2d683-9da5-49ec-9b60-ce26ed692949

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0d.hex_bf.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightCoefficients
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open PositivityTheory.AdelicQuotientData.WeightCoefficients
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
variable {ψ : AddChar (Ad E) ℂ}
namespace PositivityTheory.AdelicQuotientData.WeightCoefficients
theorem _root_.solution (hP2 : P2) (hψ : StdPsi ψ) {n : ℕ} {f : GA E k → ℂ} (hf : Pre ψ n f) :
    ∀ h ∈ HS (k := k) n, ∀ g, ‖f (h * g)‖ₑ ^ 2 = ‖f g‖ₑ ^ 2 := by
  rintro h ⟨γ, u, hγ, hu, rfl⟩ g
  have hn : ‖psN ψ u‖ₑ = 1 := by rw [← ofReal_norm_eq_enorm, (hP2 E k ψ hψ).2.1 u, ENNReal.ofReal_one]
  rw [mul_assoc, hf.left γ hγ, (hP2 E k ψ hψ).1 n f hf u hu g, enorm_mul, hn, one_mul]
end PositivityTheory.AdelicQuotientData.WeightCoefficients
