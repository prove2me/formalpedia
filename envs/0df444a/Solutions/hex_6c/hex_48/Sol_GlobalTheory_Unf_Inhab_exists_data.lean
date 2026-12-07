-- Prove2me | solution 1 for GlobalTheory.Unf.Inhab.exists_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:56:13.543481+00:00
-- url     : https://prove2.me/submissions/bd7f878c-065b-49d7-8c43-9e8c9e39b0c8

import Mathlib
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DefiniteUnitaryCocompact
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_cc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumOfSplittingCharacters
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsEtaTildeUnramified
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SphericalSectionOfMemCompact
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5c.hex_31.Thm_GlobalTheory_Mem_ThetaNonzero_exists_thetaO_ne_zero
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.Inhab
variable {D : D7}
namespace GlobalTheory.Unf.Inhab
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {T : HSp D} {ρ : ℕ} {B : BesLev D ρ}
    (c : Chain ψ T ρ B) : ∃ Φ : c.Data, c.IsTheta Φ ∧ AllNonzero c Φ := by
  induction c with
  | @last B t =>
    obtain ⟨f, hf, f0⟩ := GlobalTheory.Mem.ThetaNonzero.exists_thetaO_ne_zero hψ B.V t.J.W
    obtain ⟨g, hg, g0⟩ := GlobalTheory.Mem.ThetaNonzero.exists_thetaO_ne_zero hψ t.J.W T
    exact ⟨(f, g), ⟨hf, hg⟩, f0, g0⟩
  | @step σ B J B' s₁ s₂ l vL c ih =>
    obtain ⟨f, hf, f0⟩ := GlobalTheory.Mem.ThetaNonzero.exists_thetaO_ne_zero hψ B.V J.W
    obtain ⟨g, hg, g0⟩ := GlobalTheory.Mem.ThetaNonzero.exists_thetaO_ne_zero hψ J.W B'.V
    obtain ⟨Φ, h, h0⟩ := ih
    exact ⟨(f, g, Φ), ⟨hf, hg, h⟩, f0, g0, h0⟩
end GlobalTheory.Unf.Inhab
