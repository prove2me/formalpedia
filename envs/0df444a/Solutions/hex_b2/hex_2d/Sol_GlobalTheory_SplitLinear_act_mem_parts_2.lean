-- Prove2me | solution 2 for GlobalTheory.SplitLinear.act_mem_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:21:29.581872+00:00
-- url     : https://prove2.me/submissions/24c21e51-20b6-446b-81a4-199d6ecb8673

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_fb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmEqSumLattice
import Theorems.hex_49.hex_a4.Thm_GlobalTheory_SplitLinear_mem_iff_parts
import Theorems.hex_a5.hex_20.Thm_GlobalTheory_SplitLinear_off_half
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_ee.hex_2b.Thm_GlobalTheory_SplitHecke_isHalf_actO
import Theorems.hex_2c.hex_cc.Thm_GlobalTheory_SplitScalar_off_smul_actO
import Theorems.hex_f2.hex_df.Thm_GlobalTheory_ThetaMove_isHalf_of_act
import Theorems.hex_6c.hex_45.Thm_GlobalTheory_WeilVacMove_isHalf_actO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke GlobalTheory.ThetaMove MeasureTheory
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.SplitLinear
theorem _root_.solution {Λ : AddSubgroup (WO S T)} {a e : AE D} (hc : a * cA D a = 0) (hae : a * e = e)
    (h1 : ∀ u ∈ Λ, e • u ∈ Λ) {g : GA D S} {h : GA D T} (hg : SuppAt e S g) (hh : SuppAt e T h) (t : WO S T) :
    (actO S T g h t ∈ Λ ∧ IsHalf a (actO S T g h t)) ↔
      (IsHalf a t ∧ (1 - e) • t ∈ Λ) ∧ actO S T g h (e • t) ∈ Λ := by
  have k2 : e • actO S T g h t = actO S T g h (e • t) := by
    unfold actO
    rw [Matrix.mul_smul, Matrix.smul_mul]
  by_cases ht : IsHalf a t
  · rw [mem_iff_parts h1, off_half hc hae (isHalf_actO g h ht), GlobalTheory.SplitScalar.off_smul_actO hg hh,
      ← off_half hc hae ht, k2]
    exact ⟨fun h => ⟨⟨ht, h.1.1⟩, h.1.2⟩, fun h' => ⟨⟨h'.1.2, h'.2⟩, isHalf_actO g h ht⟩⟩
  · exact iff_of_false (fun hh => ht (isHalf_of_act g h hh.2)) fun hh => ht hh.1.1
end GlobalTheory.SplitLinear
