-- Prove2me | solution 1 for GlobalTheory.T.exists_subgroup_symplecticAnnihilator_localField
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:37:56.488033+00:00
-- url     : https://prove2.me/submissions/7b65d4fc-470b-4312-a25f-9a764e3bf5a3

import Mathlib
import Definitions.hex_54.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupSymplecticAnnihilatorLocalField
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_71.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantHeisenbergLatticeVacuumFunction
import Definitions.hex_ca.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplittingSplitOm
import Definitions.hex_01.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupSymplecticAnnihilatorLocalFieldStatement
import Theorems.hex_f5.hex_77.Thm_GlobalTheory_HeisLatVac_lc_exists_open_ker
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ alpha beta Num skewGram blk conjU)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.SympDualNbhd
attribute [local instance] _root_.Formalism.BasicNotions.Host.cmStar _root_.GlobalTheory.LocalData.complRel
  _root_.GlobalTheory.LocalData.isLocalField _root_.GlobalTheory.FunObj.borelKw
  _root_.GlobalTheory.FunObj.borelSpaceKw
theorem _root_.GlobalTheory.SympDualNbhd.exists_dual_nbhd : ∀ {F : Type} [Field F] [NumberField F]
    (v : _root_.GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) (ψ : AddChar (_root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) ℂ),
    Continuous ψ → ψ ≠ 1 → ∀ {κ : Type} [Fintype κ]
    (N : Set ((κ → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) × (κ → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v))), N ∈ nhds 0 →
    ∃ Y : AddSubgroup ((κ → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) × (κ → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v)),
      (∀ w' : (κ → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) × (κ → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v),
        (∀ w ∈ Y, ψ (w'.1 ⬝ᵥ w.2 - w.1 ⬝ᵥ w'.2) = 1) → w' ∈ N) ∧
      ∃ N' ∈ nhds (0 : (κ → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) × (κ → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v)),
        ∀ w' ∈ N', ∀ w ∈ Y, ψ (w'.1 ⬝ᵥ w.2 - w.1 ⬝ᵥ w'.2) = 1 := by
  intro F _ _ v ψ hψ hne κ _ N hN
  obtain ⟨t₀, ht₀⟩ : ∃ t, ψ t ≠ 1 := by
    by_contra h
    push_neg at h
    exact hne (AddChar.ext _ _ fun t => by rw [h t, AddChar.one_apply])
  obtain ⟨U₀, hU₀⟩ := _root_.GlobalTheory.HeisLatVac.lc_exists_open_ker ψ hψ
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp U₀.isOpen 0 (zero_mem U₀)
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.mp hN
  set R : ℝ := ‖t₀‖ / ε + 1 with hR
  have hRpos : 0 < R := by positivity
  have hRt : ∀ a : _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v, ε ≤ ‖a‖ → ‖t₀‖ / ‖a‖ ≤ R := fun a ha =>
    (div_le_div_of_nonneg_left (norm_nonneg _) hε ha).trans (by linarith)
  let Y : AddSubgroup ((κ → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v) × (κ → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v)) :=
    { carrier := {w | ∀ i, ‖w.1 i‖ ≤ R ∧ ‖w.2 i‖ ≤ R}
      add_mem' := fun {a b} ha hb i =>
        ⟨(IsUltrametricDist.norm_add_le_max (a.1 i) (b.1 i)).trans (max_le (ha i).1 (hb i).1),
          (IsUltrametricDist.norm_add_le_max (a.2 i) (b.2 i)).trans (max_le (ha i).2 (hb i).2)⟩
      zero_mem' := fun i => by simp [hRpos.le]
      neg_mem' := fun {a} ha i => by simpa using ha i }
  have hmemY : ∀ w, w ∈ Y ↔ ∀ i, ‖w.1 i‖ ≤ R ∧ ‖w.2 i‖ ≤ R := fun w => Iff.rfl
  have hsingle : ∀ (i : κ) (y : _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v), ‖y‖ ≤ R → ∀ j, ‖(Pi.single i y : κ → _) j‖ ≤ R := by
    intro i y hy j
    by_cases hj : j = i
    · subst hj; simpa using hy
    · simp [Pi.single_apply, hj, hRpos.le]
  refine ⟨Y, ?_, Metric.ball 0 (δ / R), Metric.ball_mem_nhds _ (div_pos hδ hRpos), ?_⟩
  · intro w' hw'
    have h1 : ∀ i, ‖w'.1 i‖ < ε := by
      intro i
      by_contra h
      push_neg at h
      have h0 : w'.1 i ≠ 0 := norm_pos_iff.mp (hε.trans_le h)
      have hy : ((0 : κ → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v), (Pi.single i (t₀ / w'.1 i) : κ → _)) ∈ Y := by
        rw [hmemY]
        intro j
        refine ⟨by simp [hRpos.le], hsingle i _ ?_ j⟩
        rw [norm_div]
        exact hRt _ h
      have := hw' _ hy
      rw [dotProduct_single, zero_dotProduct, sub_zero, mul_div_cancel₀ _ h0] at this
      exact ht₀ this
    have h2 : ∀ i, ‖w'.2 i‖ < ε := by
      intro i
      by_contra h
      push_neg at h
      have h0 : w'.2 i ≠ 0 := norm_pos_iff.mp (hε.trans_le h)
      have hy : ((Pi.single i (-t₀ / w'.2 i) : κ → _), (0 : κ → _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v)) ∈ Y := by
        rw [hmemY]
        intro j
        refine ⟨hsingle i _ ?_ j, by simp [hRpos.le]⟩
        rw [norm_div, norm_neg]
        exact hRt _ h
      have := hw' _ hy
      rw [single_dotProduct, dotProduct_zero, zero_sub, div_mul_cancel₀ _ h0, neg_neg] at this
      exact ht₀ this
    apply hεN
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨(pi_norm_lt_iff hε).mpr h1, (pi_norm_lt_iff hε).mpr h2⟩
  · intro w' hw' w hw
    rw [mem_ball_zero_iff] at hw'
    rw [hmemY] at hw
    apply hU₀
    have hsmall : ∀ a b : _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v, ‖a‖ < δ / R → ‖b‖ ≤ R → a * b ∈ U₀ := by
      intro a b ha hb
      apply hδU
      rw [mem_ball_zero_iff, norm_mul]
      calc ‖a‖ * ‖b‖ ≤ ‖a‖ * R := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ < δ / R * R := mul_lt_mul_of_pos_right ha hRpos
        _ = δ := div_mul_cancel₀ _ hRpos.ne'
    have c1 : ∀ i, ‖w'.1 i‖ < δ / R := fun i =>
      ((norm_le_pi_norm w'.1 i).trans (norm_fst_le w')).trans_lt hw'
    have c2 : ∀ i, ‖w'.2 i‖ < δ / R := fun i =>
      ((norm_le_pi_norm w'.2 i).trans (norm_snd_le w')).trans_lt hw'
    show ∑ i, w'.1 i * w.2 i - ∑ i, w.1 i * w'.2 i ∈ U₀
    refine sub_mem (sum_mem fun i _ => hsmall _ _ (c1 i) (hw i).2)
      (sum_mem fun i _ => ?_)
    rw [mul_comm]
    exact hsmall _ _ (c2 i) (hw i).1
end GlobalTheory.SympDualNbhd
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ alpha beta Num skewGram blk conjU)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped GlobalTheory.VacAny
set_option maxHeartbeats 1000000
theorem solution : ∀ {F : Type} [Field F] [NumberField F] (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) (ψ : AddChar (Fv F v) ℂ),
    Continuous ψ → ψ ≠ 1 → ∀ {κ : Type} [Fintype κ] (N : Set ((κ → Fv F v) × (κ → Fv F v))), N ∈ nhds 0 →
    ∃ Y : AddSubgroup ((κ → Fv F v) × (κ → Fv F v)),
      (∀ w' : (κ → Fv F v) × (κ → Fv F v), (∀ w ∈ Y, ψ (w'.1 ⬝ᵥ w.2 - w.1 ⬝ᵥ w'.2) = 1) → w' ∈ N) ∧
      ∃ N' ∈ nhds (0 : (κ → Fv F v) × (κ → Fv F v)), ∀ w' ∈ N', ∀ w ∈ Y, ψ (w'.1 ⬝ᵥ w.2 - w.1 ⬝ᵥ w'.2) = 1 := by
  first | exact @GlobalTheory.SympDualNbhd.exists_dual_nbhd | exact GlobalTheory.SympDualNbhd.exists_dual_nbhd | (intros; apply GlobalTheory.SympDualNbhd.exists_dual_nbhd <;> assumption)
