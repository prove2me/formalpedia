-- Prove2me | solution 1 for WlocSk.HM.haar_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:35:07.158134+00:00
-- url     : https://prove2.me/submissions/ddf789ab-cdaf-40cf-b16c-096cf0506582

import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Theorems.hex_07.hex_91.Thm_WlocSk_HM_val_memb
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution (U : Set (Mx k r)) (h : ClSub U) (μ : Measure (Mt k r)) (hμ : IsHaarOn U μ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ μ = c • hmeas U h := by
  obtain ⟨hσ, h0, hconc, hinv⟩ := hμ
  have hE := val_memb U h
  set ψ := (Grp.vt : Grp U h → Mt k r) with hψdef
  set ν := μ.comap ψ with hνdef
  have hmapν : ν.map ψ = μ := by
    rw [hνdef, hE.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    refine measure_mono_null ?_ hconc
    intro x hx
    by_contra hc
    apply hx
    refine ⟨Grp.mk (h := h) (Matrix.of x) ?_, rfl⟩
    by_contra h'
    exact hc h'
  have hσν : SigmaFinite ν := SigmaFinite.of_map ν hE.measurable.aemeasurable (by rw [hmapν]; exact hσ)
  have hinj : ∀ a b : Measure (Grp U h), a.map ψ = b.map ψ → a = b := by
    intro a b hab
    rw [← hE.comap_map a, ← hE.comap_map b, hab]
  have hleft : ν.IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    apply hinj
    have hcomp : ψ ∘ (fun x : Grp U h => g * x) = lmulM (k := k) (r := r) g.val ∘ ψ := by
      funext x
      rfl
    have hmul : Measurable (fun x : Grp U h => g * x) := measurable_const_mul g
    have hlm : Measurable (lmulM (k := k) (r := r) g.val) := by
      have : Continuous (lmulM (k := k) (r := r) g.val) := by
        unfold lmulM
        exact Continuous.matrix_mul continuous_const continuous_id
      exact this.measurable
    rw [Measure.map_map hE.measurable hmul, hcomp, ← Measure.map_map hlm hE.measurable, hmapν]
    exact hinv _ g.mem
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : Grp U h)
  have hK0 : (Measure.haar : Measure (Grp U h)) K ≠ 0 :=
    (Measure.measure_pos_of_mem_nhds _ hKn).ne'
  have hKt : (Measure.haar : Measure (Grp U h)) K ≠ ∞ := hK.measure_lt_top.ne
  have heq := measure_eq_div_smul ν (Measure.haar : Measure (Grp U h)) hK0 hKt
  set c := ν K / (Measure.haar : Measure (Grp U h)) K with hc
  have hcne0 : c ≠ 0 := by
    intro hc0
    apply h0
    rw [← hmapν, heq, hc0, zero_smul, Measure.map_zero]
  have hcnetop : c ≠ ∞ := by
    intro htop
    have hnull : ∀ i, (Measure.haar : Measure (Grp U h)) (spanningSets ν i) = 0 := by
      intro i
      have hlt := measure_spanningSets_lt_top ν i
      have hS : ν (spanningSets ν i) = (c • (Measure.haar : Measure (Grp U h))) (spanningSets ν i) :=
        congrArg (fun m : Measure (Grp U h) => m (spanningSets ν i)) heq
      rw [hS, Measure.smul_apply, smul_eq_mul, htop] at hlt
      by_contra hne
      rw [ENNReal.top_mul hne] at hlt
      exact lt_irrefl _ hlt
    have : (Measure.haar : Measure (Grp U h)) Set.univ = 0 := by
      rw [← iUnion_spanningSets ν]
      exact measure_iUnion_null hnull
    exact (NeZero.ne (Measure.haar : Measure (Grp U h))) (Measure.measure_univ_eq_zero.mp this)
  refine ⟨c, hcne0, hcnetop, ?_⟩
  rw [← hmapν, heq, Measure.map_smul]
  rfl
end WlocSk.HM
