-- Prove2me | solution 1 for WlocSk.HM.nUnimod_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:32:05.108149+00:00
-- url     : https://prove2.me/submissions/073521eb-972f-4e62-b4fc-378747e95a8c

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_9b.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ProductDecompositionHolds
import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Definitions.hex_46.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalUnimodularConjInvariant
import Theorems.hex_19.hex_36.Thm_WlocSk_HM_haar_right
import Theorems.hex_82.hex_b9.Thm_WlocSk_HM_conjW_cont
import Theorems.hex_f5.hex_83.Thm_WlocSk_HM_haar_conj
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
import Theorems.hex_a3.hex_1b.Thm_WlocSk_HM_haarNm_eq
import Theorems.hex_0d.hex_79.Thm_WlocSk_HM_n_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Filter
open scoped ENNReal NNReal Pointwise
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution (hB : NWtUpper) (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μN : Measure (Mt k r))
    (hz : inWb k r z) (hT : 0 < Tz k r z) (hN : IsHaarOn (Nset k r) μN)
    (_hNc : ∀ K : Set (Mt k r), IsCompact K → μN K < ⊤) (h : Mx k r) (hh : h ∈ UWset k r z)
    (m₀ : Mx k r) (hm₀ : m₀ ∈ Nset k r) :
    μN.map (fun x : Mt k r => fun i j => (h⁻¹ * Matrix.of x * h * m₀) i j) = μN := by
  obtain ⟨c, -, -, hμ⟩ := n_unique μN hN
  have hΦ : Measurable (fun x : Mt k r => fun i j => (h⁻¹ * Matrix.of x * h * m₀) i j) := by
    have : Continuous (fun x : Mt k r => fun i j => (h⁻¹ * Matrix.of x * h * m₀) i j) := by
      show Continuous fun x : Mt k r => (h⁻¹ * Matrix.of x * h * m₀ : Mx k r)
      exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_mul continuous_const
    exact this.measurable
  have he := conjW_cont z hz hT h hh
  have hcomp : (fun x : Mt k r => fun i j => (h⁻¹ * Matrix.of x * h * m₀) i j) ∘ Grp.vt =
      Grp.vt ∘ (fun g : GN k r => conjW z hz hT h hh g * Grp.mk m₀ hm₀) := by
    funext g
    rfl
  have hψ : Measurable (fun g : GN k r => conjW z hz hT h hh g * Grp.mk m₀ hm₀) :=
    he.measurable.mul_const _
  have hsplit : (fun g : GN k r => conjW z hz hT h hh g * Grp.mk m₀ hm₀) =
      (· * Grp.mk m₀ hm₀) ∘ conjW z hz hT h hh := rfl
  rw [hμ, haarNm_eq, Measure.map_smul, Measure.map_map hΦ Grp.embt.continuous.measurable, hcomp,
    ← Measure.map_map Grp.embt.continuous.measurable hψ, hsplit,
    ← Measure.map_map (measurable_mul_const _) he.measurable, haar_conj z hz hT h hh, haar_right hB]
end WlocSk.HM
