-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_exists_sections_of_generatedV_6179070d0579
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:23:03.004625+00:00
-- url     : https://prove2.me/submissions/3fa91517-4c95-4e25-9e0b-5fecc892085b

import Mathlib
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_7b.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftSpreadRead
import Theorems.hex_81.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evL_of_not_36039a9f7a08
import Theorems.hex_98.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_evLHom_apply_e8886810369e
import Theorems.hex_3f.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_cellMon_ne_038ee14dea4e
import Theorems.hex_78.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_locPart_mem_977a12a41e2b
import Theorems.hex_08.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenRead_val_chart_eq_b3b8e34a72f6
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_46.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_prod_zpow_neg_mul_7bff5bf019f7
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenRead
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)
variable {y}
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
variable (y)
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenRead
theorem _root_.solution {n : K → ℤ} (hg : KH.GeneratedV ℚ (KH.genIdeal y) n) :
    ∃ (σ : Type) (_ : Fintype σ) (s : σ → Ω), (∀ j, s j ∈ chartLatQ y n 1) ∧
      ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → ∃ v : σ → Ω, (∀ j, v j ∈ chartRingQ y c) ∧
        ∑ j, v j * (s j * ∏ k, y ⟨k, c k⟩ ^ (-n k)) = 1 := by
  classical
  choose r z u hz hu hsum using hg
  have hcoc : ∀ I j, KH.cechD ℚ ι (MRingOver ℚ ι ⧸ KH.genIdeal y) 0 (z I j) = 0 := fun I j => by
    have h := (Submodule.mem_inf.mp (hz I j)).2
    rw [Submodule.restrictScalars_mem, LinearMap.mem_ker] at h
    exact h
  have hloc : ∀ I j (J : KH.Cell K ι 0),
      z I j J ∈ KH.locPart ι (KH.quotPart ℚ (KH.genIdeal y)) (KH.cellMon ℚ J.1) n :=
    fun I j J => (Submodule.mem_inf.mp (hz I j)).1 J (Set.mem_univ _)
  refine ⟨Σ c : (∀ k, ι k), Fin (r (chartCell c)), inferInstance,
    fun p => val y (z (chartCell p.1) p.2) (chartCell p.1), fun p => ?_, fun c hc => ?_⟩
  · obtain ⟨c', j⟩ := p
    intro c hc
    simp only [Nat.cast_one, one_mul]
    by_cases hc' : ∀ k, y ⟨k, c' k⟩ ≠ 0
    · rw [val_chart_eq (hcoc _ j) hc' hc]
      exact locPart_mem hc (hloc _ j _)
    · have hT : ¬ ∀ t ∈ KH.cellMon ℚ (chartCell c').1, aeval y t ≠ 0 := by
        push Not at hc' ⊢
        obtain ⟨k, hk⟩ := hc'
        exact ⟨X ⟨k, c' k⟩, Submonoid.subset_closure ⟨k, c' k, Finset.mem_singleton_self _, rfl⟩,
          by rw [aeval_X, hk]⟩
      rw [val, evL_of_not hT, zero_mul]
      exact zero_mem _
  · have hT : ∀ t ∈ KH.cellMon ℚ (chartCell c).1, aeval y t ≠ 0 :=
      cellMon_ne fun k i hi => by rw [Finset.mem_singleton.mp hi]; exact hc k
    refine ⟨fun p => if p.1 = c then evL y _ (u (chartCell p.1) p.2) * ∏ k, y ⟨k, c k⟩ ^ (n k) else 0,
      fun p => ?_, ?_⟩
    · obtain ⟨c', j⟩ := p
      by_cases h : c' = c
      · subst h
        simp only [if_true]
        have := locPart_mem hc (hu (chartCell c') j)
        simpa only [Pi.neg_apply, neg_neg] using this
      · simp only [h, if_false]
        exact zero_mem _
    · have e : ∀ j, (if c = c then evL y _ (u (chartCell c) j) * ∏ k, y ⟨k, c k⟩ ^ (n k) else 0) *
          (val y (z (chartCell c) j) (chartCell c) * ∏ k, y ⟨k, c k⟩ ^ (-n k)) =
          evLHom hT (u (chartCell c) j * z (chartCell c) j (chartCell c)) := by
        intro j
        rw [if_pos rfl, map_mul, evLHom_apply, evLHom_apply, val]
        have h1 := GenOnFibres.prod_zpow_neg_mul y c hc n
        linear_combination (evL y _ (u (chartCell c) j) * evL y _ (z (chartCell c) j (chartCell c))) * h1
      rw [Fintype.sum_sigma, Finset.sum_eq_single c]
      · refine (Finset.sum_congr rfl fun j _ => e j).trans ?_
        rw [← map_sum, hsum, map_one]
      · intro c' _ hc'
        simp [hc']
      · intro h
        exact absurd (Finset.mem_univ c) h
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenRead
