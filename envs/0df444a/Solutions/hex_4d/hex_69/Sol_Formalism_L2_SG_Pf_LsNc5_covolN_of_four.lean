-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LsNc5.covolN_of_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:10:28.870567+00:00
-- url     : https://prove2.me/submissions/94a6bcbf-1fb4-4c09-ad80-49a104bb48fa

import Mathlib
import Definitions.hex_0d.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolNOfSteps
import Definitions.hex_fa.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
import Theorems.hex_1a.hex_16.Thm_Formalism_L2_SG_Pf_LsNc5_coordMeas_of
import Theorems.hex_52.hex_0a.Thm_Formalism_L2_SG_Pf_LsNc5_coordHaar_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped ENNReal
open Matrix
noncomputable section
namespace Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
private lemma measure_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α] (μ : Measure α) {N : Set α}
    (hN : μ Nᶜ = 0) (P : Set α) : μ (P ∩ N) = μ P := by
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  calc μ P ≤ μ ((P ∩ N) ∪ Nᶜ) := by
        refine measure_mono fun s hs => ?_
        by_cases h : s ∈ N
        · exact Or.inl ⟨hs, h⟩
        · exact Or.inr h
    _ ≤ μ (P ∩ N) + μ Nᶜ := measure_union_le _ _
    _ = μ (P ∩ N) := by rw [hN, add_zero]
end Formalism.L2.SG.Pf.LsNc5
end
end

set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped ENNReal
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.LsNc5
theorem _root_.solution (hInj : KapInj) (hU : HaarUnique) (hL : LebHaar) (hC : CoordCovol) : CovolN := by
  intro D X u μ FdN hμ hF
  obtain ⟨hkm, -, hinj⟩ := coordMeas_of hInj D X u
  have hH := coordHaar_of hU hL D X u μ hμ
  obtain ⟨hAm, hAv⟩ := hC D X u FdN hF
  have hpre : kap X u ⁻¹' (kap X u '' (FdN ∩ X.NinfU u)) ∩ X.NinfU u = FdN ∩ X.NinfU u := by
    ext s
    constructor
    · rintro ⟨⟨t, ht, hts⟩, hs⟩
      rw [← hinj ht.2 hs hts]
      exact ht
    · intro hs
      exact Set.mem_inter (Set.mem_image_of_mem _ hs) hs.2
  have h2 := measure_inter_eq_of_compl_null μ hμ.2.2.1 (kap X u ⁻¹' (kap X u '' (FdN ∩ X.NinfU u)))
  rw [hpre] at h2
  have h3 : μ.map (kap X u) (kap X u '' (FdN ∩ X.NinfU u)) = μ (FdN ∩ X.NinfU u) := by
    rw [Measure.map_apply hkm hAm]
    exact h2.symm
  rw [hH, Measure.smul_apply, hAv, smul_eq_mul] at h3
  rw [← measure_inter_eq_of_compl_null μ hμ.2.2.1 FdN, ← h3]
  exact mul_comm _ _
end Formalism.L2.SG.Pf.LsNc5
