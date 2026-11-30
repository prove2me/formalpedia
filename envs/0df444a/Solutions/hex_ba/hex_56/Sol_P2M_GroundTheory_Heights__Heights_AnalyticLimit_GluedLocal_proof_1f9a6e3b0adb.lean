-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_GluedLocal_proof_1f9a6e3b0adb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:28.429406+00:00
-- url     : https://prove2.me/submissions/21c9b7ab-9b7b-41d5-aef1-e8b9d2245c2b

import Mathlib
import Definitions.hex_4d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_C2ConvergenceHypothesesNonempty
import Definitions.hex_13.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGluedLocal
import Theorems.hex_39.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_regMax_eq_of_agree_dominated_3fc8dba8d19c
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_85.hex_5f.Thm_ReciprocityTheory_AnForm_A_regMax_update
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Metric
open ReciprocityTheory.AnForm.A (regMax regMax_update)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts errorWithLinear)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace GluedLocal
theorem _root_.solution : GluedLocal.Statement := by
  intro X _ _ D A R ρ Cη η hη x₀
  classical
  have hV''V' : ∀ j x, x ∈ R.V'' j → x ∈ R.V' j := fun j x hx =>
    ⟨hx.1, R.closure_W''_subset j (subset_closure hx.2)⟩
  have hV'open : ∀ j, IsOpen (R.V' j) := fun j => (R.ψ j).isOpen_inter_preimage (R.isOpen_alt j)
  set c : Fin R.n := (R.cover x₀).choose with hc
  have hc0 : x₀ ∈ R.V'' c := (R.cover x₀).choose_spec
  have hK : ∀ j, ∃ K : Set (Fin D → ℂ), IsCompact K ∧ K ⊆ R.W' j ∧
      ∀ x ∈ R.V' j, R.ψ j x ∉ K → η j x = -1 := fun j => (hη j).2.2.2.1
  choose K hKc hKW hKη using hK
  have hKt : ∀ j, K j ⊆ (R.ψ j).target := fun j k hk =>
    R.W_subset j (R.closure_W'_subset j (subset_closure (hKW j hk)))
  set Z : Fin R.n → Set X := fun j => (R.ψ j).symm '' K j with hZ
  have hZclosed : ∀ j, IsClosed (Z j) := fun j =>
    ((hKc j).image_of_continuousOn ((R.ψ j).continuousOn_symm.mono (hKt j))).isClosed
  have memZ : ∀ j x, x ∈ R.V' j → R.ψ j x ∈ K j → x ∈ Z j := fun j x hx hk =>
    ⟨R.ψ j x, hk, (R.ψ j).left_inv hx.1⟩
  set J : Finset (Fin R.n) := Finset.univ.filter (fun j => x₀ ∈ R.V' j ∧ R.ψ j x₀ ∈ K j) with hJ
  have hx0Z : ∀ j ∉ J, x₀ ∉ Z j := by
    rintro j hj ⟨k, hk, hkx⟩
    apply hj
    have ht := hKt j hk
    have hs : x₀ ∈ (R.ψ j).source := by rw [← hkx]; exact (R.ψ j).map_target ht
    have he : R.ψ j x₀ = k := by rw [← hkx]; exact (R.ψ j).right_inv ht
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hs, ?_⟩, ?_⟩
    · show R.ψ j x₀ ∈ R.W' j
      rw [he]; exact hKW j hk
    · rw [he]; exact hk
  set N : Set X := R.V'' c ∩ ⋂ j, (if j ∈ J then R.V' j else (Z j)ᶜ) with hN
  have hNJ : ∀ x ∈ N, ∀ j ∈ J, x ∈ R.V' j := fun x hx j hj => by
    have := Set.mem_iInter.1 hx.2 j
    rwa [if_pos hj] at this
  have hNZ : ∀ x ∈ N, ∀ j ∉ J, x ∉ Z j := fun x hx j hj => by
    have := Set.mem_iInter.1 hx.2 j
    rwa [if_neg hj] at this
  have hNopen : IsOpen N := by
    refine ((R.ψ c).isOpen_inter_preimage (R.isOpen_alt_alt c)).inter (isOpen_iInter_of_finite fun j => ?_)
    split_ifs
    · exact hV'open j
    · exact (hZclosed j).isOpen_compl
  have hx0N : x₀ ∈ N := by
    refine ⟨hc0, Set.mem_iInter.2 fun j => ?_⟩
    split_ifs with hj
    · exact (Finset.mem_filter.1 hj).2.1
    · exact hx0Z j hj

  have inner_mem : ∀ x ∈ N, ∀ j, x ∈ R.V'' j → j ∈ J := by
    intro x hx j hxj
    by_contra hj
    have h1 : η j x = -1 :=
      hKη j x (hV''V' j x hxj) (fun hk => hNZ x hx j hj (memZ j x (hV''V' j x hxj) hk))
    have h0 : η j x = 0 := (hη j).2.2.1 x hxj
    rw [h1] at h0
    norm_num at h0
  have hcJ : c ∈ J := inner_mem x₀ hx0N c hc0
  refine ⟨N, J, c, hNopen, hx0N, hcJ, fun j hj x hx => hNJ x hx j hj, fun x hx => hx.1, ?_⟩
  intro C t he hcomp x hx
  have : Nonempty (Fin R.n) := ⟨c⟩
  have hcx : x ∈ R.V'' (R.cover x).choose := (R.cover x).choose_spec
  have hcxJ : (R.cover x).choose ∈ J := inner_mem x hx _ hcx
  rw [RegCharts.glued]
  congr 1
  refine regMax_eq_of_agree_dominated he.le J _ _ ?_ ?_ ?_
  · intro j hj
    rw [if_pos (hNJ x hx j hj), if_pos hj]
  · intro j hj
    refine ⟨(R.cover x).choose, hcxJ, ?_⟩
    rw [if_pos (hNJ x hx _ hcxJ)]
    by_cases hxj : x ∈ R.V' j
    · rw [if_pos hxj]
      have h1 : η j x = -1 := hKη j x hxj (fun hk => hNZ x hx j hj (memZ j x hxj hk))
      have h0 : η (R.cover x).choose x = 0 := (hη _).2.2.1 x hcx
      have hcmp := (abs_le.1 (hcomp j (R.cover x).choose x hxj (hV''V' _ x hcx))).2
      simp only [RegCharts.regArg, h1, h0]
      linarith
    · rw [if_neg hxj]
      linarith
  · intro j hj
    refine ⟨c, hcJ, ?_⟩
    rw [if_neg hj, if_pos hcJ]
    linarith
end GluedLocal
end GroundTheory.Heights₂.Heights.AnalyticLimit
