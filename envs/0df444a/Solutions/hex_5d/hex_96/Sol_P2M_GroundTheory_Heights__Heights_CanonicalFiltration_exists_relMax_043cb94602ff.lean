-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CanonicalFiltration_exists_relMax_043cb94602ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:18.952594+00:00
-- url     : https://prove2.me/submissions/0d324a3f-bfab-4841-8daa-98625e8b4941

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
import Theorems.hex_1c.hex_54.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_mono_a7de0e007212
import Theorems.hex_51.hex_88.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_lt_of_saturated_48adb8d35732
import Theorems.hex_2f.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_le_saturation_8727539b3f7d
import Theorems.hex_d6.hex_17.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_saturated_of_saturation_le_0828bf06382b
import Theorems.hex_6b.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_rank_saturation_eac016b7948a
import Theorems.hex_fe.hex_32.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_degree_le_of_le_of_rank_eq_88525c8fefc7
import Theorems.hex_bf.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_defect_sup_inf_4c8adb470736
import Theorems.hex_93.hex_31.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_relSlope_le_iff_761cba4e8284
import Theorems.hex_5f.hex_42.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_le_relSlope_iff_0f81f10709b4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)
namespace GroundTheory.Heights₂.Heights.CanonicalFiltration
theorem _root_.solution (hfin : DegreeBoundedFinite.Statement) (hsub : DegreeSupInf.Statement)
    {F : Submodule (𝓞 K) E.carrier} (hF : E.Saturated F) (hFt : F < ⊤) :
    ∃ G, F < G ∧ E.Saturated G ∧ (∀ H, F < H → E.relSlope F H ≤ E.relSlope F G) ∧
      ∀ H, F < H → E.relSlope F H = E.relSlope F G → H ≤ G := by
  set c0 := E.relSlope F ⊤
  set n : ℝ := (E.rank ⊤ : ℝ)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let S : Set (Submodule (𝓞 K) E.carrier) := {H | F < H ∧ c0 ≤ E.relSlope F H}
  have hSfin : S.Finite := by
    refine (hfin K E ((E.normDegree F - |c0| * n) * Module.finrank ℚ K)).subset ?_
    rintro H ⟨hFH, hc⟩
    show (E.normDegree F - |c0| * n) * Module.finrank ℚ K ≤ E.degree H
    have hr := rank_lt_of_saturated E hF hFH
    have hrr : (0 : ℝ) < (E.rank H : ℝ) - E.rank F := sub_pos.mpr (by exact_mod_cast hr)
    have hrH : (E.rank H : ℝ) ≤ n := (Nat.cast_le (α := ℝ)).mpr (rank_mono E (le_top : H ≤ ⊤))
    have hrF : (0 : ℝ) ≤ E.rank F := Nat.cast_nonneg _
    rw [le_relSlope_iff E hr] at hc
    have e1 : 0 ≤ (|c0| + c0) * ((E.rank H : ℝ) - E.rank F) :=
      mul_nonneg (by linarith [neg_abs_le c0]) hrr.le
    have e2 : 0 ≤ |c0| * (n - ((E.rank H : ℝ) - E.rank F)) := mul_nonneg (abs_nonneg _) (by linarith)
    have h3 : E.normDegree F - |c0| * n ≤ E.normDegree H := by nlinarith
    have h4 : E.normDegree H * Module.finrank ℚ K = E.degree H := by
      unfold HermitianBundle.normDegree
      field_simp
    nlinarith
  have hSne : S.Nonempty := ⟨⊤, hFt, le_rfl⟩
  obtain ⟨G0, hG0S, hG0max⟩ := Set.exists_max_image S (E.relSlope F) hSfin hSne
  set s := E.relSlope F G0
  have hmax : ∀ H, F < H → E.relSlope F H ≤ s := by
    intro H hH
    by_cases hc : c0 ≤ E.relSlope F H
    · exact hG0max H ⟨hH, hc⟩
    · exact (lt_of_not_ge hc).le.trans hG0S.2
  have hmax' : ∀ I, F ≤ I → E.normDegree I - s * E.rank I ≤ E.normDegree F - s * E.rank F := by
    intro I hI
    rcases hI.lt_or_eq with hI | rfl
    · exact (relSlope_le_iff E (rank_lt_of_saturated E hF hI) s).mp (hmax I hI)
    · exact le_rfl
  let T : Set (Submodule (𝓞 K) E.carrier) := {H | F < H ∧ E.relSlope F H = s}
  have hTfin : T.Finite := hSfin.subset fun H hH ↦ ⟨hH.1, hG0S.2.trans hH.2.ge⟩
  obtain ⟨G, hGT, hGmax⟩ := hTfin.exists_maximal ⟨G0, hG0S.1, rfl⟩
  have hsupT : ∀ H ∈ T, G ⊔ H ∈ T := by
    intro H hH
    have hFU : F < G ⊔ H := lt_of_lt_of_le hGT.1 le_sup_left
    refine ⟨hFU, le_antisymm (hmax _ hFU) ?_⟩
    rw [le_relSlope_iff E (rank_lt_of_saturated E hF hFU)]
    have hI := hmax' (G ⊓ H) (le_inf hGT.1.le hH.1.le)
    have hG := (le_relSlope_iff E (rank_lt_of_saturated E hF hGT.1) s).mp hGT.2.ge
    have hH' := (le_relSlope_iff E (rank_lt_of_saturated E hF hH.1) s).mp hH.2.ge
    have hsm := defect_sup_inf E hsub s G H
    linarith
  have hlarge : ∀ H, F < H → E.relSlope F H = s → H ≤ G := fun H hFH hs ↦
    le_sup_right.trans (hGmax (hsupT H ⟨hFH, hs⟩) le_sup_left)
  have hsat : E.Saturated G := by
    refine saturated_of_saturation_le E (hlarge _ (lt_of_lt_of_le hGT.1 (le_saturation E G)) ?_)
    have hFS : F < saturation E G := lt_of_lt_of_le hGT.1 (le_saturation E G)
    refine le_antisymm (hmax _ hFS) ?_
    rw [le_relSlope_iff E (rank_lt_of_saturated E hF hFS)]
    have hG := (le_relSlope_iff E (rank_lt_of_saturated E hF hGT.1) s).mp hGT.2.ge
    have hdeg := degree_le_of_le_of_rank_eq E (le_saturation E G) (rank_saturation E G).symm
    have hnd : E.normDegree G ≤ E.normDegree (saturation E G) :=
      div_le_div_of_nonneg_right hdeg hd.le
    rw [rank_saturation E G]
    linarith
  refine ⟨G, hGT.1, hsat, fun H hH ↦ (hmax H hH).trans_eq hGT.2.symm, fun H hH heq ↦ ?_⟩
  exact hlarge H hH (heq.trans hGT.2)
end GroundTheory.Heights₂.Heights.CanonicalFiltration
