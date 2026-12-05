-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.fixed_point_regulators_regular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:30:29.741917+00:00
-- url     : https://prove2.me/submissions/97425477-63f4-4354-a27a-b3b8fca15075

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology Function Kyprianou.Ch08.StorageV2.DeterministicConstruction

/-! Adapted from the deterministic right-continuity argument of the
accepted Avram positive-barrier proof, submission
240e94d6-648d-401d-ab3e-e97ea0c4d17d. -/

section ProofAux
namespace Kyprianou.Ch08.StorageV2.DeterministicConstruction

private theorem rsup_le {h : ℝ → ℝ} {t c : ℝ} (H : ∀ s ≤ t, h s ≤ c) : rsup h t ≤ c := by
  haveI : Nonempty (Iic t) := ⟨⟨t, Set.mem_Iic.2 le_rfl⟩⟩
  exact ciSup_le fun s => H s s.2

private theorem le_rsup {h : ℝ → ℝ} {t c s : ℝ} (hb : ∀ u ≤ t, h u ≤ c) (hs : s ≤ t) : h s ≤ rsup h t :=
  le_ciSup (f := fun u : Iic t => h u) ⟨c, by rintro _ ⟨u, rfl⟩; exact hb u u.2⟩ ⟨s, hs⟩

private theorem rsup_mono_t {h : ℝ → ℝ} {t t' c : ℝ} (hb : ∀ u ≤ t', h u ≤ c) (htt : t ≤ t') :
    rsup h t ≤ rsup h t' :=
  rsup_le fun s hs => le_rsup hb (hs.trans htt)


variable {y : ℝ → ℝ} {a : ℝ} {F G : ℝ → ℝ}

namespace FP

variable (h : FP y a F G)
include h
private theorem termF_le {t s : ℝ} (hs : s ≤ t) : max 0 (y s + G s - a) ≤ F t := by
  obtain ⟨c, hc⟩ := h.bF t; rw [h.hF t]; exact le_rsup hc hs

private theorem termG_le {t s : ℝ} (hs : s ≤ t) : max 0 (F s - y s) ≤ G t := by
  obtain ⟨c, hc⟩ := h.bG t; rw [h.hG t]; exact le_rsup hc hs

private theorem F_nonneg (t : ℝ) : 0 ≤ F t := (le_max_left _ _).trans (h.termF_le (le_refl t))

private theorem G_nonneg (t : ℝ) : 0 ≤ G t := (le_max_left _ _).trans (h.termG_le (le_refl t))

private theorem monoF : Monotone F := fun t t' htt => by
  rw [h.hF t, h.hF t']; obtain ⟨c, hc⟩ := h.bF t'; exact rsup_mono_t hc htt

private theorem monoG : Monotone G := fun t t' htt => by
  rw [h.hG t, h.hG t']; obtain ⟨c, hc⟩ := h.bG t'; exact rsup_mono_t hc htt

private theorem V_le (t : ℝ) : y t - F t + G t ≤ a := by
  linarith [le_max_right 0 (y t + G t - a), h.termF_le (le_refl t)]

private theorem V_nonneg (t : ℝ) : 0 ≤ y t - F t + G t := by
  linarith [le_max_right 0 (F t - y t), h.termG_le (le_refl t)]

private theorem claimA {t : ℝ} (hrc : ContinuousWithinAt y (Ici t) t) :
    rightLim F t ≤ max (F t) (y t + rightLim G t - a) := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 hrc (ε / 3) (by positivity)
  have hev : ∀ᶠ s in 𝓝[>] t, G s < rightLim G t + ε / 3 :=
    (h.monoG.tendsto_rightLim t).eventually (gt_mem_nhds (by linarith))
  obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT (show t < t + δ by linarith))).exists
  have hFs : F s ≤ max (F t) (y t + rightLim G t - a + 2 * ε / 3) := by
    rw [h.hF s]
    refine rsup_le fun u hu => ?_
    rcases le_or_gt u t with hut | hut
    · exact le_max_of_le_left ((h.termF_le (le_refl u)).trans (h.monoF hut))
    · apply max_le
      · exact le_max_of_le_left (h.F_nonneg t)
      · have h1 : y u < y t + ε / 3 := by
          have := hδb (show u ∈ Ici t from hut.le)
            (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs2.2])
          rw [Real.dist_eq, abs_lt] at this; linarith
        have h2 : G u ≤ G s := h.monoG hu
        exact le_max_of_le_right (by linarith)
  have h3 : rightLim F t ≤ F s := h.monoF.rightLim_le hs2.1
  have h4 : max (F t) (y t + rightLim G t - a + 2 * ε / 3) ≤
      max (F t) (y t + rightLim G t - a) + 2 * ε / 3 :=
    max_le (by linarith [le_max_left (F t) (y t + rightLim G t - a)])
      (by linarith [le_max_right (F t) (y t + rightLim G t - a)])
  linarith

private theorem claimB {t : ℝ} (hrc : ContinuousWithinAt y (Ici t) t) :
    rightLim G t ≤ max (G t) (rightLim F t - y t) := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 hrc (ε / 3) (by positivity)
  have hev : ∀ᶠ s in 𝓝[>] t, F s < rightLim F t + ε / 3 :=
    (h.monoF.tendsto_rightLim t).eventually (gt_mem_nhds (by linarith))
  obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT (show t < t + δ by linarith))).exists
  have hGs : G s ≤ max (G t) (rightLim F t - y t + 2 * ε / 3) := by
    rw [h.hG s]
    refine rsup_le fun u hu => ?_
    rcases le_or_gt u t with hut | hut
    · exact le_max_of_le_left ((h.termG_le (le_refl u)).trans (h.monoG hut))
    · apply max_le
      · exact le_max_of_le_left (h.G_nonneg t)
      · have h1 : y t - ε / 3 < y u := by
          have := hδb (show u ∈ Ici t from hut.le)
            (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs2.2])
          rw [Real.dist_eq, abs_lt] at this; linarith
        have h2 : F u ≤ F s := h.monoF hu
        exact le_max_of_le_right (by linarith)
  have h3 : rightLim G t ≤ G s := h.monoG.rightLim_le hs2.1
  have h4 : max (G t) (rightLim F t - y t + 2 * ε / 3) ≤
      max (G t) (rightLim F t - y t) + 2 * ε / 3 :=
    max_le (by linarith [le_max_left (G t) (rightLim F t - y t)])
      (by linarith [le_max_right (G t) (rightLim F t - y t)])
  linarith

private theorem rightLim_eq (ha : 0 < a) {t : ℝ} (hrc : ContinuousWithinAt y (Ici t) t) :
    rightLim F t = F t ∧ rightLim G t = G t := by
  have hA := h.claimA hrc
  have hB := h.claimB hrc
  have hF1 : F t ≤ rightLim F t := h.monoF.le_rightLim le_rfl
  have hG1 : G t ≤ rightLim G t := h.monoG.le_rightLim le_rfl
  have hband := h.V_le t
  have hband2 := h.V_nonneg t
  have hFeq : rightLim F t ≤ F t := by
    by_contra hc
    push Not at hc
    have hA' : rightLim F t ≤ y t + rightLim G t - a := by
      rcases le_total (F t) (y t + rightLim G t - a) with hd | hd
      · rwa [max_eq_right hd] at hA
      · rw [max_eq_left hd] at hA; linarith
    rcases lt_or_ge (G t) (rightLim G t) with hg | hg
    · have hB' : rightLim G t ≤ rightLim F t - y t := by
        rcases le_total (G t) (rightLim F t - y t) with hd | hd
        · rwa [max_eq_right hd] at hB
        · rw [max_eq_left hd] at hB; linarith
      linarith
    · linarith
  refine ⟨le_antisymm hFeq hF1, le_antisymm ?_ hG1⟩
  by_contra hc
  push Not at hc
  have hB' : rightLim G t ≤ rightLim F t - y t := by
    rcases le_total (G t) (rightLim F t - y t) with hd | hd
    · rwa [max_eq_right hd] at hB
    · rw [max_eq_left hd] at hB; linarith
  have : rightLim F t = F t := le_antisymm hFeq hF1
  linarith

private theorem rcF (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t) (t : ℝ) :
    ContinuousWithinAt F (Ici t) t :=
  continuousWithinAt_Ioi_iff_Ici.1
    (h.monoF.continuousWithinAt_Ioi_iff_rightLim_eq.2 (h.rightLim_eq ha (hrc t)).1)

private theorem rcG (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t) (t : ℝ) :
    ContinuousWithinAt G (Ici t) t :=
  continuousWithinAt_Ioi_iff_Ici.1
    (h.monoG.continuousWithinAt_Ioi_iff_rightLim_eq.2 (h.rightLim_eq ha (hrc t)).2)


end FP
end Kyprianou.Ch08.StorageV2.DeterministicConstruction
end ProofAux

theorem solution (y : ℝ → ℝ) (a : ℝ) (F G : ℝ → ℝ) (h : FP y a F G)
    (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t) :
    Monotone F ∧ Monotone G ∧ (∀ t, ContinuousWithinAt F (Ici t) t) ∧
      (∀ t, ContinuousWithinAt G (Ici t) t) ∧ (∀ t, y t - F t + G t ∈ Icc 0 a) := by
  exact ⟨h.monoF, h.monoG, h.rcF ha hrc, h.rcG ha hrc, fun t => ⟨h.V_nonneg t, h.V_le t⟩⟩
