-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.fixed_point_regulators_post_support
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:32:12.388597+00:00
-- url     : https://prove2.me/submissions/4dda5586-3638-4850-a188-e935d4e7c65f

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_bd.hex_c5.Thm_Kyprianou_Ch08_StorageV2_fixed_point_regulators_regular
import Theorems.hex_53.hex_c9.Thm_Kyprianou_Ch08_StorageV2_stieltjes_null_on_atomless_right_flat_set
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Set Filter Topology Function Kyprianou.Ch08.StorageV2
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal

/-! Adapted from the deterministic atom and local-constancy argument of the
accepted Avram positive-barrier Lean proof (submission
240e94d6-648d-401d-ab3e-e97ea0c4d17d). -/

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

private theorem leftLimF_nonneg (t : ℝ) : 0 ≤ leftLim F t :=
  (h.F_nonneg (t - 1)).trans (h.monoF.le_leftLim (by linarith))

private theorem leftLimG_nonneg (t : ℝ) : 0 ≤ leftLim G t :=
  (h.G_nonneg (t - 1)).trans (h.monoG.le_leftLim (by linarith))

private theorem jumpF {t : ℝ} (hlt : leftLim F t < F t) : y t - F t + G t = a := by
  have h1 : F t ≤ max (leftLim F t) (max 0 (y t + G t - a)) := by
    have e := h.hF t
    rw [e]
    refine rsup_le fun s hs => ?_
    rcases lt_or_eq_of_le hs with hlt' | rfl
    · exact le_max_of_le_left ((h.termF_le (le_refl s)).trans (h.monoF.le_leftLim hlt'))
    · exact le_max_right _ _
  have h0 := h.leftLimF_nonneg t
  have h2 : F t ≤ y t + G t - a := by
    rcases le_total (leftLim F t) (max 0 (y t + G t - a)) with hc | hc
    · rw [max_eq_right hc] at h1
      rcases le_total 0 (y t + G t - a) with hd | hd
      · rwa [max_eq_right hd] at h1
      · rw [max_eq_left hd] at h1; linarith
    · rw [max_eq_left hc] at h1; linarith
  linarith [h.V_le t]

private theorem jumpG {t : ℝ} (hlt : leftLim G t < G t) : y t - F t + G t = 0 := by
  have h1 : G t ≤ max (leftLim G t) (max 0 (F t - y t)) := by
    have e := h.hG t
    rw [e]
    refine rsup_le fun s hs => ?_
    rcases lt_or_eq_of_le hs with hlt' | rfl
    · exact le_max_of_le_left ((h.termG_le (le_refl s)).trans (h.monoG.le_leftLim hlt'))
    · exact le_max_right _ _
  have h0 := h.leftLimG_nonneg t
  have h2 : G t ≤ F t - y t := by
    rcases le_total (leftLim G t) (max 0 (F t - y t)) with hc | hc
    · rw [max_eq_right hc] at h1
      rcases le_total 0 (F t - y t) with hd | hd
      · rwa [max_eq_right hd] at h1
      · rw [max_eq_left hd] at h1; linarith
    · rw [max_eq_left hc] at h1; linarith
  linarith [h.V_nonneg t]

private theorem rcV (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t)
    (t : ℝ) : ContinuousWithinAt (fun u => y u - F u + G u) (Ici t) t := by
  obtain ⟨_, _, hF, hG, _⟩ :=
    Kyprianou.Ch08.StorageV2.fixed_point_regulators_regular y a F G h ha hrc
  exact ((hrc t).sub (hF t)).add (hG t)

private theorem constF (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t) {t : ℝ}
    (hV : y t - F t + G t < a) : ∃ δ > 0, ∀ s ∈ Ico t (t + δ), F s = F t := by
  set ε := (a - (y t - F t + G t)) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (h.rcV ha hrc t) ε hεpos
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hFs : F s ≤ max (F t) (F s - ε) := by
    conv_lhs => rw [h.hF s]
    refine rsup_le fun u hu => ?_
    rcases le_or_gt u t with hut | hut
    · exact le_max_of_le_left ((h.termF_le (le_refl u)).trans (h.monoF hut))
    · apply max_le
      · exact le_max_of_le_left (h.F_nonneg t)
      · have h1 := hδb (show u ∈ Ici t from hut.le)
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2])
        rw [Real.dist_eq, abs_lt] at h1
        have h2 : F u ≤ F s := h.monoF hu
        exact le_max_of_le_right (by linarith)
  have h3 : F s ≤ F t := by
    rcases le_total (F t) (F s - ε) with hd | hd
    · rw [max_eq_right hd] at hFs; linarith
    · rwa [max_eq_left hd] at hFs
  exact le_antisymm h3 (h.monoF hs.1)

private theorem constG (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t) {t : ℝ}
    (hV : 0 < y t - F t + G t) : ∃ δ > 0, ∀ s ∈ Ico t (t + δ), G s = G t := by
  set ε := (y t - F t + G t) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousWithinAt_iff.1 (h.rcV ha hrc t) ε hεpos
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hGs : G s ≤ max (G t) (G s - ε) := by
    conv_lhs => rw [h.hG s]
    refine rsup_le fun u hu => ?_
    rcases le_or_gt u t with hut | hut
    · exact le_max_of_le_left ((h.termG_le (le_refl u)).trans (h.monoG hut))
    · apply max_le
      · exact le_max_of_le_left (h.G_nonneg t)
      · have h1 := hδb (show u ∈ Ici t from hut.le)
          (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2])
        rw [Real.dist_eq, abs_lt] at h1
        have h2 : G u ≤ G s := h.monoG hu
        exact le_max_of_le_right (by linarith)
  have h3 : G s ≤ G t := by
    rcases le_total (G t) (G s - ε) with hd | hd
    · rw [max_eq_right hd] at hGs; linarith
    · rwa [max_eq_left hd] at hGs
  exact le_antisymm h3 (h.monoG hs.1)


end FP

end Kyprianou.Ch08.StorageV2.DeterministicConstruction
end ProofAux

theorem solution (y : ℝ → ℝ) (a : ℝ) (F G : ℝ → ℝ) (h : FP y a F G)
    (ha : 0 < a) (hrc : ∀ t, ContinuousWithinAt y (Ici t) t) :
    ∃ U L : StieltjesFunction ℝ, (⇑U = F) ∧ (⇑L = G) ∧
      U.measure {t : ℝ | y t - F t + G t < a} = 0 ∧
      L.measure {t : ℝ | 0 < y t - F t + G t} = 0 := by
  obtain ⟨hF, hG, hFc, hGc, _⟩ :=
    Kyprianou.Ch08.StorageV2.fixed_point_regulators_regular y a F G h ha hrc
  let U : StieltjesFunction ℝ := ⟨F, hF, hFc⟩
  let L : StieltjesFunction ℝ := ⟨G, hG, hGc⟩
  refine ⟨U, L, rfl, rfl, stieltjes_null_on_atomless_right_flat_set U _ ?_, stieltjes_null_on_atomless_right_flat_set L _ ?_⟩
  · intro t ht
    refine ⟨?_, h.constF ha hrc ht⟩
    change leftLim F t = F t
    by_contra hne
    exact ht.ne (h.jumpF (lt_of_le_of_ne (hF.leftLim_le le_rfl) hne))
  · intro t ht
    refine ⟨?_, h.constG ha hrc ht⟩
    change leftLim G t = G t
    by_contra hne
    exact ht.ne' (h.jumpG (lt_of_le_of_ne (hG.leftLim_le le_rfl) hne))
