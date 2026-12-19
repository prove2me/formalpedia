-- Prove2me | solution 1 for ChoresWMMS.proxy_total_not_preserved
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:47:05.397948+00:00
-- url     : https://prove2.me/submissions/cb2176b9-84ca-4f12-ac79-41afffcc3567

import Theorems.hex_49.hex_37.Thm_ChoresWMMS_wmms_relaxes_prop
import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS
namespace PTG

open Finset

/-- The instance: weights `(2/3, 1/3)`, both agents value the items `(2/3, 1/3)`. -/
noncomputable def J : Instance (Fin 2) (Fin 2) := ⟨![2/3, 1/3], fun _ => ![2/3, 1/3]⟩

theorem J_valid : J.Valid := by
  refine ⟨fun i => ?_, fun i e => ?_⟩ <;> fin_cases i <;> (try fin_cases e) <;>
    simp [J] <;> norm_num

theorem J_norm : J.Normalized := by
  unfold Instance.Normalized; simp [J, Fin.sum_univ_two]; norm_num

theorem J_cost (a : Fin 2) : J.cost a univ = 1 := by
  unfold Instance.cost; simp [J, Fin.sum_univ_two]; norm_num

theorem J_wmms (a : Fin 2) : WMMS J a = J.w a := by
  apply le_antisymm
  · unfold WMMS
    have hw : 0 < J.w a := J_valid.1 a
    have hle : (univ : Finset (Fin 2 → Fin 2)).inf' univ_nonempty (fun A => unfairness J a A)
        ≤ unfairness J a id := inf'_le _ (mem_univ _)
    have hu : unfairness J a id ≤ 1 := by
      unfold unfairness
      apply sup'_le
      intro j _
      have hb : bundle (id : Fin 2 → Fin 2) j = {j} := by
        ext e; simp [bundle]
      rw [hb]
      unfold Instance.cost
      rw [sum_singleton]
      fin_cases a <;> fin_cases j <;> simp [J] <;> norm_num
    nlinarith
  · have := (wmms_relaxes_prop J J_valid).1 J_norm a
    rw [J_cost] at this
    linarith

theorem J_canonical : IsCanonical J := by
  refine ⟨J_valid, ?_, J_norm, ?_, J_cost, ?_, ?_, J_wmms⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp [J] <;> norm_num <;> simp_all [Fin.le_def]
  · intro i
    fin_cases i
    · exact ⟨0, by simp [J]⟩
    · exact ⟨1, by simp [J]; norm_num⟩
  · intro i e
    fin_cases e
    · exact ⟨0, by simp [J]⟩
    · exact ⟨1, by simp [J]; norm_num⟩
  · intro i a b hab
    fin_cases a <;> fin_cases b <;> simp [J] <;> norm_num <;> simp_all [Fin.le_def]

theorem J_inj : Function.Injective J.w := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [J] at h ⊢ <;> norm_num at h

theorem J_numGroups : numGroups J = 2 := by
  unfold numGroups weightValues
  rw [card_image_of_injective _ J_inj]
  simp

theorem gw_mem (r : ℕ) (h1 : 1 ≤ r) (hk : r ≤ numGroups J) :
    ∃ a, groupWeight J r = J.w a := by
  unfold groupWeight
  rw [dif_pos ⟨h1, hk⟩]
  have hm := (weightValues J).orderEmbOfFin_mem rfl
    ⟨numGroups J - r, by simp only [numGroups] at *; omega⟩
  simp only [weightValues, mem_image] at hm
  obtain ⟨a, _, ha⟩ := hm
  exact ⟨a, ha.symm⟩

theorem gw_mono (p q : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≤ numGroups J) :
    groupWeight J q ≤ groupWeight J p := by
  unfold groupWeight
  rw [dif_pos (⟨by omega, hq⟩ : 1 ≤ q ∧ q ≤ numGroups J),
    dif_pos (⟨hp, by omega⟩ : 1 ≤ p ∧ p ≤ numGroups J)]
  apply ((weightValues J).orderEmbOfFin rfl).monotone
  show numGroups J - q ≤ numGroups J - p
  omega

theorem gw_strict (p q : ℕ) (hp : 1 ≤ p) (hpq : p < q) (hq : q ≤ numGroups J) :
    groupWeight J q < groupWeight J p := by
  unfold groupWeight
  rw [dif_pos (⟨by omega, hq⟩ : 1 ≤ q ∧ q ≤ numGroups J),
    dif_pos (⟨hp, by omega⟩ : 1 ≤ p ∧ p ≤ numGroups J)]
  apply ((weightValues J).orderEmbOfFin rfl).strictMono
  show numGroups J - q < numGroups J - p
  omega

theorem gw2 : groupWeight J 2 = 1 / 3 := by
  have hk : numGroups J = 2 := J_numGroups
  obtain ⟨a, ha⟩ := gw_mem 2 (by norm_num) (by omega)
  obtain ⟨b, hb⟩ := gw_mem 1 (by norm_num) (by omega)
  have hlt := gw_strict 1 2 le_rfl (by norm_num) (by omega)
  rw [ha, hb] at hlt
  rw [ha]
  fin_cases a <;> fin_cases b <;> simp [J] at hlt ⊢
  all_goals (first | (norm_num at hlt; done) | norm_num)

theorem pc_le (h : ℕ) : proxyCost J 2 h ≤ 1 / 3 := by
  have hk : numGroups J = 2 := J_numGroups
  unfold proxyCost
  simp only []
  split_ifs with hS
  · set S := (Icc 2 (numGroups J)).filter fun q =>
        (h : ℝ) ≤ threshold J 2 + ∑ s ∈ Icc 2 q, (groupSize J s : ℝ)
    have hm := (show S ⊆ Icc 2 (numGroups J) from filter_subset _ _) (S.min'_mem hS)
    rw [mem_Icc] at hm
    rw [← gw2]
    exact gw_mono 2 _ (by norm_num) hm.1 hm.2
  · norm_num

end PTG
end ChoresWMMS

open ChoresWMMS ChoresWMMS.PTG Finset in
theorem solution :
    ∃ I : ChoresWMMS.Instance (Fin 2) (Fin 2), IsCanonical I ∧ numGroups I = 2 ∧
      (∀ a, I.cost a univ = 1) ∧ proxySum I 2 1 2 ≤ 2 / 3 ∧
      ∀ a, proxySum I 2 1 2 < I.cost a univ := by
  have hsum : proxySum J 2 1 2 ≤ 2 / 3 := by
    unfold proxySum
    have : ∑ h ∈ Icc 1 2, proxyCost J 2 h ≤ ∑ _h ∈ Icc 1 2, (1 / 3 : ℝ) :=
      sum_le_sum (fun h _ => pc_le h)
    simp at this
    linarith
  refine ⟨J, J_canonical, J_numGroups, J_cost, hsum, fun a => ?_⟩
  rw [J_cost]
  linarith
