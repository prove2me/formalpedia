-- Prove2me | solution 1 for ProperEqExtensive.Sec2.def24_printed_reversed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:28:18.994011+00:00
-- url     : https://prove2.me/submissions/478e68d2-dcaa-49b5-933e-f242ea9d32bf

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive Filter Topology

/-- One player, two actions: action `0` pays `1`, action `1` pays `0`. -/
def d24G : NFGame (Fin 1) (fun _ => Fin 2) := ⟨fun _ s => if s 0 = 0 then 1 else 0⟩

lemma d24_exp (π : ∀ _ : Fin 1, Fin 2 → ℝ) : d24G.expUtil 0 π = π 0 0 := by
  unfold NFGame.expUtil
  rw [Finset.sum_nbij' (t := Finset.univ) (fun s => s 0) (fun b => fun _ => b) (by simp) (by simp)
    (fun s _ => by funext j; fin_cases j; rfl) (fun b _ => rfl)
    (g := fun b => π 0 b * (if b = 0 then 1 else 0)) (fun s _ => by
      simp only [Fin.prod_univ_one, d24G])]
  simp [Fin.sum_univ_two]

lemma d24_dev (π : ∀ _ : Fin 1, Fin 2 → ℝ) (a : Fin 2) :
    d24G.devUtil 0 a π = pureMixed a 0 := by
  unfold NFGame.devUtil
  rw [d24_exp]
  simp [Function.update]

theorem def24_printed_reversed' :
    ∃ (G : NFGame (Fin 1) (fun _ => Fin 2)) (πt : ℕ → ∀ _ : Fin 1, Fin 2 → ℝ) (εt : ℕ → ℝ)
      (πs : ∀ _ : Fin 1, Fin 2 → ℝ),
      (∀ t, 0 < εt t) ∧ Tendsto εt atTop (𝓝 0) ∧ Tendsto πt atTop (𝓝 πs) ∧
      (∀ t, ∀ i, IsFullyMixed (πt t i) ∧ ∀ s s' : Fin 2,
        G.devUtil i s (πt t) < G.devUtil i s' (πt t) → πt t i s' ≤ εt t * πt t i s) ∧
      ¬ G.IsNash πs := by
  let εt : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 2)
  have hεpos : ∀ t, 0 < εt t := fun t => by simp only [εt]; positivity
  have hεlim : Tendsto εt atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℕ => (t : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [εt, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h
  let πt : ℕ → ∀ _ : Fin 1, Fin 2 → ℝ := fun t _ b =>
    if b = 0 then εt t / (1 + εt t) else 1 / (1 + εt t)
  let πs : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ b => if b = 0 then 0 else 1
  refine ⟨d24G, πt, εt, πs, hεpos, hεlim, ?_, fun t i => ?_, ?_⟩
  · rw [tendsto_pi_nhds]; intro i
    rw [tendsto_pi_nhds]; intro b
    by_cases hb : b = 0
    · simp only [πt, πs, hb, if_true]
      have h := hεlim.div (tendsto_const_nhds.add hεlim) (by norm_num : (1 : ℝ) + 0 ≠ 0)
      rwa [zero_div] at h
    · simp only [πt, πs, hb, if_false]
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add hεlim)
        (by norm_num : (1 : ℝ) + 0 ≠ 0)
      rwa [add_zero, div_one] at h
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have he := hεpos t
    refine ⟨⟨fun b => ?_, ?_⟩, fun s s' h => ?_⟩
    · simp only [πt]; split_ifs <;> positivity
    · simp only [πt, Fin.sum_univ_two]
      simp only [Fin.isValue, if_true, one_ne_zero, if_false]
      field_simp
      ring
    · rw [d24_dev, d24_dev] at h
      fin_cases s <;> fin_cases s' <;> norm_num [pureMixed] at h
      simp only [πt]
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, if_true, one_ne_zero, if_false]
      apply le_of_eq; field_simp
  · rintro ⟨-, h⟩
    have h2 := h 0 0
    rw [d24_dev, d24_exp] at h2
    simp [πs, pureMixed] at h2
    norm_num at h2

end ProperEqExtensive.Sec2

open ProperEqExtensive Filter Topology in
theorem solution :
    ∃ (G : NFGame (Fin 1) (fun _ => Fin 2)) (πt : ℕ → ∀ _ : Fin 1, Fin 2 → ℝ) (εt : ℕ → ℝ)
      (πs : ∀ _ : Fin 1, Fin 2 → ℝ),
      (∀ t, 0 < εt t) ∧ Tendsto εt atTop (𝓝 0) ∧ Tendsto πt atTop (𝓝 πs) ∧
      (∀ t, ∀ i, IsFullyMixed (πt t i) ∧ ∀ s s' : Fin 2,
        G.devUtil i s (πt t) < G.devUtil i s' (πt t) → πt t i s' ≤ εt t * πt t i s) ∧
      ¬ G.IsNash πs :=
  ProperEqExtensive.Sec2.def24_printed_reversed'
