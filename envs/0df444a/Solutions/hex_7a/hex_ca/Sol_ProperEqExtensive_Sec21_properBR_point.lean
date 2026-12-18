-- Prove2me | solution 1 for ProperEqExtensive.Sec21.properBR_point
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:16:33.959353+00:00
-- url     : https://prove2.me/submissions/86001cf9-8b4f-4e26-a16b-73975273fbf7

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq
import Theorems.hex_d9.hex_2d.Thm_ProperEqExtensive_Sec21_expUtil_eq_U

namespace ProperEqExtensive.Sec21

open ProperEqExtensive NFGame Classical

theorem U_update_eq_ip (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    Γ.U i (Function.update x i y) = ip (Γ.uvec i x) y := by
  unfold EFG.U EFG.uvec ip
  have hp : ∀ t : EFGTerm Γ.n Γ.T, (∏ j, Function.update x i y j (t.seq j)) =
      y (t.seq i) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j) := by
    intro t
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hp]
  induction Γ.terms with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ih]
    have : ∀ σ : Fin (Γ.T i).m,
        (((if decide (t.seq i = σ) = true then t :: L.filter (fun t => decide (t.seq i = σ))
            else L.filter (fun t => decide (t.seq i = σ))).map
          (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j))).sum) * y σ =
        (if t.seq i = σ then (t.pay i : ℝ) * (∏ j ∈ Finset.univ.erase i, x j (t.seq j)) * y σ else 0) +
          ((L.filter (fun t => decide (t.seq i = σ))).map
            (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j))).sum * y σ := by
      intro σ
      by_cases h : t.seq i = σ <;> simp [h, add_mul]
    rw [Finset.sum_congr rfl (fun σ _ => this σ), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    ring

theorem dev_eq_ip (Γ : EFG) (π : ∀ j, ↥(Γ.toVGame.V j) → ℝ) (i : Fin Γ.n) (a : ↥((Γ.T i).pure)) :
    Γ.toVGame.toNF.devUtil i a π =
      ip (Γ.uvec i (fun j => Γ.toVGame.expect π j)) (a : Fin (Γ.T i).m → ℝ) := by
  rw [← U_update_eq_ip]
  unfold NFGame.devUtil
  rw [expUtil_eq_U]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    unfold VGame.expect
    simp only [Function.update_self, pureMixed]
    refine (Fintype.sum_eq_single a (fun b hb => ?_)).trans ?_
    · rw [ite_smul, if_neg (by exact hb), zero_smul]
    · rw [ite_smul, if_pos (by rfl), one_smul]
  · simp only [Function.update_of_ne hj]
    unfold VGame.expect
    simp [hj]

theorem properBR_point' (Γ : EFG) (ε : ℝ) (i : Fin Γ.n) (π : ∀ j, ↥(Γ.toVGame.V j) → ℝ)
    (h : Γ.toVGame.toNF.IsEpsProperBR ε i π) :
    IsEpsProperBRVert (Γ.T i).pure (Γ.uvec i (fun j => Γ.toVGame.expect π j)) ε
      (Γ.toVGame.expect π i) := by
  obtain ⟨⟨hpos, hsum⟩, hprop⟩ := h
  set w : (Fin (Γ.T i).m → ℝ) → ℝ := fun s => if hs : s ∈ (Γ.T i).pure then π i ⟨s, hs⟩ else 0
  have hw : ∀ s (hs : s ∈ (Γ.T i).pure), w s = π i ⟨s, hs⟩ := fun s hs => by simp [w, hs]
  refine ⟨w, fun s hs => by rw [hw s hs]; exact hpos _, ?_, ?_, fun s hs s' hs' hlt => ?_⟩
  · rw [← Finset.sum_attach]
    rw [← hsum]
    exact Finset.sum_congr rfl fun s _ => hw s.1 s.2
  · unfold VGame.expect
    rw [← Finset.sum_coe_sort (Γ.T i).pure]
    exact Fintype.sum_congr _ _ fun s => by rw [hw s.1 s.2]
  · rw [hw s hs, hw s' hs']
    apply hprop
    have h1 := dev_eq_ip Γ π i ⟨s, hs⟩
    have h2 := dev_eq_ip Γ π i ⟨s', hs'⟩
    exact h1 ▸ h2 ▸ hlt

end ProperEqExtensive.Sec21

open ProperEqExtensive NFGame Classical in
theorem solution (Γ : EFG) (ε : ℝ) (i : Fin Γ.n) (π : ∀ j, ↥(Γ.toVGame.V j) → ℝ)
    (h : Γ.toVGame.toNF.IsEpsProperBR ε i π) :
    IsEpsProperBRVert (Γ.T i).pure (Γ.uvec i (fun j => Γ.toVGame.expect π j)) ε
      (Γ.toVGame.expect π i) :=
  ProperEqExtensive.Sec21.properBR_point' Γ ε i π h
