-- Prove2me | solution 1 for ProperEqExtensive.Sec1.hypercube_properBR_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:51:55.340237+00:00
-- url     : https://prove2.me/submissions/41cb0c93-d059-4438-836f-f9f96d11bcbb

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game
import Theorems.hex_10.hex_7a.Thm_ProperEqExtensive_Sec1_hypercube_properBR

namespace ProperEqExtensive.Sec1

open ProperEqExtensive

noncomputable abbrev cubeV' (d : ℕ) : Finset (Fin d → ℝ) :=
  Finset.univ.image (fun b : Fin d → Bool => fun i => if b i then (1 : ℝ) else 0)

section
variable {d : ℕ} (u : Fin d → ℝ) (τ : Equiv.Perm (Fin d))

/-- Flip the coordinates with `u_k > 0` and permute by `τ`. -/
noncomputable def phi (s : Fin d → ℝ) : Fin d → ℝ := fun k => if 0 < u k then 1 - s (τ.symm k) else s (τ.symm k)

/-- Its inverse. -/
noncomputable def psi (v : Fin d → ℝ) : Fin d → ℝ := fun i => if 0 < u (τ i) then 1 - v (τ i) else v (τ i)

lemma psi_phi (s : Fin d → ℝ) : psi u τ (phi u τ s) = s := by
  funext i; simp only [psi, phi, Equiv.symm_apply_apply]; split_ifs <;> ring

lemma phi_psi (v : Fin d → ℝ) : phi u τ (psi u τ v) = v := by
  funext k; simp only [psi, phi, Equiv.apply_symm_apply]; split_ifs <;> ring

lemma mem_cube_iff (v : Fin d → ℝ) : v ∈ cubeV' d ↔ ∀ i, v i = 0 ∨ v i = 1 := by
  constructor
  · intro hv
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hv
    intro i; by_cases h : b i <;> simp [h]
  · intro hv
    refine Finset.mem_image.2 ⟨fun i => decide (v i = 1), Finset.mem_univ _, ?_⟩
    funext i
    rcases hv i with h | h <;> simp [h]

lemma phi_mem (s : Fin d → ℝ) (hs : s ∈ cubeV' d) : phi u τ s ∈ cubeV' d := by
  rw [mem_cube_iff] at hs ⊢
  intro k
  simp only [phi]
  rcases hs (τ.symm k) with h | h <;> split_ifs <;> simp [h]

lemma psi_mem (v : Fin d → ℝ) (hv : v ∈ cubeV' d) : psi u τ v ∈ cubeV' d := by
  rw [mem_cube_iff] at hv ⊢
  intro i
  simp only [psi]
  rcases hv (τ i) with h | h <;> split_ifs <;> simp [h]

lemma ip_phi (s : Fin d → ℝ) :
    ip u (phi u τ s) = (∑ k, if 0 < u k then u k else 0) + ip (fun i => -|u (τ i)|) s := by
  unfold ip phi
  have h1 : ∀ k, u k * (if 0 < u k then 1 - s (τ.symm k) else s (τ.symm k)) =
      (if 0 < u k then u k else 0) + -|u k| * s (τ.symm k) := by
    intro k
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.1 h)]; ring
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  exact (Equiv.sum_comp τ (fun k => -|u k| * s (τ.symm k))).symm.trans (by simp)

end

theorem hypercube_properBR_general' {d : ℕ} (u : Fin d → ℝ) (τ : Equiv.Perm (Fin d))
    (hτ : ∀ i j : Fin d, i ≤ j → |u (τ i)| ≤ |u (τ j)|) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (e : ℝ) (he0 : 0 < e) (he : e ≤ ε ^ (2 ^ d + 1) / (16 * ((2 : ℝ) ^ d) ^ 2 * (2 * d + 1))) :
    IsEpsProperBRVert (cubeV' d)
      u ε (fun k => if 0 < u k then 1 - e ^ ((τ.symm k).val + 1) else e ^ ((τ.symm k).val + 1)) := by
  set u' : Fin d → ℝ := fun i => -|u (τ i)| with hu'
  obtain ⟨w, hpos, hsum, hx, hord⟩ := hypercube_properBR u' (fun i => neg_nonpos.2 (abs_nonneg _))
    (fun i j h => neg_le_neg (hτ i j h)) ε hε0 hε1 e he0 he
  refine ⟨fun v => w (psi u τ v), fun v hv => hpos _ (psi_mem u τ v hv), ?_, ?_, ?_⟩
  · rw [← hsum]
    exact Finset.sum_nbij' (psi u τ) (phi u τ) (fun v hv => psi_mem u τ v hv)
      (fun s hs => phi_mem u τ s hs) (fun v _ => phi_psi u τ v) (fun s _ => psi_phi u τ s)
      (fun v _ => rfl)
  · have hre : ∑ v ∈ cubeV' d, w (psi u τ v) • v = ∑ s ∈ cubeV' d, w s • phi u τ s :=
      Finset.sum_nbij' (psi u τ) (phi u τ) (fun v hv => psi_mem u τ v hv)
        (fun s hs => phi_mem u τ s hs) (fun v _ => phi_psi u τ v) (fun s _ => psi_phi u τ s)
        (fun v _ => by rw [phi_psi])
    rw [hre]
    funext k
    have hxk := congrFun hx (τ.symm k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxk ⊢
    simp only [phi]
    split_ifs with h
    · simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, hxk]
    · exact hxk
  · intro v hv v' hv' hlt
    apply hord _ (psi_mem u τ v hv) _ (psi_mem u τ v' hv')
    rw [← phi_psi u τ v, ← phi_psi u τ v', ip_phi, ip_phi] at hlt
    linarith

end ProperEqExtensive.Sec1

open ProperEqExtensive in
theorem solution {d : ℕ} (u : Fin d → ℝ) (τ : Equiv.Perm (Fin d))
    (hτ : ∀ i j : Fin d, i ≤ j → |u (τ i)| ≤ |u (τ j)|) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (e : ℝ) (he0 : 0 < e) (he : e ≤ ε ^ (2 ^ d + 1) / (16 * ((2 : ℝ) ^ d) ^ 2 * (2 * d + 1))) :
    IsEpsProperBRVert (Finset.univ.image (fun b : Fin d → Bool => fun i => if b i then (1 : ℝ) else 0))
      u ε (fun k => if 0 < u k then 1 - e ^ ((τ.symm k).val + 1) else e ^ ((τ.symm k).val + 1)) :=
  ProperEqExtensive.Sec1.hypercube_properBR_general' u τ hτ ε hε0 hε1 e he0 he
