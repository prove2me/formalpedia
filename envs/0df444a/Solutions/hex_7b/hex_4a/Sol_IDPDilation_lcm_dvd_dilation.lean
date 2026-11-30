-- Prove2me | solution 1 for IDPDilation.lcm_dvd_dilation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:17:34.498384+00:00
-- url     : https://prove2.me/submissions/8555c15a-5ba2-438f-b3e6-84cb17bd507c

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation.P22Aux

open FourBlockIP.FPT

theorem lcm_dvd_dilation (cls : MatrixClass) (M Δ : ℕ)
    (hcls : ∀ N : ℕ, 1 ≤ N → N ≤ Δ → (⟨1, 1, fun _ _ => (N : ℤ)⟩ : SizedMatrix) ∈ cls)
    (h : IDPAfterDilation cls M) : (Finset.Icc 1 Δ).lcm id ∣ M := by
  classical
  apply Finset.lcm_dvd
  intro N hN
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hN
  simp only [id]
  have hI := h 1 1 (fun _ _ => (N : ℤ)) (hcls N h1 h2) (fun _ => 1)
  have hNr : (0 : ℝ) < N := by exact_mod_cast h1
  have hmem : castVec (fun _ : Fin 1 => (M : ℤ)) ∈ (N : ℝ) • ((M : ℝ) •
      {x : Fin 1 → ℝ | (∀ j, 0 ≤ x j) ∧
        (fun i => ∑ j, (((fun _ _ => (N : ℤ)) : Matrix (Fin 1) (Fin 1) ℤ) i j : ℝ) * x j) =
          castVec (fun _ : Fin 1 => (1 : ℤ))}) := by
    refine ⟨(M : ℝ) • fun _ => (1 / (N : ℝ)), ⟨fun _ => 1 / (N : ℝ), ⟨fun _ => by positivity, ?_⟩, rfl⟩, ?_⟩
    · funext i
      simp [castVec]
      field_simp
    · funext i
      simp [castVec]
      field_simp
  obtain ⟨xs, hxs, _⟩ := hI N _ hmem
  have h0 : 0 < N := h1
  obtain ⟨y, ⟨hy0, hyeq⟩, hy⟩ := hxs ⟨0, h0⟩
  have e1 := congrFun hyeq 0
  have e2 := congrFun hy 0
  simp [castVec] at e1 e2
  -- y 0 = 1/N, xs = M * y 0
  have hy' : y 0 = 1 / (N : ℝ) := by field_simp; linarith
  rw [hy'] at e2
  have : ((xs ⟨0, h0⟩ 0 : ℤ) : ℝ) * N = M := by rw [← e2]; field_simp
  have : (xs ⟨0, h0⟩ 0 : ℤ) * N = M := by exact_mod_cast this
  have hz : (M : ℤ) = N * xs ⟨0, h0⟩ 0 := by linarith
  exact Int.natCast_dvd_natCast.mp ⟨_, hz⟩

end IDPDilation.P22Aux

open scoped Pointwise in
open FourBlockIP.FPT in
theorem solution (cls : MatrixClass) (M Δ : ℕ)
    (hcls : ∀ N : ℕ, 1 ≤ N → N ≤ Δ → (⟨1, 1, fun _ _ => (N : ℤ)⟩ : SizedMatrix) ∈ cls)
    (h : IDPAfterDilation cls M) : (Finset.Icc 1 Δ).lcm id ∣ M :=
  IDPDilation.P22Aux.lcm_dvd_dilation cls M Δ hcls h
