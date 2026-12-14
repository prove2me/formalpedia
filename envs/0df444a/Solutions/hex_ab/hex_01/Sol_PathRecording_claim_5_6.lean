-- Prove2me | solution 1 for PathRecording.claim_5_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:22:43.648324+00:00
-- url     : https://prove2.me/submissions/f304512d-eaf2-4667-a17e-7b8964f40c6f

import Mathlib
import Definitions.hex_fb.hex_f5.Def_PathRecording_fourier
import Definitions.hex_0d.hex_b0.Def_PathRecording_pathOracle

set_option autoImplicit false

open PathRecording

open Matrix MeasureTheory

theorem solution {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    {N : ℕ} (ρ : UnitaryRep G N) (t : ℕ) (x : Fin N) (p : PathIdx N t) :
    oracle μ ρ (Pi.single x (thetaVec μ ρ t p)) =
      fun y => theta μ ρ (t + 1) (append t x y *ᵥ Pi.single p 1) := by
  funext y
  have h1 : oracle μ ρ (Pi.single x (thetaVec μ ρ t p)) y =
      entryLinf μ ρ y x • thetaVec μ ρ t p := by
    simp only [oracle]
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have h2 : theta μ ρ (t + 1) (append t x y *ᵥ Pi.single p 1) =
      thetaVec μ ρ (t + 1) (Fin.snoc (α := fun _ => Fin N) p.1 x,
        Fin.snoc (α := fun _ => Fin N) p.2 y) := by
    simp only [theta]
    rw [Finset.sum_eq_single (Fin.snoc (α := fun _ => Fin N) p.1 x,
        Fin.snoc (α := fun _ => Fin N) p.2 y)]
    · simp [append, Matrix.mulVec, dotProduct, Pi.single_apply]
    · intro b _ hb
      simp [append, Matrix.mulVec, dotProduct, Pi.single_apply, hb]
    · simp
  rw [h1, h2]
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (entryLinf μ ρ y x) (thetaVec μ ρ t p),
    ContinuousMap.coeFn_toLp (p := ⊤) (μ := μ) (𝕜 := ℂ)
      (⟨fun g => ρ.mat g y x, ρ.continuous_mat_apply y x⟩ : C(G, ℂ)),
    ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)
      (⟨fun g => tensorPow ρ t g p.2 p.1, by
        simp only [tensorPow, WildeQIT.Schumacher.tensorPow, Matrix.of_apply]
        exact continuous_finsetProd _ fun i _ => ρ.continuous_mat_apply (p.2 i) (p.1 i)⟩ : C(G, ℂ)),
    ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)
      (⟨fun g => tensorPow ρ (t + 1) g (Fin.snoc (α := fun _ => Fin N) p.2 y)
          (Fin.snoc (α := fun _ => Fin N) p.1 x), by
        simp only [tensorPow, WildeQIT.Schumacher.tensorPow, Matrix.of_apply]
        exact continuous_finsetProd _ fun i _ => ρ.continuous_mat_apply _ _⟩ : C(G, ℂ))]
    with g hA hB hC hD
  rw [hA, Pi.smul_apply', smul_eq_mul]
  simp only [entryLinf, thetaVec] at hB hC hD ⊢
  rw [hB, hC, hD]
  simp only [ContinuousMap.coe_mk, tensorPow, WildeQIT.Schumacher.tensorPow, Matrix.of_apply]
  rw [Fin.prod_univ_castSucc]
  simp [mul_comm]
