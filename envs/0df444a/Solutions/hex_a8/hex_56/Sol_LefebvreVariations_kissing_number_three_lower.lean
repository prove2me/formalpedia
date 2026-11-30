-- Prove2me | solution 1 for LefebvreVariations.kissing_number_three_lower
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T15:47:23.316563+00:00
-- url     : https://prove2.me/submissions/a8c1386a-58bb-4b87-8b5e-2e78c8dfef97

import Definitions.hex_77.hex_0a.Def_KissingNumber


open KissingNumber
open scoped InnerProductSpace

/-- The 12 vectors `±e_i ± e_j` (`i < j`) of the `D₃` root system. -/
def kiss3Vec : Fin 12 → Fin 3 → ℤ :=
  ![![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0],
    ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1],
    ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]]

theorem kiss3Vec_sq (k : Fin 12) : ∑ i, kiss3Vec k i * kiss3Vec k i = 2 := by
  revert k; decide +kernel

theorem kiss3Vec_inner (k l : Fin 12) (h : k ≠ l) :
    ∑ i, kiss3Vec k i * kiss3Vec l i ≤ 1 := by
  revert k l; decide +kernel

theorem kiss3Vec_inj : Function.Injective kiss3Vec := by
  intro k l h
  by_contra hne
  have := kiss3Vec_inner k l hne
  rw [h, kiss3Vec_sq] at this
  omega

/-- The `D₃` vectors scaled to unit length. -/
noncomputable def kiss3Pt (k : Fin 12) : Ambient 3 :=
  WithLp.toLp 2 (fun i => (kiss3Vec k i : ℝ) / Real.sqrt 2)

theorem kiss3Pt_inner (k l : Fin 12) :
    ⟪kiss3Pt k, kiss3Pt l⟫_ℝ = ((∑ i, kiss3Vec k i * kiss3Vec l i : ℤ) : ℝ) / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [kiss3Pt, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Int.cast_sum,
    Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  rw [h2]; ring

theorem kiss3Pt_inj : Function.Injective kiss3Pt := by
  intro k l h
  apply kiss3Vec_inj
  funext i
  have := congrArg (fun x : Ambient 3 => x i) h
  simp only [kiss3Pt, PiLp.toLp_apply] at this
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  exact_mod_cast (div_left_inj' hs).mp this

/-- The cuboctahedral kissing configuration in dimension 3. -/
noncomputable def kiss3Config : KissingConfig 3 where
  points := Finset.univ.image kiss3Pt
  unit_norm := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    have h := kiss3Pt_inner k k
    rw [kiss3Vec_sq, real_inner_self_eq_norm_sq] at h
    have h1 : ‖kiss3Pt k‖ ^ 2 = 1 := by rw [h]; norm_num
    have h0 : 0 ≤ ‖kiss3Pt k‖ := norm_nonneg _
    nlinarith [h1, h0]
  inner_le := by
    intro x hx y hy hxy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hy
    have hkl : k ≠ l := fun h => hxy (h ▸ rfl)
    rw [kiss3Pt_inner]
    have := kiss3Vec_inner k l hkl
    have : ((∑ i, kiss3Vec k i * kiss3Vec l i : ℤ) : ℝ) ≤ 1 := by exact_mod_cast this
    linarith

theorem solution : (12 : ℕ∞) ≤ kissingNumber 3 := by
  have hc : kiss3Config.points.card = 12 := by
    simp [kiss3Config, Finset.card_image_of_injective _ kiss3Pt_inj]
  unfold kissingNumber
  exact le_iSup_of_le kiss3Config (by rw [hc]; rfl)
