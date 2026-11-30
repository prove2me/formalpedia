-- Prove2me | solution 1 for Gleason.exists_descent_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:22.168802+00:00
-- url     : https://prove2.me/submissions/31e46ce9-fb1d-4120-8b48-93e971fd5f85

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Theorems.hex_2d.hex_d9.Thm_Gleason_mem_descent_of_equator
public import Theorems.hex_62.hex_58.Thm_Gleason_latitude_lift_lt_iff
public import Theorems.hex_17.hex_3b.Thm_Gleason_eq_lift_of_northern
public import Theorems.hex_06.hex_2a.Thm_Gleason_inner_tangent_tangent
public import Theorems.hex_42.hex_78.Thm_Gleason_norm_tangent
public import Theorems.hex_ff.hex_25.Thm_Gleason_inner_pole_tangent
public import Theorems.hex_83.hex_2c.Thm_Gleason_exists_tangent_eq
public import Theorems.hex_de.hex_91.Thm_Gleason_lift_tangent_mem_descent_iff
public import Theorems.hex_82.hex_ce.Thm_Gleason_descent_step_ray
public import Theorems.hex_e7.hex_35.Thm_Gleason_spiral_zero
public import Theorems.hex_df.hex_fd.Thm_Gleason_spiral_ne_zero
public import Theorems.hex_76.hex_ed.Thm_Gleason_spiral_end
public import Theorems.hex_8d.hex_10.Thm_Gleason_cos_arg_div_pos
public import Theorems.hex_64.hex_c1.Thm_Gleason_one_sub_le_cos_arg_div_pow
public import Theorems.hex_a9.hex_15.Thm_Gleason_spiral_chain_step
public import Theorems.hex_05.hex_17.Thm_Gleason_lift_tangent_mem
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_53.hex_65.Thm_Gleason_exists_unit_orthogonal
public import Theorems.hex_1b.hex_21.Thm_Gleason_orthonormal_cross
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason
namespace Gleason
theorem _root_.solution {p s t : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1)
    (hs : s ∈ northern p) (hsp : s ≠ p) (ht : t ∈ northern p) (htp : t ≠ p)
    (hl : latitude p t < latitude p s) :
    ∃ (n : ℕ) (c : ℕ → EuclideanSpace ℝ (Fin 3)), 1 ≤ n ∧ IsDescentChain p s t n c := by
  -- the frame of the tangent plane
  obtain ⟨e₁, he₁, hpe₁⟩ := exists_unit_orthogonal p
  set e₂ := cross p e₁ with he₂
  have he : Orthonormal ℝ ![p, e₁, e₂] := orthonormal_cross hp he₁ hpe₁
  -- `s` is the lift of a nonzero tangent vector with coordinate `z₀`
  have hps : 0 < ⟪p, s⟫_ℝ := by
    rcases eq_or_lt_of_le hs.2 with h | h
    · exfalso
      have : latitude p s = 0 := by rw [latitude, ← h]; ring
      rw [this] at hl
      exact absurd hl (not_lt.mpr (sq_nonneg _))
    · exact h
  obtain ⟨hvs, hsl⟩ := eq_lift_of_northern hp hs.1 hps
  obtain ⟨z₀, hz₀⟩ := exists_tangent_eq he hvs
  have hz₀0 : z₀ ≠ 0 := by
    rintro rfl
    apply hsp
    rw [hsl, ← hz₀]
    simp [tangent, lift, hp]
  have hx : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀0
  -- the spiral construction, shared by both cases: aim at the unit direction `u`
  have spiral_reach : ∀ u : ℂ, ‖u‖ = 1 → ∀ n : ℕ, 3 ≤ n →
      ∃ c : ℕ → EuclideanSpace ℝ (Fin 3), c 0 = s ∧
        c n = lift p (tangent e₁ e₂ (z₀ * (((Real.cos (Complex.arg u / n))⁻¹ : ℝ) : ℂ) ^ n * u))
        ∧ (∀ i, i ≤ n → c i ∈ northern p ∧ c i ≠ p) ∧
        ∀ i, i < n → c (i + 1) ∈ descent p (c i) := by
    intro u hu n hn
    have hcos := cos_arg_div_pos u hn
    refine ⟨fun k => lift p (tangent e₁ e₂ (spiral z₀ (Complex.arg u / n) k)), ?_, ?_, ?_, ?_⟩
    · simp only [spiral_zero]
      rw [hz₀, ← hsl]
    · show lift p (tangent e₁ e₂ (spiral z₀ (Complex.arg u / n) n)) = _
      rw [spiral_end hu (by omega)]
    · intro i _
      exact lift_tangent_mem he _ (spiral_ne_zero hz₀0 hcos i)
    · intro i _
      exact spiral_chain_step he hz₀0 hcos i
  rcases eq_or_lt_of_le ht.2 with hpt | hpt
  · -- `t` on the equator: aim the spiral at the direction perpendicular to `t`
    obtain ⟨τ, hτ⟩ := exists_tangent_eq he hpt.symm
    have hτ1 : ‖τ‖ = 1 := by rw [← norm_tangent he τ, hτ, ht.1]
    set u : ℂ := Complex.I * τ * (‖z₀‖ : ℂ) / z₀ with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_div, norm_mul, norm_mul, Complex.norm_I, hτ1, Complex.norm_real,
        Real.norm_eq_abs, abs_norm, one_mul, one_mul, div_self hx.ne']
    obtain ⟨c, hc0, hcn, hcmem, hcstep⟩ := spiral_reach u hu1 3 le_rfl
    refine ⟨4, fun k => if k ≤ 3 then c k else t, le_add_left le_rfl, ?_, ?_, ?_, ?_⟩
    · simpa using hc0
    · simp
    · intro i hi
      split_ifs with h
      · exact hcmem i h
      · exact ⟨ht, htp⟩
    · intro i hi
      rcases Nat.lt_or_ge i 3 with h3 | h3
      · rw [if_pos (by omega : i + 1 ≤ 3), if_pos h3.le]
        exact hcstep i h3
      · have hi3 : i = 3 := by omega
        rw [hi3, if_neg (by omega : ¬ (3 + 1 ≤ 3)), if_pos le_rfl, hcn]
        refine mem_descent_of_equator ⟨ht.1, hpt.symm⟩ ?_
        -- `⟪t, lift (tangent w)⟫ = 0` because `Re (τ · conj w) = 0` for `w ∝ i τ`
        rw [lift, inner_smul_right, inner_add_right, real_inner_comm p t, hpt.symm, ← hτ,
          inner_tangent_tangent he]
        have hw : (τ * conj (z₀ * (((Real.cos (Complex.arg u / ((3 : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ) ^ 3
            * u)).re = 0 := by
          have hz₀' : z₀ * (((Real.cos (Complex.arg u / ((3 : ℕ) : ℝ)))⁻¹ : ℝ) : ℂ) ^ 3 * u
              = (((Real.cos (Complex.arg u / ((3 : ℕ) : ℝ)))⁻¹ ^ 3 * ‖z₀‖ : ℝ) : ℂ)
                * (Complex.I * τ) := by
            rw [hu]
            field_simp
            push_cast
            ring
          simp only [hz₀', map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
            Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
          ring
        rw [hw]
        ring
  · -- `t` is the lift of a nonzero tangent vector with coordinate `ζ`, `‖z₀‖ < ‖ζ‖`
    obtain ⟨hvt, htl⟩ := eq_lift_of_northern hp ht.1 hpt
    obtain ⟨ζ, hζ⟩ := exists_tangent_eq he hvt
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      apply htp
      rw [htl, ← hζ]
      simp [tangent, lift, hp]
    have hy : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    have hxy : ‖z₀‖ < ‖ζ‖ := by
      rw [hsl, htl, ← hz₀, ← hζ, latitude_lift_lt_iff hp (inner_pole_tangent he z₀)
        (inner_pole_tangent he ζ), norm_tangent he, norm_tangent he] at hl
      exact hl
    -- the direction of `ζ` seen from `z₀`
    set u : ℂ := ζ * (‖z₀‖ : ℂ) / (z₀ * (‖ζ‖ : ℂ)) with hu
    have hu1 : ‖u‖ = 1 := by
      rw [hu, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_norm, abs_norm, mul_comm ‖z₀‖,
        div_self (mul_ne_zero hy.ne' hx.ne')]
    -- `n` large enough that the spiral stops short of `ζ`
    have hratio : ‖z₀‖ / ‖ζ‖ < 1 := (div_lt_one hy).mpr hxy
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (Real.pi ^ 2 / (2 * (1 - ‖z₀‖ / ‖ζ‖)))
    set n : ℕ := n₀ + 3 with hn
    have hn3 : 3 ≤ n := by omega
    have hnpos : (0 : ℝ) < n := by rw [hn]; positivity
    have hcos := cos_arg_div_pos u hn3
    have hpow : ‖z₀‖ / ‖ζ‖ ≤ Real.cos (Complex.arg u / n) ^ n := by
      refine le_trans ?_ (one_sub_le_cos_arg_div_pow u hn3)
      have h1 : Real.pi ^ 2 / (2 * (1 - ‖z₀‖ / ‖ζ‖)) ≤ n := by
        rw [hn]; push_cast; linarith
      rw [div_le_iff₀ (by linarith)] at h1
      rw [sub_nonneg.mpr hratio.le |> fun _ => le_sub_comm, div_le_iff₀ (by positivity)]
      nlinarith
    set ρ : ℝ := ‖z₀‖ / ‖ζ‖ * ((Real.cos (Complex.arg u / n))⁻¹) ^ n with hρ
    have hρ0 : 0 < ρ := by rw [hρ]; positivity
    have hρ1 : ρ ≤ 1 := by
      rw [hρ, inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos hcos n)]
      exact hpow
    -- the spiral ends at `ρ ζ`
    have hend : z₀ * (((Real.cos (Complex.arg u / n))⁻¹ : ℝ) : ℂ) ^ n * u = (ρ : ℂ) * ζ := by
      rw [hu, hρ]
      field_simp
      push_cast
      ring
    obtain ⟨c, hc0, hcn, hcmem, hcstep⟩ := spiral_reach u hu1 n hn3
    rw [hend] at hcn
    -- the two extra steps along the ray of `ζ`
    set z' : ℂ := (ρ : ℂ) * ζ * (1 + (Real.sqrt (1 / ρ - 1) : ℂ) * Complex.I) with hz'
    have hz'0 : z' ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by exact_mod_cast hρ0.ne') hζ0) ?_
      intro h
      have := congrArg Complex.re h
      simp at this
    obtain ⟨hstep1, hstep2⟩ := descent_step_ray ζ hρ0 hρ1
    have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    refine ⟨n + 2, fun k => if k ≤ n then c k else if k = n + 1 then lift p (tangent e₁ e₂ z')
      else t, by omega, ?_, ?_, ?_, ?_⟩
    · simp [hc0]
    · simp
    · intro i hi
      split_ifs with h1 h2
      · exact hcmem i h1
      · exact lift_tangent_mem he z' hz'0
      · exact ⟨ht, htp⟩
    · intro i hi
      rcases Nat.lt_or_ge i n with h1 | h1
      · rw [if_pos (by omega : i + 1 ≤ n), if_pos h1.le]
        exact hcstep i h1
      · rcases eq_or_lt_of_le h1 with h2 | h2
        · rw [← h2, if_neg (by omega : ¬ (n + 1 ≤ n)), if_pos rfl, if_pos le_rfl,
            hcn,
            lift_tangent_mem_descent_iff he (mul_ne_zero hρC hζ0)]
          exact hstep1
        · have h3 : i = n + 1 := by omega
          rw [h3, if_neg (by omega : ¬ (n + 1 + 1 ≤ n)),
            if_neg (by omega : n + 1 + 1 ≠ n + 1),
            if_neg (by omega : ¬ (n + 1 ≤ n)), if_pos rfl, htl, ← hζ,
            lift_tangent_mem_descent_iff he hz'0]
          exact hstep2
end Gleason
