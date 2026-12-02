-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.tailQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:05:11.385387+00:00
-- url     : https://prove2.me/submissions/992657b5-f0d0-4dfc-b52d-514b3bc74561

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Theorems.hex_b2.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uQ_mem
import Theorems.hex_35.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uQ_eq_zero
import Theorems.hex_8f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uQ_sep
import Theorems.hex_0d.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uQ_dist
import Theorems.hex_cd.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_cutoff_pos
import Theorems.hex_70.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_pack_K


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)}
variable {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
include hI
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) (a : ℝ) (ha : 0 < a)
    (hcond : (dK (IR I) : ℝ) + 1 ≤ a * P.q * b0 (E := E) P.q P.R0) :
    Summable (fun c : {c : Qc X I // c ∉ ({0} : Finset (Qc X I))} =>
        Real.exp (-(a * P.q) * ‖uQ X I c‖ ^ 2)) ∧
      ∑' c : {c : Qc X I // c ∉ ({0} : Finset (Qc X I))}, Real.exp (-(a * P.q) * ‖uQ X I c‖ ^ 2) ≤
        2 * 3 ^ (dK (IR I)) * Real.exp (-(a * P.q * b0 (E := E) P.q P.R0)) := by
  classical
  obtain ⟨ρ, -, hρ⟩ := hI.rank
  have hdK : dK (IR I) = 2 * (PT.f E * ρ) := by
    show Module.finrank ℝ (IR I) = 2 * (PT.f E * ρ)
    rw [hρ]; ring
  have hb0 : 0 < b0 (E := E) P.q P.R0 := cutoff_pos P
  have haqb : 0 < a * P.q * b0 (E := E) P.q P.R0 := by
    have : (0 : ℝ) ≤ dK (IR I) := Nat.cast_nonneg _
    linarith
  have haq : 0 < a * (P.q : ℝ) := by
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith [haqb, hb0, hneg]
  obtain ⟨s, hs_def⟩ : ∃ s, s = Real.sqrt (a * P.q) := ⟨_, rfl⟩
  have hs : 0 < s := hs_def ▸ Real.sqrt_pos.2 haq
  have hs2 : s ^ 2 = a * P.q := by rw [hs_def]; exact Real.sq_sqrt haq.le
  obtain ⟨δ, hδ_def⟩ : ∃ δ, δ = Real.sqrt (b0 (E := E) P.q P.R0) := ⟨_, rfl⟩
  have hδ : 0 < δ := hδ_def ▸ Real.sqrt_pos.2 hb0
  have hδ2 : δ ^ 2 = b0 (E := E) P.q P.R0 := by rw [hδ_def]; exact Real.sq_sqrt hb0.le
  have h4s : 0 < 4 * s := by positivity
  have hr0pos : 0 < 4 * s * δ := by positivity
  have hnorm : ∀ c : {c : Qc X I // c ∉ ({0} : Finset (Qc X I))}, δ ≤ ‖uQ X I c.1‖ := by
    intro c
    have hc : c.1 ≠ 0 := by simpa using c.2
    rw [hδ_def, ← Real.sqrt_sq (norm_nonneg (uQ X I c.1))]
    exact Real.sqrt_le_sqrt (uQ_sep hI hc)
  have hinj : Function.Injective
      (fun c : {c : Qc X I // c ∉ ({0} : Finset (Qc X I))} => uQ X I c.1) := by
    intro c c' hcc
    apply Subtype.ext
    have h0 : uQ X I (c.1 - c'.1) = 0 := by rw [map_sub]; exact sub_eq_zero.2 hcc
    exact sub_eq_zero.1 (uQ_eq_zero h0)
  have key := hA {c : Qc X I // c ∉ ({0} : Finset (Qc X I))} (fun c => 4 * s * ‖uQ X I c.1‖)
    (PT.f E * ρ) (4 * s * δ) hr0pos
    (by
      have e1 : (4 * s * δ) ^ 2 = 16 * (a * P.q * b0 (E := E) P.q P.R0) := by
        rw [mul_pow, mul_pow, hs2, hδ2]; ring
      have e2 : (dK (IR I) : ℝ) = 2 * ((PT.f E * ρ : ℕ) : ℝ) := by rw [hdK]; push_cast; ring
      rw [e1]; rw [e2] at hcond; linarith)
    (fun c => mul_le_mul_of_nonneg_left (hnorm c) h4s.le)
    (by
      intro R hR S hS
      have hcard : (S.image fun c => uQ X I c.1).card = S.card := Finset.card_image_of_injective _ hinj
      have hpk := pack_K hP (IR I) (S.image fun c => uQ X I c.1)
        (by
          intro u hu
          obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hu
          exact uQ_mem c.1) δ (R / (4 * s)) hδ
        (by
          rw [le_div_iff₀ h4s]
          calc δ * (4 * s) = 4 * s * δ := by ring
            _ ≤ R := hR)
        (by
          intro u hu
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
          rw [le_div_iff₀ h4s]
          calc ‖uQ X I c.1‖ * (4 * s) = 4 * s * ‖uQ X I c.1‖ := by ring
            _ ≤ R := hS c hc)
        (by
          intro u hu v hv huv
          obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hu
          obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hv
          have hcc : c.1 ≠ c'.1 := fun e => huv (by simp only [e])
          rw [hδ_def]
          exact uQ_dist hI hcc)
      have e3 : 3 * (R / (4 * s)) / δ = 3 * R / (4 * s * δ) := by
        field_simp
      rw [e3, hdK, hcard] at hpk
      exact hpk)
  have hfun : (fun c : {c : Qc X I // c ∉ ({0} : Finset (Qc X I))} =>
      Real.exp (-(4 * s * ‖uQ X I c.1‖) ^ 2 / 16)) =
      fun c => Real.exp (-(a * P.q) * ‖uQ X I c.1‖ ^ 2) := by
    funext c
    congr 1
    rw [mul_pow, mul_pow, hs2]; ring
  have e9 : (9 : ℝ) ^ (PT.f E * ρ) = 3 ^ (dK (IR I)) := by rw [hdK, pow_mul (3 : ℝ) 2 (PT.f E * ρ)]; norm_num
  have er : -(4 * s * δ) ^ 2 / 16 = -(a * P.q * b0 (E := E) P.q P.R0) := by
    rw [mul_pow, mul_pow, hs2, hδ2]; ring
  rw [hfun, e9, er] at key
  exact key
end ReciprocityTheory.ChartRestriction.G.I2.Col
