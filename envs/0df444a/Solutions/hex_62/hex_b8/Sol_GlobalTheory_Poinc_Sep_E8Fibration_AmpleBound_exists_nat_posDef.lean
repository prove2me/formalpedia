-- Prove2me | solution 1 for GlobalTheory.Poinc.Sep.E8Fibration.AmpleBound.exists_nat_posDef
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:35:02.431482+00:00
-- url     : https://prove2.me/submissions/3021c0a8-4bd9-494b-bfe3-5e0b47322b91

import Mathlib
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsE8WeightedBundle
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_64.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsArBaseAway
import Definitions.hex_ec.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPolAVHypSRetract
import Definitions.hex_66.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSharpPowOf
import Definitions.hex_d3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDef
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8ActionRelativelyAmple
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.E8Fibration GlobalTheory.Poinc.Sep.E8Fibration.AmpleBound
open Matrix
theorem _root_.solution {n : ℕ} (E A : Matrix (Fin n) (Fin n) ℝ) (hE : E.PosDef) (hA : A.IsHermitian) :
    ∃ κ₀ : ℕ, ∀ κ : ℕ, κ₀ ≤ κ → ((κ : ℝ) • E - A).PosDef := by
  have hq : Continuous fun x : Fin n → ℝ => x ⬝ᵥ (E *ᵥ x) := by
    simp only [dotProduct, mulVec]; fun_prop
  have ha : Continuous fun x : Fin n → ℝ => x ⬝ᵥ (A *ᵥ x) := by
    simp only [dotProduct, mulVec]; fun_prop
  have hEpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (E *ᵥ x) := fun x hx => by
    simpa using (posDef_iff_dotProduct_mulVec.1 hE).2 hx
  have hscale : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (y : Fin n → ℝ),
      (t • y) ⬝ᵥ (M *ᵥ (t • y)) = t ^ 2 * (y ⬝ᵥ (M *ᵥ y)) := by
    intros; simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  have herm : ∀ κ : ℕ, ((κ : ℝ) • E - A).IsHermitian := fun κ => by
    unfold IsHermitian; rw [conjTranspose_sub, conjTranspose_smul, hE.1.eq, hA.eq, star_trivial]
  have hK : IsCompact (Metric.sphere (0 : Fin n → ℝ) 1) := isCompact_sphere 0 1
  obtain ⟨Mb, hMb⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have hsph : ∀ x : Fin n → ℝ, x ≠ 0 → ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    intro x hx
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    simp [norm_smul, hxn.ne']
  rcases (Metric.sphere (0 : Fin n → ℝ) 1).eq_empty_or_nonempty with hemp | hne
  · refine ⟨0, fun κ _ => ?_⟩
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨herm κ, fun x hx => ?_⟩
    exfalso
    have := hsph x hx
    rw [hemp] at this; exact this
  · obtain ⟨y0, hy0, hmin⟩ := hK.exists_isMinOn hne hq.continuousOn
    have hy00 : y0 ≠ 0 := by rintro rfl; simp at hy0
    have hc : 0 < y0 ⬝ᵥ (E *ᵥ y0) := hEpos y0 hy00
    refine ⟨⌈Mb / (y0 ⬝ᵥ (E *ᵥ y0))⌉₊ + 1, fun κ hκ => ?_⟩
    have hκc : Mb < κ * (y0 ⬝ᵥ (E *ᵥ y0)) := by
      have h1 : Mb / (y0 ⬝ᵥ (E *ᵥ y0)) < κ := by
        have := Nat.le_ceil (Mb / (y0 ⬝ᵥ (E *ᵥ y0)))
        have h2 : ((⌈Mb / (y0 ⬝ᵥ (E *ᵥ y0))⌉₊ + 1 : ℕ) : ℝ) ≤ κ := by exact_mod_cast hκ
        push_cast at h2; linarith
      rwa [div_lt_iff₀ hc] at h1
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨herm κ, fun x hx => ?_⟩
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hy := hsph x hx
    have hxy : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    have e1 : star x ⬝ᵥ (((κ : ℝ) • E - A) *ᵥ x) =
        ‖x‖ ^ 2 * ((κ : ℝ) * ((‖x‖⁻¹ • x) ⬝ᵥ (E *ᵥ (‖x‖⁻¹ • x))) - (‖x‖⁻¹ • x) ⬝ᵥ (A *ᵥ (‖x‖⁻¹ • x))) := by
      rw [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul]
      conv_lhs => rw [hxy]
      rw [hscale E ‖x‖ (‖x‖⁻¹ • x), hscale A ‖x‖ (‖x‖⁻¹ • x), smul_eq_mul]; ring
    have hqy : y0 ⬝ᵥ (E *ᵥ y0) ≤ (‖x‖⁻¹ • x) ⬝ᵥ (E *ᵥ (‖x‖⁻¹ • x)) := hmin hy
    have hay : (‖x‖⁻¹ • x) ⬝ᵥ (A *ᵥ (‖x‖⁻¹ • x)) ≤ Mb :=
      le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hMb _ hy)
    rw [e1]
    apply mul_pos (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hqy (Nat.cast_nonneg (α := ℝ) κ)]
