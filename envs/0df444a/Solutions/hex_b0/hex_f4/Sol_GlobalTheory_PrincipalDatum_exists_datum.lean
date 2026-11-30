-- Prove2me | solution 1 for GlobalTheory.PrincipalDatum.exists_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:50:09.624244+00:00
-- url     : https://prove2.me/submissions/0ebd23a5-5651-4bb6-9683-cb6027c50c74

import Mathlib
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ReEqZeroAndImSq
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Theorems.hex_8b.hex_a5.Thm_P2M_GlobalTheory_PrincipalDatum_coe_mul__1fb7937f46d1
import Theorems.hex_e9.hex_c8.Thm_GlobalTheory_PrincipalDatum_exists_clear
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_bb.hex_76.Thm_GlobalTheory_PrincipalDatum_principal_root_re_zero_im_sq
import Theorems.hex_0d.hex_04.Thm_GlobalTheory_PrincipalDatum_exists_complexStructure
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_37.hex_31.Thm_GlobalTheory_HostModel_trForm_pos
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_b3.hex_f1.Thm_P2M_GlobalTheory_HostModel_trForm_apply__9487e7fac180
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PrincipalDatum
open GlobalTheory.HostModel
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
namespace GlobalTheory.PrincipalDatum
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (𝔞 : Submodule (𝓞 E) E), 𝔞.FG → 𝔞 ≠ ⊥ → (∀ y : E, y ∈ 𝔞 ↔ ∀ x ∈ 𝔞, ∃ n : ℤ, Algebra.trace ℚ E (x * IsCMField.complexConj E y / (H.rt : E)) = n) → ∃ (D : Datum H) (e : D.La ≃ₗ[𝓞 E] 𝔞), D.p = 1 ∧ D.q = 0 ∧ ∀ x y, ((D.EF x y : ℚ) : ℝ) * H.rt0.im = ((Algebra.trace ℚ E ((e x : E) * IsCMField.complexConj E (e y : E) / (H.rt : E)) : ℚ) : ℝ) * √(H.d) := by
  intro E _ _ _ H 𝔞 hfg hne hdual
  obtain ⟨hre, him⟩ := principal_root_re_zero_im_sq H
  obtain ⟨N, hN, ψ, hψ⟩ := exists_clear 𝔞 hfg
  have hNE : (N : E) ≠ 0 := by exact_mod_cast hN
  have hinj : Function.Injective ψ := fun x y h => by
    apply Subtype.ext
    apply mul_left_cancel₀ hNE
    rw [← hψ, ← hψ, h]
  have hrt : (H.rt : E) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 (rt_ne_zero H)
  have hcrt : IsCMField.complexConj E (H.rt : E) = -(H.rt : E) := by
    rw [← H.bar_eq, bar_rt]; rfl
  obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℤ, ε * ε = 1 ∧ (ε : ℝ) * H.rt0.im = √(H.d) := by
    rw [← him, Real.sqrt_sq_eq_abs]
    rcases abs_cases H.rt0.im with h | h
    · exact ⟨1, rfl, by simp [h.1]⟩
    · exact ⟨-1, rfl, by simp [h.1]⟩
  have hεq : (ε : ℚ) * ε = 1 := by exact_mod_cast hε
  choose f hf using fun x y : 𝔞 => (hdual y).1 y.2 x x.2
  have key : ∀ x y : 𝔞, ((ε * f x y : ℤ) : ℚ) =
      ε * Algebra.trace ℚ E ((x : E) * IsCMField.complexConj E (y : E) / (H.rt : E)) := fun x y => by
    rw [hf, Int.cast_mul]
  let EF : LinearMap.BilinForm ℤ 𝔞 := LinearMap.mk₂ ℤ (fun x y => ε * f x y)
    (fun x x' y => by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_add, key, key, key, Submodule.coe_add, add_mul, add_div, map_add, mul_add])
    (fun c x y => by
      apply Int.cast_injective (α := ℚ)
      rw [smul_eq_mul, Int.cast_mul c, key, key, mul_left_comm (c : ℚ), ← zsmul_eq_mul _ c, ← map_zsmul]
      simp [_root_.mul_assoc, mul_div_assoc])
    (fun x y y' => by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_add, key, key, key, Submodule.coe_add, map_add, mul_add, add_div, map_add, mul_add])
    (fun c x y => by
      apply Int.cast_injective (α := ℚ)
      rw [smul_eq_mul, Int.cast_mul c, key, key, mul_left_comm (c : ℚ), ← zsmul_eq_mul _ c, ← map_zsmul]
      simp [mul_left_comm, mul_div_assoc])
  have hEF : ∀ x y : 𝔞, (EF x y : ℚ) =
      ε * Algebra.trace ℚ E ((x : E) * IsCMField.complexConj E (y : E) / (H.rt : E)) := key
  have hconj : ∀ z : E, Algebra.trace ℚ E (IsCMField.complexConj E z) = Algebra.trace ℚ E z := fun z =>
    Algebra.trace_eq_of_algEquiv ((IsCMField.complexConj E).restrictScalars ℚ) z
  have hskew : ∀ x y, EF x y = -EF y x := fun x y => by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg, hEF, hEF, ← hconj, map_div₀, map_mul, IsCMField.complexConj_apply_apply, hcrt, div_neg,
      map_neg, mul_neg, _root_.mul_comm (y : E)]
  have hadj : ∀ (a : 𝓞 E) x y, EF (a • x) y = EF x (H.bar a • y) := fun a x y => by
    apply Int.cast_injective (α := ℚ)
    rw [hEF, hEF, Submodule.coe_smul, Submodule.coe_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
      ← RingOfIntegers.coe_eq_algebraMap, ← RingOfIntegers.coe_eq_algebraMap, H.bar_eq,
      IsCMField.complexConj_apply_apply, mul_left_comm (x : E), _root_.mul_assoc]
  have htr : ∀ x y, ε * N ^ 2 * EF (H.rt • x) y = trForm H (ψ x) (ψ y) := fun x y => by
    apply Int.cast_injective (α := ℚ)
    rw [trForm_apply', Algebra.coe_trace_int, Int.cast_mul, hEF, coe_mul', H.bar_eq, hψ, hψ,
      Submodule.coe_smul, Algebra.smul_def, ← RingOfIntegers.coe_eq_algebraMap, map_mul (IsCMField.complexConj E), map_intCast,
      show (N : E) * x * (N * IsCMField.complexConj E y) =
        (N ^ 2 : ℤ) • ((H.rt : E) * x * IsCMField.complexConj E y / H.rt) by
          rw [zsmul_eq_mul]; push_cast; field_simp, map_zsmul, zsmul_eq_mul]
    push_cast
    linear_combination (N : ℚ) ^ 2 *
      Algebra.trace ℚ E ((H.rt : E) * x * IsCMField.complexConj E y / H.rt) * hεq
  have hbij : Function.Bijective EF := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      by_contra h
      have h1 := trForm_pos H ((map_ne_zero_iff _ hinj).2 h)
      rw [← htr, hadj, hx] at h1
      simp at h1
    · intro φ
      obtain ⟨g, hg⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom
        𝔞.subtype.toAddMonoidHom 𝔞.subtype_injective ((Int.castAddHom ℚ).comp φ.toAddMonoidHom)
      have hg' : ∀ x : 𝔞, g x = φ x := fun x => DFunLike.congr_fun hg x
      obtain ⟨z, hz⟩ := ((Algebra.traceForm ℚ E).toDual (traceForm_nondegenerate ℚ E)).surjective
        g.toRatLinearMap
      have hz' : ∀ x : E, Algebra.trace ℚ E (x * IsCMField.complexConj E (IsCMField.complexConj E (z * H.rt)) /
          (H.rt : E)) = g x := fun x => by
        have := LinearMap.congr_fun hz x
        rw [IsCMField.complexConj_apply_apply, ← _root_.mul_assoc, mul_div_cancel_right₀ _ hrt, _root_.mul_comm]
        exact this
      let y : 𝔞 := ⟨_, (hdual _).2 fun x hx => ⟨φ ⟨x, hx⟩, (hz' x).trans (hg' ⟨x, hx⟩)⟩⟩
      refine ⟨-(ε • y), LinearMap.ext fun x => ?_⟩
      rw [hskew, map_neg, neg_neg, map_zsmul]
      apply Int.cast_injective (α := ℚ)
      rw [smul_eq_mul, Int.cast_mul, hEF, hz', hg', ← _root_.mul_assoc, hεq, _root_.one_mul]
  haveI : Module.Finite (𝓞 E) 𝔞 := Module.Finite.iff_fg.2 hfg
  haveI : Module.Finite ℤ 𝔞 := Module.Finite.of_injective (ψ.restrictScalars ℤ) hinj
  haveI := Module.finitePresentation_of_finite (𝓞 E) 𝔞
  have hr : Module.finrank ℤ 𝔞 = Module.finrank ℤ (𝓞 E) := by
    obtain ⟨x₀, hx₀, h0⟩ := (Submodule.ne_bot_iff _).1 hne
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := ψ.restrictScalars ℤ) hinj)
      (LinearMap.finrank_le_finrank_of_injective
        (f := (LinearMap.toSpanSingleton (𝓞 E) 𝔞 ⟨x₀, hx₀⟩).restrictScalars ℤ) ?_)
    exact smul_left_injective (𝓞 E) (m := (⟨x₀, hx₀⟩ : 𝔞)) (by simpa using h0)
  have hd : (0 : ℝ) < √(H.d) := Real.sqrt_pos.2 (by exact_mod_cast H.d_prime.pos)
  refine ⟨{ La := 𝔞, fin := inferInstance, proj := Module.Flat.projective_of_finitePresentation, EF := EF,
            alt := fun x => by have := hskew x x; omega,
            unimod := hbij, adj := hadj, p := 1, q := 0,
            rank := by rw [finrank_eq_of_injective ψ hinj hr, Module.finrank_self],
            dom := exists_complexStructure H ψ hinj hr EF hadj (ε * N ^ 2) ?_ htr },
    LinearEquiv.refl _ _, rfl, rfl, fun x y => ?_⟩
  · push_cast
    rw [mul_right_comm, hεs]
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    positivity
  · change ((EF x y : ℚ) : ℝ) * _ = ((Algebra.trace ℚ E (((x : 𝔞) : E) * IsCMField.complexConj E ((y : 𝔞) : E) /
      (H.rt : E)) : ℚ) : ℝ) * _
    have h := hεs.symm
    rw [hEF, h]
    push_cast
    ring
end GlobalTheory.PrincipalDatum
