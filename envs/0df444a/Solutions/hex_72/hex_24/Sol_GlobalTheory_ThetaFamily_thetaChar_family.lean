-- Prove2me | solution 1 for GlobalTheory.ThetaFamily.thetaChar_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:45:24.757135+00:00
-- url     : https://prove2.me/submissions/5a61a113-27bd-4d31-a616-255a35218ebc

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFibreFrameOfMemClosure
import Definitions.hex_83.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFrameOfPreconnected
import Theorems.hex_06.hex_77.Thm_GlobalTheory_CanTh_differentiableOn_thetaChar
import Theorems.hex_be.hex_06.Thm_GlobalTheory_CanTh_differentiable_thetaChar
import Theorems.hex_57.hex_3b.Thm_GlobalTheory_CanTh_mem_thetaDomain
import Theorems.hex_33.hex_dd.Thm_GlobalTheory_CanTh_thetaChar_ne_zero
import Theorems.hex_2f.hex_df.Thm_GlobalTheory_ThetaFamily_differentiableOn_left_inverse
import Theorems.hex_8e.hex_86.Thm_GlobalTheory_ThetaFamily_frequently_ne_zero_of_entire
import Theorems.hex_ba.hex_c2.Thm_GlobalTheory_ThetaFamily_thetaChar_ne_zero
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.ThetaFamily
namespace GlobalTheory.ThetaFamily
theorem _root_.solution {g m : ℕ} {B : Set (Fin m → ℂ)} {p q : Fin g → (Fin m → ℂ) → (Fin g → ℂ)}
    {h τ : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ} (hp : ∀ k, DifferentiableOn ℂ (p k) B)
    (hq : ∀ k, DifferentiableOn ℂ (q k) B)
    (hh : ∀ b ∈ B, ((τ b).map Complex.im).PosDef ∧ ∀ k, (h b).mulVec (p k b) = Pi.single k 1 ∧
      (h b).mulVec (q k b) = (τ b).mulVec (Pi.single k 1))
    {c₁ c₂ : Fin g → ℂ} (h₁ : ∀ k, c₁ k = 0 ∨ c₁ k = 1 / 2) (h₂ : ∀ k, c₂ k = 0 ∨ c₂ k = 1 / 2) :
    DifferentiableOn ℂ (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => thetaChar (τ bz.1) c₁ c₂ ((h bz.1).mulVec bz.2))
      (B ×ˢ Set.univ) ∧ ∀ b ∈ B, ∀ z, ∃ᶠ w in nhds z, thetaChar (τ b) c₁ c₂ ((h b).mulVec w) ≠ 0 := by
  have re : ∀ {c : Fin g → ℂ}, (∀ k, c k = 0 ∨ c k = 1 / 2) → ∃ a : Fin g → ℝ, c = fun i => (a i : ℂ) := fun {c} hc =>
    ⟨fun i => (c i).re, funext fun i => by rcases hc i with e | e <;> simp [e]⟩
  obtain ⟨a₁, rfl⟩ := re h₁
  obtain ⟨a₂, rfl⟩ := re h₂
  have hinv : ∀ b ∈ B, h b * Matrix.of (fun i k => p k b i) = 1 := fun b hb => by
    ext i k
    have := congrFun ((hh b hb).2 k).1 i
    rw [Matrix.one_apply, ← Pi.single_apply k (1 : ℂ) i, ← this]
    rfl
  have dh : ∀ i j, DifferentiableOn ℂ (fun b => h b i j) B :=
    differentiableOn_left_inverse (fun i k => differentiableOn_pi.1 (hp k) i) hinv
  have dτ : ∀ i k, DifferentiableOn ℂ (fun b => τ b i k) B := fun i k => by
    refine (DifferentiableOn.fun_sum (u := Finset.univ) fun j _ =>
      (dh i j).mul (differentiableOn_pi.1 (hq k) j)).congr fun b hb => ?_
    have := congrFun ((hh b hb).2 k).2 i
    rw [Matrix.mulVec_single_one] at this
    exact this.symm
  have fst : ∀ {f : (Fin m → ℂ) → ℂ}, DifferentiableOn ℂ f B →
      DifferentiableOn ℂ (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => f bz.1) (B ×ˢ Set.univ) := fun hf =>
    hf.comp differentiableOn_fst fun _ h => h.1
  refine ⟨CanTh.differentiableOn_thetaChar (T := fun bz : (Fin m → ℂ) × (Fin g → ℂ) => τ bz.1)
    (Z := fun bz => (h bz.1).mulVec bz.2) (fun i k => fst (dτ i k)) (differentiableOn_pi.2 fun i => ?_)
    (fun w hw => CanTh.mem_thetaDomain (hh _ hw.1).1) a₁ a₂, fun b hb => ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableOn.fun_sum fun j _ => (fst (dh i j)).mul (by fun_prop)
  · have dl : Differentiable ℂ (fun w : Fin g → ℂ => (h b).mulVec w) :=
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (h b))).differentiable
    refine frequently_ne_zero_of_entire
      (θ := fun w => thetaChar (τ b) (fun i => (a₁ i : ℂ)) (fun i => (a₂ i : ℂ)) ((h b).mulVec w))
      ((CanTh.differentiable_thetaChar (CanTh.mem_thetaDomain (hh b hb).1) a₁ a₂).comp dl) fun h0 => ?_
    refine thetaChar_ne_zero (hh b hb).1 a₁ a₂ (funext fun w => ?_)
    have := congrFun h0 ((Matrix.of (fun i k => p k b i)).mulVec w)
    rwa [Matrix.mulVec_mulVec, hinv b hb, Matrix.one_mulVec] at this
end GlobalTheory.ThetaFamily
