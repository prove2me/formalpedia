-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.finite_fixedPlaces_mixed_root
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T16:19:22.775694+00:00
-- url     : https://prove2.me/submissions/c9ef077d-4ec2-45f7-b6a5-23f6945fade8

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_49.hex_05.Def_WeilConjectures_CurveTrace_TwistConstantCompositum
import Definitions.hex_3b.hex_c4.Def_WeilConjectures_CurveTrace_TwistConstantCompositumCurve
import Definitions.hex_60.hex_df.Def_WeilConjectures_CurveTrace_TwistFiniteConstantExtension
import Definitions.hex_2a.hex_9a.Def_WeilConjectures_CurveTrace_TwistRootModel
import Theorems.hex_cf.hex_36.Thm_AlgebraicCurve_Pic0_trace_pow_torsion_eq_of_pushforwardAlong
import Theorems.hex_b8.hex_eb.Thm_AlgebraicCurve_exists_isCurveOver_adjoin_range_eq_top_apply_algEquiv_eq_pow_of_pow_eq_one
import Theorems.hex_9a.hex_04.Thm_AlgebraicCurve_exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
import Theorems.hex_af.hex_36.Thm_AlgebraicCurve_finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors
import Theorems.hex_ce.hex_10.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_isSeparable
import Theorems.hex_4f.hex_0a.Thm_WeilConjectures_CurveTrace_Twist_constantCompositum_curve_and_fg
import Theorems.hex_3b.hex_72.Thm_WeilConjectures_CurveTrace_Twist_exists_root_descent
set_option autoImplicit false

section

noncomputable section

set_option autoImplicit false

open IntermediateField AlgebraicCurve

namespace WeilConjectures.CurveTrace.Twist

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {k : Type} {K : Type} {F₀ F : Type u} [Field k] [Finite k] [Field K] [IsAlgClosed K]
  [Field F₀] [Field F] [Algebra k F₀] [Algebra k K] [Algebra K F] [Algebra F₀ F] [Algebra k F]
  [IsScalarTower k F₀ F] [IsScalarTower k K F]
  (p : ℕ) [Fact p.Prime] [CharP k p] [CharP K p] [CharP F p] (e : ℕ) (he : Nat.card k = p ^ e)
  (o : ℕ) (ho : 0 < o) (r : ℕ) (hr : 0 < r)
  (θ : F₀ ≃ₐ[k] F₀) (hθo : θ ^ o = 1) (ψ : F →ₐ[K] F)
  (hψ : ∀ x : F₀, ψ (algebraMap F₀ F x) = (algebraMap F₀ F (θ x)) ^ (p ^ (e * r)))

local notation "𝔼" => WeilConjectures.CurveTrace.Twist.rootConstants (k := k) (K := K) p e he o r

local notation "ℂ₀" => WeilConjectures.CurveTrace.Twist.rootModel (k := k) (K := K) (F₀ := F₀) (F := F) p e he o r

local notation "𝕊" => WeilConjectures.CurveTrace.Twist.rootSub (k := k) (K := K) (F₀ := F₀) (F := F) p e he o r

theorem _root_.WeilConjectures.CurveTrace.Twist.rootAut_apply (y : ℂ₀) :
    WeilConjectures.CurveTrace.Twist.rootAut p e he o ho r hr θ hθo ψ hψ y = WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ y := rfl

theorem _root_.WeilConjectures.CurveTrace.Twist.rootAut_pow_apply (n : ℕ) (y : ℂ₀) :
    (WeilConjectures.CurveTrace.Twist.rootAut p e he o ho r hr θ hθo ψ hψ ^ n) y = (WeilConjectures.CurveTrace.Twist.rootHom p e he o ho r hr θ ψ hψ)^[n] y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [pow_succ, RingAut.mul_apply, ih, WeilConjectures.CurveTrace.Twist.rootAut_apply, Function.iterate_succ_apply]

theorem _root_.WeilConjectures.CurveTrace.Twist.rootAut_pow_eq_one : WeilConjectures.CurveTrace.Twist.rootAut p e he o ho r hr θ hθo ψ hψ ^ o = 1 := by
  ext y
  rw [WeilConjectures.CurveTrace.Twist.rootAut_pow_apply, WeilConjectures.CurveTrace.Twist.rootHom_iterate_eq_id p e he o ho r hr θ hθo ψ hψ y]
  rfl

theorem _root_.WeilConjectures.CurveTrace.Twist.rootAut_psi (y : ℂ₀) :
    ψ (algebraMap (ℂ₀) F y) =
      algebraMap (ℂ₀) F ((WeilConjectures.CurveTrace.Twist.rootAut p e he o ho r hr θ hθo ψ hψ y) ^ (p ^ (e * r))) := by
  rw [map_pow, WeilConjectures.CurveTrace.Twist.rootAut_apply]
  exact (WeilConjectures.CurveTrace.Twist.rootHom_spec p e he o ho r hr θ ψ hψ y).symm.trans (by rw [iterateFrobenius_def]; rfl)

theorem _root_.WeilConjectures.CurveTrace.Twist.rootAut_constants (a : 𝔼) :
    letI := WeilConjectures.CurveTrace.Twist.constantCompositumConstantsAlgebra (F₀ := F₀) (F := F) (𝔼)
    (WeilConjectures.CurveTrace.Twist.rootAut p e he o ho r hr θ hθo ψ hψ (algebraMap (𝔼) (ℂ₀) a)) ^ (p ^ (e * r)) =
      algebraMap (𝔼) (ℂ₀) a := by
  letI := WeilConjectures.CurveTrace.Twist.constantCompositumConstantsAlgebra (F₀ := F₀) (F := F) (𝔼)
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, WeilConjectures.CurveTrace.Twist.rootAut_apply, ← iterateFrobenius_def, WeilConjectures.CurveTrace.Twist.rootHom_spec]
  exact WeilConjectures.CurveTrace.Twist.psi_constants p e he o r ψ a

section Trace

variable [IsCurveOver k F₀] [IsCurveOver K F]
  (hfg : ∃ s : Finset F₀, adjoin k (s : Set F₀) = ⊤)
  (hgen : adjoin K (Set.range (algebraMap F₀ F)) = ⊤) (hψi : ψ.toRingHom.IsIntegral)
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (μ : ℕ) (hμ : 0 < μ)
  (T : Pic0.torsion K F (ℓ ^ μ) →ₗ[ZMod (ℓ ^ μ)] Pic0.torsion K F (ℓ ^ μ))
  (hT : ∀ (D : Divisor.degZero (K := K) (F := F))
      (hD : Pic0.mk D ∈ Pic0.torsion K F (ℓ ^ μ)),
      ((T ⟨Pic0.mk D, hD⟩ : Pic0.torsion K F (ℓ ^ μ)) : Pic0 K F) =
        Pic0.mk ⟨Divisor.pushforwardAlong ψ hψi D, Divisor.pushforwardAlong_mem_degZero ψ hψi D.2⟩)

include he ho hr hψ hθo hfg hgen in
theorem _root_.solution :
    (Function.fixedPoints (Place.restrictAlong ψ hψi)).Finite := by
  haveI := WeilConjectures.CurveTrace.Twist.finiteConstantExtension_finite K p e he (r * o) (Nat.mul_pos hr ho)
  letI : Fintype (𝔼) := Fintype.ofFinite _
  letI := WeilConjectures.CurveTrace.Twist.constantCompositumConstantsAlgebra (F₀ := F₀) (F := F) (𝔼)
  haveI : IsScalarTower (𝔼) (ℂ₀) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : CharP (ℂ₀) p := (algebraMap (ℂ₀) F).charP (algebraMap (ℂ₀) F).injective p
  haveI : CharP (𝔼) p := (algebraMap (𝔼) K).charP (algebraMap (𝔼) K).injective p
  obtain ⟨hcurve, hfgC⟩ := WeilConjectures.CurveTrace.Twist.constantCompositum_curve_and_fg (F₀ := F₀) (F := F) (𝔼) hfg
  haveI := hcurve
  have hcard : Fintype.card (𝔼) = (p ^ (e * r)) ^ o := by
    rw [Fintype.card_eq_nat_card, WeilConjectures.CurveTrace.Twist.finiteConstantExtension_card K p e he (r * o)
      (Nat.mul_pos hr ho), he, ← pow_mul, ← pow_mul, mul_assoc]
  have hm : 0 < e * r := Nat.mul_pos (WeilConjectures.CurveTrace.Twist.finiteField_card_exponent_pos p e he) hr
  have hgenC : adjoin K (Set.range (algebraMap (ℂ₀) F)) = ⊤ := by
    apply top_unique
    rw [← hgen]
    apply adjoin.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap F₀ (ℂ₀) x, rfl⟩
  obtain ⟨E, hE, hEfin, -, F₁, hF₁, hEF₁, hF₁F, hcurve₁, hfg₁, hgen₁, hψ₁⟩ :=
    WeilConjectures.CurveTrace.Twist.exists_root_descent (k := 𝔼) (F₀ := ℂ₀) p (e * r) o ho hcard hm
      (WeilConjectures.CurveTrace.Twist.rootAut p e he o ho r hr θ hθo ψ hψ) (WeilConjectures.CurveTrace.Twist.rootAut_pow_eq_one p e he o ho r hr θ hθo ψ hψ)
      (WeilConjectures.CurveTrace.Twist.rootAut_constants p e he o ho r hr θ hθo ψ hψ) hfgC hgenC ψ
      (WeilConjectures.CurveTrace.Twist.rootAut_psi p e he o ho r hr θ hθo ψ hψ)
  letI := hE
  letI := hEfin
  letI := hF₁
  letI := hEF₁
  letI := hF₁F
  letI := hcurve₁
  have h := (finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors E K F₁ F
    hfg₁ hgen₁ ψ hψi hψ₁ 1 one_pos).1
  simpa using h

end Trace

end WeilConjectures.CurveTrace.Twist

end

end
