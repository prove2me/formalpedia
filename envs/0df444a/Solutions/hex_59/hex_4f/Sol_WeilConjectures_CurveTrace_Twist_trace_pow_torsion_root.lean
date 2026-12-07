-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Twist.trace_pow_torsion_root
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T16:19:23.015142+00:00
-- url     : https://prove2.me/submissions/ef60d4b3-fd1a-4907-85b6-bc86a11226be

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
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Theorems.hex_cf.hex_36.Thm_AlgebraicCurve_Pic0_trace_pow_torsion_eq_of_pushforwardAlong
import Theorems.hex_b8.hex_eb.Thm_AlgebraicCurve_exists_isCurveOver_adjoin_range_eq_top_apply_algEquiv_eq_pow_of_pow_eq_one
import Theorems.hex_9a.hex_04.Thm_AlgebraicCurve_exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
import Theorems.hex_ce.hex_10.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_isSeparable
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

variable {k : Type} {K : Type*} {F₀ F : Type u} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
  [Field F₀] [Field F] [Algebra k F₀] [Algebra k K] [Algebra K F] [Algebra F₀ F] [Algebra k F]
  [IsScalarTower k F₀ F] [IsScalarTower k K F] [IsCurveOver k F₀] [IsCurveOver K F]
  (p : ℕ) [Fact p.Prime] [CharP F₀ p] [CharP k p] (m o : ℕ) (ho : 0 < o)
  (hcard : Fintype.card k = (p ^ m) ^ o) (hm : 0 < m)
  (γ : RingAut F₀) (hγo : γ ^ o = 1)
  (hγk : ∀ a : k, (γ (algebraMap k F₀ a)) ^ (p ^ m) = algebraMap k F₀ a)
  (hfg : ∃ s : Finset F₀, adjoin k (s : Set F₀) = ⊤)
  (hgen : adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
  (ψ : F →ₐ[K] F) (hψi : ψ.toRingHom.IsIntegral)
  (hψ : ∀ x : F₀, ψ (algebraMap F₀ F x) = algebraMap F₀ F ((γ x) ^ (p ^ m)))
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (μ : ℕ) (hμ : 0 < μ)
  (T : Pic0.torsion K F (ℓ ^ μ) →ₗ[ZMod (ℓ ^ μ)] Pic0.torsion K F (ℓ ^ μ))
  (hT : ∀ (D : Divisor.degZero (K := K) (F := F))
      (hD : Pic0.mk D ∈ Pic0.torsion K F (ℓ ^ μ)),
      ((T ⟨Pic0.mk D, hD⟩ : Pic0.torsion K F (ℓ ^ μ)) : Pic0 K F) =
        Pic0.mk ⟨Divisor.pushforwardAlong ψ hψi D, Divisor.pushforwardAlong_mem_degZero ψ hψi D.2⟩)

include ho hcard hm hγo hγk hfg hgen hψ hℓ hμ hT in
theorem _root_.solution (n : ℕ) (hn : 0 < n) :
    LinearMap.trace (ZMod (ℓ ^ μ)) (Pic0.torsion K F (ℓ ^ μ)) (T ^ n) =
      ((p ^ m : ℕ) : ZMod (ℓ ^ μ)) ^ n + 1 -
        (Nat.card (Function.fixedPoints (Place.restrictAlong ψ hψi)^[n]) : ZMod (ℓ ^ μ)) := by
  obtain ⟨E, hE, hEfin, hcardE, F₁, hF₁, hEF₁, hF₁F, hcurve, hfg₁, hgen₁, hψ₁⟩ :=
    WeilConjectures.CurveTrace.Twist.exists_root_descent p m o ho hcard hm γ hγo hγk hfg hgen ψ hψ
  letI := hE
  letI := hEfin
  letI := hF₁
  letI := hEF₁
  letI := hF₁F
  letI := hcurve
  have h := Pic0.trace_pow_torsion_eq_of_pushforwardAlong E K F₁ F hfg₁ hgen₁ ψ hψi hψ₁
    ℓ hℓ μ hμ T hT n hn
  rw [h, hcardE]

end WeilConjectures.CurveTrace.Twist

end

end
