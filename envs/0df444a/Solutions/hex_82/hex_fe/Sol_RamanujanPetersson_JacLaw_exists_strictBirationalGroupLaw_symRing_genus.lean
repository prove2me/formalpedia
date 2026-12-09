-- Prove2me | solution 1 for RamanujanPetersson.JacLaw.exists_strictBirationalGroupLaw_symRing_genus
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:54:26.074244+00:00
-- url     : https://prove2.me/submissions/8d1987ad-6c6c-490a-9f9c-23264288c174

import Mathlib
import Definitions.hex_45.hex_d2.Def_RPLib_F2_043

set_option autoImplicit false

open Polynomial CategoryTheory Limits AlgebraicGeometry

theorem solution
    (K : Type) [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
    (F : Type) [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
    [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
    [Algebra.IsSeparable (RatFunc K) F] :
    ∃ u0 : RamanujanPetersson.JacSym.SymRing K (FunctionField.ringOfIntegers K F)
        (RamanujanPetersson.RR.genusFK K F), u0 ≠ 0 ∧
      let X : Scheme.{0} := Spec (.of (Localization.Away u0))
      let sX : X ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away u0)))
      ∃ (Ω : (pullback sX sX).Opens) (m : Ω.toScheme ⟶ X) (Φ Ψ : Ω.toScheme ⟶ pullback sX sX),
        Φ ≫ pullback.fst sX sX = Ω.ι ≫ pullback.fst sX sX ∧ Φ ≫ pullback.snd sX sX = m ∧
        IsOpenImmersion Φ ∧
        Ψ ≫ pullback.fst sX sX = m ∧ Ψ ≫ pullback.snd sX sX = Ω.ι ≫ pullback.snd sX sX ∧
        IsOpenImmersion Ψ ∧
        (∀ a : X, IsClosed ({a} : Set X) →
          ∃ z ∈ Ω, IsClosed ({z} : Set (pullback sX sX : Scheme.{0})) ∧ pullback.fst sX sX z = a) ∧
        (∀ b : X, IsClosed ({b} : Set X) →
          ∃ z ∈ Ω, IsClosed ({z} : Set (pullback sX sX : Scheme.{0})) ∧ pullback.snd sX sX z = b) ∧
        (∀ z₁ z₂ z₃ z₄ : Ω, IsClosed {z₁.1} → IsClosed {z₂.1} → IsClosed {z₃.1} → IsClosed {z₄.1} →
          pullback.snd sX sX z₁.1 = pullback.fst sX sX z₂.1 →
          pullback.fst sX sX z₃.1 = m z₁ → pullback.snd sX sX z₃.1 = pullback.snd sX sX z₂.1 →
          pullback.fst sX sX z₄.1 = pullback.fst sX sX z₁.1 → pullback.snd sX sX z₄.1 = m z₂ →
          m z₃ = m z₄) := by
  refine ⟨(RamanujanPetersson.JacLaw.lawPre K F).u0, RamanujanPetersson.JacLaw.lawPre_u0_ne K F, ?_⟩
  intro X sX
  let C := RamanujanPetersson.JacLaw.lawChunk K F
  exact ⟨C.Ω, C.m, C.Φ, C.Ψ, C.Φ_fst, C.Φ_snd, C.isOpenImmersion_Φ, C.Ψ_fst, C.Ψ_snd, C.isOpenImmersion_Ψ,
    C.fib_left, C.fib_right, C.assoc⟩

