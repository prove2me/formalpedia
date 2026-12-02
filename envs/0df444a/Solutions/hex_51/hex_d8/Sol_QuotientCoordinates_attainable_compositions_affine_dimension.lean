-- Prove2me | solution 1 for QuotientCoordinates.attainable_compositions_affine_dimension
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T14:59:28.628074+00:00
-- url     : https://prove2.me/submissions/b8099cbe-86b4-4365-a689-cd55e6cf60f9

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
open LinearMap

theorem solution :
  ∀ (K U : Type) [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (k n : ℕ) (B : Submodule K U) (V : (Fin k → K) →ₗ[K] U)
    (A : (Fin n → K) →ₗ[K] U), Function.Injective (B.mkQ.comp V) →
    let W := B ⊔ LinearMap.range V
    let r := Module.finrank K (LinearMap.range (W.mkQ.comp A))
    ∃ (L₀ : U →ₗ[K] (Fin k → K)) (D : Submodule K ((Fin n → K) →ₗ[K] (Fin k → K))),
      B ≤ LinearMap.ker L₀ ∧ L₀.comp V = LinearMap.id ∧ Module.finrank K D = k*r ∧
      ∀ M : (Fin n → K) →ₗ[K] (Fin k → K),
        (∃ L : U →ₗ[K] (Fin k → K), B ≤ LinearMap.ker L ∧ L.comp V = LinearMap.id ∧ L.comp A = M) ↔
        M-L₀.comp A ∈ D := by
  intro K U _ _ _ _ k n B V A hinj
  classical
  let Y := Fin k → K
  let W := B ⊔ LinearMap.range V
  let P := W.mkQ.comp A
  let H := LinearMap.range P
  obtain ⟨g,hg⟩ := (B.mkQ.comp V).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let L₀ := g.comp B.mkQ
  have h₀ : B ≤ LinearMap.ker L₀ := by
    intro x hx; change g (B.mkQ x) = 0
    have h : B.mkQ x = 0 := by simpa only [← LinearMap.mem_ker,Submodule.ker_mkQ] using hx
    rw [h,map_zero]
  have id₀ : L₀.comp V = LinearMap.id := hg
  let J : (H →ₗ[K] Y) →ₗ[K] ((Fin n → K) →ₗ[K] Y) :=
    { toFun := fun f => f.comp P.rangeRestrict
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective J := by
    intro f g he; apply LinearMap.ext; intro x
    obtain ⟨t,rfl⟩ := P.surjective_rangeRestrict x
    exact DFunLike.congr_fun he t
  have dim : Module.finrank K (LinearMap.range J) = k * Module.finrank K H := by
    rw [LinearMap.finrank_range_of_inj inj, Module.finrank_linearMap]
    simp [Y, Nat.mul_comm]
  refine ⟨L₀,LinearMap.range J,h₀,id₀,dim,?_⟩
  intro M
  constructor
  · rintro ⟨L,hL,hv,rfl⟩
    let T := L-L₀
    have kills : W ≤ LinearMap.ker T := by
      apply sup_le
      · intro x hx; change L x - L₀ x = 0
        exact sub_eq_zero.mpr ((hL hx : L x = 0).trans (h₀ hx : L₀ x = 0).symm)
      · rintro x ⟨v,rfl⟩;change L (V v) - L₀ (V v) = 0
        exact sub_eq_zero.mpr (DFunLike.congr_fun (hv.trans id₀.symm) v)
    refine ⟨(W.liftQ T kills).comp H.subtype,?_⟩
    ext v i; rfl
  · rintro ⟨q,hq⟩
    obtain ⟨s,hs⟩ := H.subtype.exists_leftInverse_of_injective H.ker_subtype
    let T := (q.comp s).comp W.mkQ
    have zeroW (x : U) (hx : x ∈ W) : T x = 0 := by
      change q (s (W.mkQ x)) = 0
      have z : W.mkQ x = 0 := by simpa only [← LinearMap.mem_ker,Submodule.ker_mkQ] using hx
      simp [z]
    refine ⟨L₀+T,?_,?_,?_⟩
    · intro x hx;change L₀ x + T x = 0
      rw [show L₀ x = 0 from h₀ hx,zeroW _ (show x ∈ W from (le_sup_left : B ≤ W) hx),add_zero]
    · apply LinearMap.ext; intro v
      change L₀ (V v) + T (V v) = v
      rw [show L₀ (V v) = v from DFunLike.congr_fun id₀ v,zeroW _ ((le_sup_right : LinearMap.range V ≤ W) ⟨v,rfl⟩),add_zero]
    · apply LinearMap.ext; intro v
      have z : s (P v) = P.rangeRestrict v := DFunLike.congr_fun hs (P.rangeRestrict v)
      have j : q (P.rangeRestrict v) = M v - L₀ (A v) := DFunLike.congr_fun hq v
      change L₀ (A v) + q (s (P v)) = M v
      rw [z,j,add_sub_cancel]
