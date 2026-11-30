-- Prove2me | solution 2 for GlobalTheory.LatticeDescent.mem_of_map_mem_span_integralClosure
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:25:18.592697+00:00
-- url     : https://prove2.me/submissions/f8717d05-7ce6-409e-9b97-f0ac41fdf781

import Definitions.hex_6c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfMapMemSpanIntegralClosure
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped nonZeroDivisors
open GlobalTheory
open GlobalTheory.LatticeDescent
theorem _root_.solution :
    ∀ (A K L : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
      [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] (n : ℕ)
      (P : Submodule A (Fin n → K)), Module.Finite A P → Module.Projective A P →
      Submodule.span K (P : Set (Fin n → K)) = ⊤ → ∀ v : Fin n → K,
      (fun i => algebraMap K L (v i)) ∈ Submodule.span (integralClosure A L)
        ((fun (w : Fin n → K) (i : Fin n) => algebraMap K L (w i)) '' (P : Set (Fin n → K))) →
      v ∈ P  := by
  intro A K L _ _ _ _ _ _ _ _ _ _ n P hfin hproj hspan v hv
  classical
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' A P
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let g : Fin m → (P →ₗ[A] A) := fun i => (LinearMap.proj i) ∘ₗ s
  let e : Fin m → P := fun i => π (Pi.single i 1)
  have dual : ∀ w : P, w = ∑ i, g i w • e i := by
    intro w
    have : π (s w) = w := LinearMap.congr_fun hs w
    conv_lhs => rw [← this, pi_eq_sum_univ' (s w), map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul π _ _
  have hli := exists_linearIndependent K (P : Set (Fin n → K))
  obtain ⟨b, hbP, hbspan, hbli⟩ := hli
  have hbtop : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → (Fin n → K))) := by
    rw [Subtype.range_coe, hbspan, hspan]
  let B : Module.Basis b K (Fin n → K) := Module.Basis.mk hbli hbtop
  haveI : Fintype b := FiniteDimensional.fintypeBasisIndex B
  have hB : ∀ j, B j = (j : Fin n → K) := fun j => Module.Basis.mk_apply _ _ _
  let bp : b → P := fun j => ⟨j.1, hbP j.2⟩
  let f : Fin m → ((Fin n → K) →ₗ[K] K) := fun i => B.constr K fun j => algebraMap A K (g i (bp j))
  have fP : ∀ i (w : P), f i w = algebraMap A K (g i w) := by
    intro i w
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) (fun j => B.repr (w : Fin n → K) j)
    choose c hc using hd
    have hd0 : (algebraMap A K d.1) ≠ 0 := by
      intro h
      exact nonZeroDivisors.coe_ne_zero d ((IsFractionRing.injective A K) (by rw [h, map_zero]))
    have key : d.1 • w = ∑ j, c j • bp j := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_sum]
      conv_lhs => rw [← B.sum_repr (w : Fin n → K), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul, hB, ← smul_assoc, ← hc j, algebraMap_smul]
    have h1 : f i ((d.1 • w : P) : Fin n → K) = algebraMap A K (g i (d.1 • w)) := by
      rw [key, Submodule.coe_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul, ← algebraMap_smul K (c j), map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul]
      congr 1
      have : (bp j : Fin n → K) = B j := (hB j).symm
      rw [this]
      exact B.constr_basis K _ j
    rw [Submodule.coe_smul, ← algebraMap_smul K d.1, map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_mul] at h1
    exact mul_left_cancel₀ hd0 h1
  have vdec : ∀ x : Fin n → K, x = ∑ i, f i x • (e i : Fin n → K) := by
    have : (LinearMap.id : (Fin n → K) →ₗ[K] (Fin n → K)) = ∑ i, (f i).smulRight (e i : Fin n → K) := by
      refine LinearMap.ext_on hspan fun w hw => ?_
      rw [LinearMap.id_apply, LinearMap.sum_apply]
      have := congrArg (fun z : P => (z : Fin n → K)) (dual ⟨w, hw⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      conv_lhs => rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smulRight_apply, fP i ⟨w, hw⟩, algebraMap_smul]
    intro x
    have := LinearMap.congr_fun this x
    rw [LinearMap.id_apply, LinearMap.sum_apply] at this
    exact this
  have fv : ∀ i, ∃ a : A, algebraMap A K a = f i v := by
    intro i
    let φ : (Fin n → L) →ₗ[L] L := ∑ j, (LinearMap.proj j).smulRight (algebraMap K L (f i (Pi.single j 1)))
    have hφ : ∀ x : Fin n → K, φ (fun k => algebraMap K L (x k)) = algebraMap K L (f i x) := by
      intro x
      conv_rhs => rw [pi_eq_sum_univ' x, map_sum, map_sum]
      simp only [φ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, map_mul]
    have hmem : ∀ y ∈ Submodule.span (integralClosure A L)
        ((fun (w : Fin n → K) (i : Fin n) => algebraMap K L (w i)) '' (P : Set (Fin n → K))), φ y ∈ integralClosure A L := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, hw, rfl⟩ := hy
        rw [hφ, fP i ⟨w, hw⟩, ← IsScalarTower.algebraMap_apply]
        exact Subalgebra.algebraMap_mem _ _
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c y _ hy =>
        have : c • y = (c : L) • y := rfl
        rw [this, map_smul, smul_eq_mul]; exact mul_mem c.2 hy
    have h1 : IsIntegral A (algebraMap K L (f i v)) := by
      rw [← hφ]; exact hmem _ hv
    have h2 : IsIntegral A (f i v) := by
      have := (isIntegral_algebraMap_iff (R := A) (A := K) (B := L) (algebraMap K L).injective).mp h1
      exact this
    exact IsIntegrallyClosed.isIntegral_iff.mp h2
  choose a ha using fv
  have : v = ∑ i, a i • (e i : Fin n → K) := by
    conv_lhs => rw [vdec v]
    exact Finset.sum_congr rfl fun i _ => by rw [← ha, algebraMap_smul]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => P.smul_mem _ (e i).2
