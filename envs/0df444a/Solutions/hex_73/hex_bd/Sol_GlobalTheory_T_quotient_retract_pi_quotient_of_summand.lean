-- Prove2me | solution 1 for GlobalTheory.T.quotient_retract_pi_quotient_of_summand
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:31:25.792218+00:00
-- url     : https://prove2.me/submissions/05586ec8-6a09-403a-83a1-47595f57bb17

import Mathlib.RingTheory.LocalRing.Module
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u
noncomputable section

theorem solution : ∀ {C : Type} [CommRing C] [IsLocalRing C] (I : Ideal C)
    {H : Type u} [AddCommGroup H] [Module C H] [Module.Finite C H] [Module.Projective C H]
    (F : Submodule C H), I • ⊤ ≤ F →
    (∃ E' M : Submodule C H, IsCompl E' M ∧ E' ⊔ I • ⊤ = F) →
    ∃ (m : ℕ) (s : (H ⧸ F) →ₗ[C] (Fin m → C ⧸ I))
      (r : (Fin m → C ⧸ I) →ₗ[C] (H ⧸ F)), r ∘ₗ s = LinearMap.id := by
  intro C _ _ I H _ _ _ _ F hIF hF
  classical
  obtain ⟨E, M, hc, hEF⟩ := hF
  letI : Module.Free C H := Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis C H
  let P : H →ₗ[C] H := M.projection E hc.symm
  let s₀ : H →ₗ[C] (Fin (Module.finrank C H) → C ⧸ I) :=
    LinearMap.pi fun i => I.mkQ.comp ((b.coord i).comp P)
  have hs : F ≤ LinearMap.ker s₀ := by
    rw [← hEF, sup_le_iff]
    constructor
    · intro x hx
      apply funext
      intro i
      change I.mkQ (b.coord i (P x)) = 0
      have hp : P x = 0 := (Submodule.projection_apply_eq_zero_iff (p := M) (q := E) hc.symm).mpr hx
      simp only [hp, map_zero]
    · apply Submodule.smul_le.mpr
      intro c hc x _
      apply funext
      intro i
      change I.mkQ (b.coord i (P (c • x))) = 0
      rw [map_smul, map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact I.mul_mem_right _ hc
  let s : (H ⧸ F) →ₗ[C] (Fin (Module.finrank C H) → C ⧸ I) := F.liftQ s₀ hs
  let f (i : Fin (Module.finrank C H)) : C →ₗ[C] H := LinearMap.toSpanSingleton C H (b i)
  have hf (i) : I ≤ F.comap (f i) := by
    intro c hc
    exact hIF (Submodule.smul_mem_smul hc (Submodule.mem_top : b i ∈ (⊤ : Submodule C H)))
  let r : (Fin (Module.finrank C H) → C ⧸ I) →ₗ[C] (H ⧸ F) :=
    Submodule.piQuotientLift (fun _ => I) F f hf
  refine ⟨Module.finrank C H, s, r, ?_⟩
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on F x ?_
  intro v
  change r (fun i => Submodule.Quotient.mk (b.coord i (P v))) = Submodule.Quotient.mk v
  rw [show r = Submodule.piQuotientLift (fun _ => I) F f hf from rfl,
    Submodule.piQuotientLift_mk]
  simp only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, f, LinearMap.toSpanSingleton_apply]
  change F.mkQ (∑ i, (b.coord i (P v)) • b i) = F.mkQ v
  rw [show (∑ i, (b.coord i (P v)) • b i) = P v from b.sum_repr (P v)]
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rw [← hEF]
  exact (show E ≤ E ⊔ I • ⊤ from le_sup_left)
    (Submodule.sub_projection_mem (p := M) (q := E) hc.symm v)

#check solution
#print axioms solution
