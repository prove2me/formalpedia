-- Prove2me | solution 1 for Formalism.L2.Ker.KS.MM.fixedBy_map
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T20:23:39.488143+00:00
-- url     : https://prove2.me/submissions/0a18d67a-15ad-4124-ab2e-3facd25541c1

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS Formalism.L2.Ker.KS.MM
open Formalism.MainNotions Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
open Formalism.L2.Th1.GD (LocNorm)
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem solution (H : Sesq V) (H' : Sesq W) (R : V ≃ₗ[ℂ] W) (hR : IsIsom H H' (R : V →ₗ[ℂ] W)) (Λ : AddSubgroup V)
    (α : V → ℂ) (α' : W → ℂ) (hα : ∀ x, α' (R x) = α x) (F : V → ℂ) (F' : W → ℂ) (hF : ∀ x, F' (R x) = F x)
    (h : F ∈ fixedBy H α Λ) : F' ∈ fixedBy H' α' (imgLat (R : V →ₗ[ℂ] W) Λ) := by
  have h' : ∀ x ∈ Λ, ∀ z, α x * opU H x F z = F z := h
  have hR' : ∀ a b, H' (R a) (R b) = H a b := hR
  show ∀ y ∈ imgLat (R : V →ₗ[ℂ] W) Λ, ∀ w, α' y * opU H' y F' w = F' w
  intro y hy w
  obtain ⟨x, hx, hxy⟩ := hy
  subst hxy
  obtain ⟨z, rfl⟩ := R.surjective w
  show α' (R x) * opU H' (R x) F' (R z) = F' (R z)
  have := h' x hx z
  simp only [opU] at this ⊢
  rw [← map_add, hF, hF, hα, hR', hR']
  exact this
