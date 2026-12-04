-- Prove2me | solution 2 for Formalism.L2.Ker.KS.MM.fixedBy_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:58:22.277389+00:00
-- url     : https://prove2.me/submissions/008e7d66-ec1d-4c6f-bc4c-006c1263481c

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Theorems.hex_ea.hex_4b.Thm_Formalism_L2_Ker_KS_MM_opU_map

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
namespace Formalism.L2.Ker.KS.MM
theorem _root_.solution (H : Sesq V) (H' : Sesq W) (R : V ≃ₗ[ℂ] W) (hR : IsIsom H H' (R : V →ₗ[ℂ] W)) (Λ : AddSubgroup V)
    (α : V → ℂ) (α' : W → ℂ) (hα : ∀ x, α' (R x) = α x) (F : V → ℂ) (F' : W → ℂ) (hF : ∀ x, F' (R x) = F x)
    (h : F ∈ fixedBy H α Λ) : F' ∈ fixedBy H' α' (imgLat (R : V →ₗ[ℂ] W) Λ) := by
  rintro _ ⟨x, hx, rfl⟩ z
  obtain ⟨z, rfl⟩ := R.surjective z
  show α' (R x) * opU H' (R x) F' (R z) = F' (R z)
  rw [hα, opU_map H H' R hR F F' hF, hF]
  exact h x hx z
end Formalism.L2.Ker.KS.MM
