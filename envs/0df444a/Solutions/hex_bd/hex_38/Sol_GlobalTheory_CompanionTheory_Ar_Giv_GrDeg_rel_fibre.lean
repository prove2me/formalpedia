-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.rel_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:55:44.007619+00:00
-- url     : https://prove2.me/submissions/4047a29b-1da3-4c45-89c3-f6acdde25a68

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealFibreChartDegree
import Theorems.hex_02.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_unfib_fib
import Theorems.hex_db.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_J_rename
import Theorems.hex_2a.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_aeval_J
import Theorems.hex_c1.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_rel_graph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.unfib_fib

set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
variable {P : Ideal (MRing ι)} {g : (Σ k, ι₂ k) → MRing ι}
namespace GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
theorem _root_.solution (G : GenFibre inlV (graphIdeal P g)) (k : K₂) (j j' : ι₂ k) :
    C (av G ⟨k, j⟩) * X (fib ⟨k, j'⟩) - C (av G ⟨k, j'⟩) * X (fib ⟨k, j⟩) ∈
      fibreIdeal (Sum.inl : K → K ⊕ K₂) G := by
  have hJ : J G (rename inlV (g ⟨k, j⟩) * X ⟨Sum.inr k, j'⟩ -
      rename inlV (g ⟨k, j'⟩) * X ⟨Sum.inr k, j⟩) =
      C (av G ⟨k, j⟩) * X (fib ⟨k, j'⟩) - C (av G ⟨k, j'⟩) * X (fib ⟨k, j⟩) := by
    rw [map_sub, map_mul, map_mul, J_rename, J_rename]
    simp [J, av]
  have h := rel_graph (P := P) (g := g) k j j'
  rw [← G.genericFibre_ker_target, RingHom.mem_ker] at h
  rw [fibreIdeal, RingHom.mem_ker]
  change aeval (xf G) _ = 0
  rw [← hJ, aeval_J]
  exact h
end GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
