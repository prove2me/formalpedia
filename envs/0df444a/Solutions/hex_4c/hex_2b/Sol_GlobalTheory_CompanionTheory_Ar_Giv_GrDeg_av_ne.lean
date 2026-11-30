-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.av_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:10:16.337974+00:00
-- url     : https://prove2.me/submissions/831001d4-6a38-40e0-89a3-2ed2bec39089

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealFibreChartDegree
import Theorems.hex_bd.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_rel_fibre
import Theorems.hex_19.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_mem_fibre_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
variable {P : Ideal (MRing ι)} {g : (Σ k, ι₂ k) → MRing ι}
namespace GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
theorem _root_.solution (G : GenFibre inlV (graphIdeal P g))
    (hP : imageZ inlV (graphIdeal P g) = P) (hg : ∀ k₂, ∃ j, g ⟨k₂, j⟩ ∉ P)
    (k : K₂) (j : ι₂ k) (hj : xf G (fib ⟨k, j⟩) ≠ 0) : av G ⟨k, j⟩ ≠ 0 := by
  intro h0
  obtain ⟨l, hl⟩ := hg k
  have h := (mem_fibre_iff G _).1 (rel_fibre G k j l)
  rw [map_sub, map_mul, map_mul, aeval_C, aeval_C, aeval_X, aeval_X, h0, map_zero, zero_mul,
    zero_sub, neg_eq_zero, mul_eq_zero] at h
  rcases h with h | h
  · apply hl
    have hm : g ⟨k, l⟩ ∈ RingHom.ker (aeval G.x : MRing ι →ₐ[ℤ] G.Φ) := by
      rw [RingHom.mem_ker]
      exact (map_eq_zero (algebraMap G.Φ G.Φ')).1 h
    rwa [G.ker_x, hP] at hm
  · exact hj h
end GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
