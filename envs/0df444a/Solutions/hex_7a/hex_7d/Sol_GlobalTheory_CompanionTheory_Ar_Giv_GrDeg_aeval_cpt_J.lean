-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.aeval_cpt_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:20:03.421806+00:00
-- url     : https://prove2.me/submissions/b1f8a88c-b366-440f-b8a5-6a40c65daafa

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealFibreChartDegree
import Theorems.hex_02.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_unfib_fib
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
theorem _root_.solution (G : GenFibre inlV (graphIdeal P g))
    (hP : imageZ inlV (graphIdeal P g) = P) (T : K₂ → G.Φ) (F : MRing (Sum.elim ι ι₂)) :
    aeval (cpt G T) (J G F) = eval₂Hom (Lq G hP) T (graphMap P g F) := by
  have h : (aeval (cpt G T) : MvPolynomial (FV ι ι₂) G.Φ →ₐ[G.Φ] G.Φ).toRingHom.comp (J G) =
      (eval₂Hom (Lq G hP) T).comp (graphMap P g) := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp
    · rintro ⟨k | k, i⟩
      · simp [J, graphMap, Lq]
      · simp [J, graphMap, Lq, cpt, av]
  exact congrArg (fun f => f F) h
end GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
