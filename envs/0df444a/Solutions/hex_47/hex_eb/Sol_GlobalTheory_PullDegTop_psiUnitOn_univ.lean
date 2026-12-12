-- Prove2me | solution 1 for GlobalTheory.PullDegTop.psiUnitOn_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:04:43.927487+00:00
-- url     : https://prove2.me/submissions/d2121fac-0bab-4d39-a7df-3cd8ae44bbf4

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_c9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegCompData
import Definitions.hex_04.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegOfValWOpen
import Definitions.hex_55.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnOfPsiOn
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Definitions.hex_fe.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnUniv
import Theorems.hex_b4.hex_53.Thm_GlobalTheory_PullDegTop_exists_top
import Theorems.hex_18.hex_11.Thm_GlobalTheory_PsiUnitOfPsiOn_psiUnitOn_of_psiOn
import Theorems.hex_fb.hex_53.Thm_GlobalTheory_PullDegCancelTop_exists_psiOn_pull
import Theorems.hex_e8.hex_b7.Thm_GlobalTheory_TopOfFamily_exists_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PullDegTop
open GlobalTheory.ArcPull GlobalTheory.ArcQ
open GlobalTheory.PsiEvenPull (proj)
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
namespace GlobalTheory.PullDegTop
theorem _root_.solution {φ : R →+* R'} {D : DegPre R} {D' : DegPre R'} (h : IsPullDeg φ D D')
    (hU : ∀ y, PsiUnitOn D y Set.univ) (x : D'.X) : PsiUnitOn D' x Set.univ := by
  obtain ⟨h', hW, -, -⟩ := exists_top h hU
  obtain ⟨ψ, -⟩ := GlobalTheory.PullDegCancelTop.exists_psiOn_pull h'
  have := GlobalTheory.PsiUnitOfPsiOn.psiUnitOn_of_psiOn _ _ _ ψ x
  rw [hW] at this
  exact this
end GlobalTheory.PullDegTop
