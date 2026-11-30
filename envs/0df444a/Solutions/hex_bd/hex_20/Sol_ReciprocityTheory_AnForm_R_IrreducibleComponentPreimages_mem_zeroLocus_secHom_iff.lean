-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages.mem_zeroLocus_secHom_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:38:11.478549+00:00
-- url     : https://prove2.me/submissions/d2c66f8f-f07c-4f1a-aa05-1a7e681554c4

import Definitions.hex_78.hex_46.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ClosureFromSpecMemCompsH
import Definitions.hex_6e.hex_2a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_StalkLoc
import Definitions.hex_a0.hex_49.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IsOpenAlt
import Definitions.hex_18.hex_cd.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsMulMemOfAlgebraMapLocRingEqZero
import Theorems.hex_7a.hex_da.Thm_ReciprocityTheory_AnForm_R_IrreducibleComponentPreimages_germ_unit_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
noncomputable section
variable {W : Scheme.{0}}
variable {s : W ⟶ Spec (.of ℂ)}
namespace ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
theorem _root_.solution (P : AffPres s) (y : W) (hy : y ∈ P.V)
    (hc : IsClosed ({y} : Set W)) (g : MvPolynomial (Fin P.n) ℂ) :
    y ∈ W.zeroLocus {P.secHom g} ↔ eval (P.coord y hy) g = 0 := by
  have key : y ∈ W.zeroLocus {P.secHom g} ↔ ¬ IsUnit (W.presheaf.germ P.V y hy (P.secHom g)) := by
    simp only [Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe]
    exact not_congr (Scheme.mem_basicOpen _ _ y hy)
  rw [key, germ_unit_iff P y hy hc g, not_not]
end ReciprocityTheory.AnForm.R.IrreducibleComponentPreimages
