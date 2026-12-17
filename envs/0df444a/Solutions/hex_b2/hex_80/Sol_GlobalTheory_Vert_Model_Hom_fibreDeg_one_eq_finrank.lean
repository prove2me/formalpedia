-- Prove2me | solution 1 for GlobalTheory.Vert.Model.Hom.fibreDeg_one_eq_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:32:05.601683+00:00
-- url     : https://prove2.me/submissions/93db15da-aefa-4c3e-8353-36cf825bdba5

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_3d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreDegreeMultiplicative
import Theorems.hex_2e.hex_56.Thm_GlobalTheory_Vert_Model_Hom_isAffine_genFibre
import Theorems.hex_79.hex_1f.Thm_Formalism_L2_Pj_genFibre
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_e9.hex_d8.Thm_GlobalTheory_Vert_Model_Hom_fibreDeg_prod
import Theorems.hex_6c.hex_8f.Thm_GlobalTheory_chi_structureModule_of_isAffine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.Model GlobalTheory.Vert.Model.Hom
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.Vert.Model.Hom
theorem _root_.solution {Z₁ Z : Model O} (f : Hom Z₁ Z) (hf : f.relDim = 0) :
    f.fibreDeg 1 = (Module.finrank f.fnField Γ(f.genFibre, ⊤) : ℚ) := by
  have := isAffine_genFibre f hf
  have h := f.fibreDeg_prod (ι := Fin 0) (L := finZeroElim) (fun i => i.elim0)
  rw [Finset.univ_eq_empty, Finset.prod_empty, Fintype.card_fin, hf, if_pos rfl,
    interNum_of_isEmpty, chi_structureModule_of_isAffine] at h
  exact h
end GlobalTheory.Vert.Model.Hom
