-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp.cupList_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:05:29.83816+00:00
-- url     : https://prove2.me/submissions/7401c92f-f578-4142-9e27-782ff52e3545

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpen
import Definitions.hex_3f.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormSumRepresentativeLift
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_4e.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentative
import Definitions.hex_0c.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDerivationExt
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_2d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinorGroupMul
import Definitions.hex_52.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrame
import Definitions.hex_a5.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpenRsLe
import Theorems.hex_8b.hex_8a.Thm_GlobalTheory_CatH_DSq_term_congr
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zero
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
namespace GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
theorem _root_.solution (A : C ⥤ CommAlgCat.{0} R) {m : ℕ} (ℓ : Fin m → CH.Cn (CH.modF A) 1) (u : ComposableArrows C m) :
    (show A.obj (u.obj (Fin.last m)) from cupListC A ℓ u) =
      ∏ k, (show A.obj (u.obj (Fin.last m)) from CH.term (CH.modF A) u (ℓ k) (edge k) (edge_mono k)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    have hm : m + 1 = m + 1 := rfl
    change (show A.obj (u.obj (Fin.last (m + 1))) from CH.term (CH.modF A) u (cupListC A fun i => ℓ (Fin.castSucc i)) (CH.front hm) (CH.front_mono hm)) *
      (show A.obj (u.obj (Fin.last (m + 1))) from CH.term (CH.modF A) u (ℓ (Fin.last m)) (CH.back hm) (CH.back_mono hm)) = _
    congr 1
    · change (A.map (u.map (homOfLE (Fin.le_last (CH.front hm (Fin.last m)))))).hom
        (show A.obj (((CH.front_mono hm).functor ⋙ u).obj (Fin.last m)) from
          cupListC A (fun i => ℓ (Fin.castSucc i)) ((CH.front_mono hm).functor ⋙ u)) = _
      rw [ih (fun i => ℓ (Fin.castSucc i)) ((CH.front_mono hm).functor ⋙ u), map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      refine (Auxff.term_comp (CH.modF A) u (ℓ k.castSucc) (CH.front hm) (CH.front_mono hm) (edge k) (edge_mono k)).trans ?_
      exact CH.term_congr _ _ _ _ _ (funext fun i => Fin.ext rfl)
end GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
