-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp.cup_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:04:20.534567+00:00
-- url     : https://prove2.me/submissions/f91255d1-7b4d-48dc-99b2-907d3c3675fd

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
import Theorems.hex_65.hex_b0.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_cupList_val
import Theorems.hex_36.hex_79.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_lc_val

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
variable {b : Base} {L : b.Fun} {Q Q' : ObjectProperty (Thick L)} (h : Q' ≤ Q) {e : ℕ}
  (E : Frame (sP Q) e) (σ : ∀ T, E.D ⟶ T)
namespace GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
theorem _root_.solution {m : ℕ} (I : Fin m → Fin e) (u : ComposableArrows Q'.FullSubcategory m) :
    (show (sP Q').A.obj (u.obj (Fin.last m)) from cupListC (sP Q').A (fun k => lc h E σ (I k)) u) =
      ∏ k : Fin m, ((sP Q).A.map ((u ⋙ ObjectProperty.ιOfLE h).map (homOfLE (Fin.le_last k.succ)))).hom
        (E.a σ (I k) ((u ⋙ ObjectProperty.ιOfLE h).map (homOfLE (Fin.castSucc_lt_succ (i := k)).le))) := by
  rw [cupList_val]
  refine Finset.prod_congr rfl fun k _ => ?_
  change ((sP Q').A.map (u.map (homOfLE (Fin.le_last (edge k (Fin.last 1)))))).hom
    (show (sP Q').A.obj (((edge_mono k).functor ⋙ u).obj (Fin.last 1)) from lc h E σ (I k) ((edge_mono k).functor ⋙ u)) = _
  rw [lc_val]
  rfl
end GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
