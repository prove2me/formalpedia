-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLocal.rep_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:07:47.532472+00:00
-- url     : https://prove2.me/submissions/720f7587-e0e5-49f9-8fc2-97ce8bc5fd2d

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_d2.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRespectsFiltration
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelation
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull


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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CatH (face toLast)
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal
variable {b : Base} {L : b.Fun}
namespace GlobalTheory.CompanionTheory.ConeLocal
theorem _root_.solution {Q Q' : ObjectProperty (Thick L)} (h : Q' ≤ Q) (r r' : ℤ) {j : ℕ}
    {z : ∀ s : ComposableArrows Q.FullSubcategory j, (sP Q).A.obj (s.obj (Fin.last j))} {x : HQ Q r r' j}
    (hx : CrystallineSemistableComparison.Pb.Rep (sFil Q r) (sFil Q r') z x) :
    CrystallineSemistableComparison.Pb.Rep (sFil Q' r) (sFil Q' r') (fun s => z (s ⋙ ObjectProperty.ιOfLE h))
      (((incl h).sq (incl_fil _ r) (incl_fil _ r')).pull j x) := by
  obtain ⟨f, hf, rfl, hv⟩ := hx
  refine ⟨((incl h).sq (incl_fil _ r) (incl_fil _ r')).pullC j f, ?_, rfl, fun s => ?_⟩
  · rw [CH.Mor.d_pullC, hf, map_zero]
  · change Ideal.quotientMap _ _ _ (show sqM _ _ _ from f (s ⋙ ObjectProperty.ιOfLE h)).1 = _
    rw [hv]
    rfl
end GlobalTheory.CompanionTheory.ConeLocal
