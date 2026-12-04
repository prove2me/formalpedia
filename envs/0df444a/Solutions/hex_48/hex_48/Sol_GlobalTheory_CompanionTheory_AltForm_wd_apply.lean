-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.wd_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:39:57.927143+00:00
-- url     : https://prove2.me/submissions/796d2906-1f3a-4af5-94a0-b3e33a61ccb9

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_af.hex_d3.Thm_GlobalTheory_CompanionTheory_AltForm_cp_apply
import Theorems.hex_1a.hex_fc.Thm_GlobalTheory_CompanionTheory_AltForm_tm_congr
import Theorems.hex_37.hex_cb.Thm_GlobalTheory_CompanionTheory_AltForm_tm_sub
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr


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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
namespace GlobalTheory.CompanionTheory.AltForm
theorem _root_.solution : ∀ (j : ℕ) (c : Fin j → Co Φ.A 1) (s : ComposableArrows C j),
    wd j c s = ∏ k : Fin j, tm s (c k) (pr k) (pr_mono k)
  | 0, c, s => by simp; rfl
  | j + 1, c, s => by
    change cp rfl (wd j (c ∘ Fin.castSucc)) (c (Fin.last j)) s = _
    rw [cp_apply, Fin.prod_univ_castSucc]
    congr 1
    · change (Φ.A.map (s.map (homOfLE (Fin.le_last (CH.front (rfl : j + 1 = j + 1) (Fin.last j)))))).hom
        (wd j (c ∘ Fin.castSucc) ((CH.front_mono (rfl : j + 1 = j + 1)).functor ⋙ s)) = _
      rw [solution, map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [tm_sub]
      exact tm_congr s _ _ _ (funext fun i => Fin.ext (by simp [pr, CH.front]))
end GlobalTheory.CompanionTheory.AltForm
