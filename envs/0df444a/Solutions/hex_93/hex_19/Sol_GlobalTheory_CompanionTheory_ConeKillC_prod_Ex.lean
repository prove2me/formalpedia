-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.prod_Ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:45:57.485071+00:00
-- url     : https://prove2.me/submissions/91231d24-2c32-49d2-b66e-b848734a5a32

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_d7.hex_ca.Thm_GlobalTheory_CompanionTheory_ConeKillC_d_pair
import Theorems.hex_36.hex_47.Thm_GlobalTheory_CompanionTheory_ConeKillC_d_zero
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeKillC
universe w
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.ConeKillC
theorem _root_.solution {P Q : PM.{w} R ι} (hP : P.Ex) (hQ : Q.Ex) : (prodP P Q).Ex := by
  obtain ⟨a1, a2, a3, a4⟩ := hP
  obtain ⟨b1, b2, b3, b4⟩ := hQ
  have aug : ∀ x : P.M ∅ × Q.M ∅, (prodP P Q).aug x = fun i => (P.aug x.1 i, Q.aug x.2 i) := fun _ => rfl
  refine ⟨fun x => ?_, fun x hx => ?_, fun y hy => ?_, fun n y hy => ?_⟩
  · change (prodP P Q).cech.d 0 ((prodP P Q).aug x) = 0
    rw [aug, d_pair]
    funext i
    exact Prod.ext (congrFun (a1 x.1) i) (congrFun (b1 x.2) i)
  · have h1 : P.aug x.1 = 0 := funext fun i => congrArg Prod.fst (congrFun hx i)
    have h2 : Q.aug x.2 = 0 := funext fun i => congrArg Prod.snd (congrFun hx i)
    exact Prod.ext (a2 x.1 h1) (b2 x.2 h2)
  · obtain ⟨e1, e2⟩ := d_zero P Q 0 y hy
    obtain ⟨x1, h1⟩ := a3 _ e1
    obtain ⟨x2, h2⟩ := b3 _ e2
    refine ⟨(x1, x2), ?_⟩
    rw [one_smul] at h1 h2 ⊢
    rw [aug]
    funext i
    exact Prod.ext (congrFun h1 i) (congrFun h2 i)
  · obtain ⟨e1, e2⟩ := d_zero P Q (n + 1) y hy
    obtain ⟨x1, h1⟩ := a4 n _ e1
    obtain ⟨x2, h2⟩ := b4 n _ e2
    refine ⟨fun i => (x1 i, x2 i), ?_⟩
    rw [one_smul] at h1 h2 ⊢
    refine (d_pair P Q n x1 x2).trans ?_
    funext i
    exact Prod.ext (congrFun h1 i) (congrFun h2 i)
end GlobalTheory.CompanionTheory.ConeKillC
