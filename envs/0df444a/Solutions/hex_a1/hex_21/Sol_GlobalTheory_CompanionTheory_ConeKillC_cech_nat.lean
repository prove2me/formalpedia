-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.cech_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:41:07.893065+00:00
-- url     : https://prove2.me/submissions/a722e598-bfa6-42ef-8179-5f033856d2bf

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_b4.hex_29.Thm_GlobalTheory_CompanionTheory_ConeKillC_cech_d
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res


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
theorem _root_.solution (P Q : PM.{w} R ι) (f : ∀ S, P.M S →ₗ[R] Q.M S)
    (hf : ∀ {S T : Finset ι} (h : S ⊆ T) x, f T (P.res h x) = Q.res h (f S x)) (n : ℕ) (x : P.cech.X n) :
    Q.cech.d n (fun i => f _ (x i)) = fun i => f _ (P.cech.d n x i) := by
  funext i
  rw [cech_d, cech_d, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, hf]
end GlobalTheory.CompanionTheory.ConeKillC
