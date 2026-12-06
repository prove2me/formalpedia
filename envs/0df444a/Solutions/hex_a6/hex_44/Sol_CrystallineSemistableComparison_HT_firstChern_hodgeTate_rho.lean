-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.firstChern_hodgeTate_rho
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:24:33.265601+00:00
-- url     : https://prove2.me/submissions/cff8a953-7d0f-40d1-98c3-2ef0c682c5e4

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_5f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIsFirstChernTorsionFree
import Definitions.hex_a3.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstChernPullback
import Definitions.hex_2f.hex_0d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompat
import Theorems.hex_eb.hex_e0.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_b_eq
import Theorems.hex_c0.hex_da.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_pz
import Theorems.hex_14.hex_29.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_z_ex
import Theorems.hex_00.hex_92.Thm_CrystallineSemistableComparison_Pb_clift_ex
import Theorems.hex_70.hex_d4.Thm_GlobalTheory_CompanionTheory_CrystallineFirstChernTorsionFree_lifts_of_mem
import Theorems.hex_44.hex_31.Thm_P2M_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_red_eq__7b3c948e12a9
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6 DeRhamPotentiallySemistable.DRPst
universe v u
namespace CrystallineSemistableComparison.HT
open PAlg Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
attribute [local instance] CB.ring CB.ringR
attribute [local instance] Lv.bring Lv.balg Lv.aring Lv.aalg
namespace Lv
variable {Y : CB l K} {m : ℕ} (L : Lv Y m) (M : Model l K)
end Lv
end CrystallineSemistableComparison.HT
end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6 DeRhamPotentiallySemistable.DRPst
universe v u
namespace CrystallineSemistableComparison.HT
open PAlg Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
attribute [local instance] CB.ring CB.ringR
attribute [local instance] Lv.bring Lv.balg Lv.aring Lv.aalg
namespace Lv
variable {Y : CB l K} {m : ℕ} (L : Lv Y m) (M : Model l K)
end Lv
end CrystallineSemistableComparison.HT
end
end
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb GlobalTheory.CompanionTheory
open FirstChernHodgeTateFacts
theorem solution (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) : FirstChernHodgeTateCompat l K := by
  intro Y m L M hm D hD x c hx hc
  obtain ⟨Λ⟩ : Nonempty (Lf L.γ M.p l m (𝒱D D) D) :=
    clift_ex (G0 L.γ M.p l m (𝒱D D)) D fun T => CrystallineFirstChernTorsionFree.lifts_of_mem D T.obj T.property.2
  obtain ⟨z, hz⟩ := z_ex hD (by omega) Λ
  refine ⟨0, z, fun n => ?_, ?_⟩
  · exact (red_eq' (L.d n) (Y.c n) L.lam (L.d_lam n) hD Λ z hz (x n) (hx n) (L.rS M 1 n) rfl).trans (pz _ _).symm
  · exact (pz _ _).trans (b_eq (L.nmB M) (L.nmB_mem M) D L.tB_mem hD Λ z hz c hc)
