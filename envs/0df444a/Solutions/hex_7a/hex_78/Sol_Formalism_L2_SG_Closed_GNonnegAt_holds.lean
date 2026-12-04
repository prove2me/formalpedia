-- Prove2me | solution 1 for Formalism.L2.SG.Closed.GNonnegAt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:14:34.868332+00:00
-- url     : https://prove2.me/submissions/788a3665-bef4-431c-b240-8d0596d135a2

import Definitions.hex_55.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ColsDim
import Definitions.hex_c8.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DensExact
import Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_b4.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ClassAct
import Definitions.hex_c0.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
import Definitions.hex_a4.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_MassRatio
import Definitions.hex_a2.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CMDegEq
import Definitions.hex_d9.hex_cb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CMDiscSq
import Definitions.hex_03.hex_f7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CMEulerEq
import Definitions.hex_3f.hex_a5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FinOrdRedOne
import Definitions.hex_09.hex_64.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FlagRelevScalar
import Definitions.hex_20.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_RootUnitModP
import Definitions.hex_ae.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitNormRoot
import Definitions.hex_37.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensInert
import Definitions.hex_86.hex_38.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensSplit
import Definitions.hex_bc.hex_91.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FlagGramNonneg
import Definitions.hex_7e.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiaFixDim
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_25.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_DensInertDisplayHolds
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a0.hex_e8.Thm_PI_UnitaryGroupMassFormula_FlagGramNonneg_herm
import Theorems.hex_98.hex_8a.Thm_flag_gram_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
namespace Formalism.L2.SG.Closed
theorem _root_.solution : Formalism.L2.SG.GramJoint.GNonnegAt := by
  have h : PI.FlagGramNonneg := flag_gram_nonneg
  intro E _ _ _ S τ hτ hsig r T T' hr hT hT' F F'
  obtain ⟨p, hp⟩ : ∃ p, Formalism.UG.HasSignature (S.gram.map τ) p (r + 1) := ⟨(S.sig τ).1, hr ▸ hsig τ⟩
  exact h E S.V S.hT S.herm S.nondeg S.rank S.frame τ hτ p r T T' hp hT hT' F.e F'.e F.z F'.z
    ⟨F.e_indep, F.e_iso, F.z_orth, F.z_norm⟩ ⟨F'.e_indep, F'.e_iso, F'.z_orth, F'.z_norm⟩
end Formalism.L2.SG.Closed
