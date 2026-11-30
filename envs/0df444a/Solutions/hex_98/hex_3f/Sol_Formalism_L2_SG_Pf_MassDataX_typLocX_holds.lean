-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.typLocX_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:47:27.307432+00:00
-- url     : https://prove2.me/submissions/7a443a62-8978-409c-abf3-1b630db55d49

import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_fa.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FinJacAsm
import Definitions.hex_e8.hex_b5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocMassTyp
import Definitions.hex_b7.hex_71.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocJacOrd
import Definitions.hex_2d.hex_ae.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocJacTyp
import Definitions.hex_53.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PhiBijective
import Definitions.hex_6e.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllHolds
import Definitions.hex_7e.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_TwoPrimes
import Definitions.hex_48.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXLocJacHypLemmas
import Definitions.hex_d4.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXLoc
import Theorems.hex_29.hex_57.Thm_locMassTyp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets Formalism.L2.SG.LocVol
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.MassDataX
theorem _root_.solution (u u' : D.what₂.Word) (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ) :
    TypLocX X u u' ψ := fun p => locMassTyp _ _ _ _ _ _ _ _
end Formalism.L2.SG.Pf.MassDataX
