-- Prove2me | solution 1 for Formalism.L2.Th1.Top.frobExistsH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:41:56.634571+00:00
-- url     : https://prove2.me/submissions/65015fc2-38bf-456b-8571-d2f23bc69deb

import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_21.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementK
import Definitions.hex_8b.hex_a9.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementL
import Mathlib
import Definitions.hex_0d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_HalfMain
import Definitions.hex_57.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_TwoIsogenyDiscriminantRatioCubic
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_bf.hex_33.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_HermFrameHolds
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_6f.hex_63.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_FinalFree
import Theorems.hex_3b.hex_9f.Thm_Formalism_L2_Th1_D_kurFrob
import Theorems.hex_0b.hex_14.Thm_Formalism_L2_Th1_H_kappaExists
import Theorems.hex_6d.hex_5e.Thm_Formalism_L2_Th1_H_localStandard
import Theorems.hex_5a.hex_80.Thm_ReciprocityTheory_ChartRestriction_L1_kurFrob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.H (localStandard kappaExists)
namespace Formalism.L2.Th1.Top
theorem _root_.solution : FrobExistsH := by
  intro l _ hl
  obtain ⟨σ, hσ, -⟩ := Formalism.L2.Th1.D.kurFrob l (by omega)
  exact ⟨σ, hσ⟩
end Formalism.L2.Th1.Top
