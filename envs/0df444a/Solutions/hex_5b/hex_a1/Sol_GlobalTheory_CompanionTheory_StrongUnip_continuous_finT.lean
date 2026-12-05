-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StrongUnip.continuous_finT
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:56:07.525967+00:00
-- url     : https://prove2.me/submissions/db0477c0-2be0-43a5-a7d5-3d56fedef218

import Mathlib
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
import Definitions.hex_cf.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactModNearOfFiltration
import Theorems.hex_fa.hex_e0.Thm_GlobalTheory_AutFunCompare_continuous_tensNU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Topology GlobalTheory.UnipFlagCore
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StrongUnip
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open Formalism.UG (cT cT_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution : Continuous (finT (F := F) (E := E)) := by
  exact GlobalTheory.AutFunCompare.continuous_tensNU (E := E) (sndA F).toLinearMap (map_mul (sndA F)) continuous_snd
