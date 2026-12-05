-- Prove2me | solution 2 for GlobalTheory.LoopC.RowGlue.StarStable.pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:19:58.581981+00:00
-- url     : https://prove2.me/submissions/0d197cad-43f9-4e18-a716-f54778acbc29

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_55.hex_9e.Thm_GlobalTheory_LoopC_RowSplit_StarStable_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowGlue
variable {K : Type} [Field K] [NumberField K] [StarRing K]
theorem _root_.solution {I : FractionalIdeal (𝓞 K)⁰ K} (hI : StarStable I) (n : ℕ) : StarStable (I ^ n) := by
  first
  | exact (GlobalTheory.LoopC.RowSplit.StarStable.pow hI n)
  | (intros; exact (GlobalTheory.LoopC.RowSplit.StarStable.pow hI n))
  | (apply GlobalTheory.LoopC.RowSplit.StarStable.pow <;> first | assumption | infer_instance)
