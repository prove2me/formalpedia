-- Prove2me | solution 1 for GlobalTheory.LoopC.RowGlue.StarStable.zpow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:27:56.658512+00:00
-- url     : https://prove2.me/submissions/8f35d8a3-10b6-43d2-8e4d-ce30f9aa01fa

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryOfUnimodularLatticesAtPlace
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLattice
import Theorems.hex_bc.hex_de.Thm_GlobalTheory_LoopC_RowGlue_StarStable_inv
import Theorems.hex_4e.hex_0a.Thm_GlobalTheory_LoopC_RowGlue_StarStable_pow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
theorem solution {I : FractionalIdeal (𝓞 K)⁰ K} (h0 : I ≠ 0) (hI : StarStable I) (n : ℤ) :
    StarStable (I ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact hI.pow m
  · rw [zpow_neg, zpow_natCast]; exact (hI.pow m).inv (pow_ne_zero _ h0)
