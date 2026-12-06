-- Prove2me | solution 1 for GlobalTheory.DefiniteVolume.gauge_local
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:39:45.186264+00:00
-- url     : https://prove2.me/submissions/1bab58e5-22dd-44ea-8807-170ae7a19afa

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEqStatement
import Definitions.hex_10.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGaugeVolumeLeClassNumberDefinite
import Theorems.hex_21.hex_b5.Thm_GlobalTheory_DefiniteVolume_volU_pos
import Theorems.hex_0c.hex_d9.Thm_GlobalTheory_T_riemannianHaarGauge_volume_unitaryGroup_eq
import Theorems.hex_41.hex_92.Thm_GlobalTheory_UnitaryVolume_muG_univ_lt_top
import Theorems.hex_35.hex_2f.Thm_GlobalTheory_UnitaryVolume_muG_univ_ne_zero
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.DefiniteVolume
variable (I : AutInst)
theorem solution (N : ℕ) (ε : Fin N → Bool) (hε : ε = allPos N) (c : ℝ) (hc : IsGauge ε c) :
    0 ≤ c ∧ ENNReal.ofReal c * Formalism.REAL.muG ε Set.univ = ENNReal.ofReal (volU N) := by
  subst hε
  have h1 := GlobalTheory.T.riemannianHaarGauge_volume_unitaryGroup_eq N c hc
  have hlt := GlobalTheory.UnitaryVolume.muG_univ_lt_top N
  have hne := GlobalTheory.UnitaryVolume.muG_univ_ne_zero N
  have ht : 0 < (Formalism.REAL.muG (allPos N) Set.univ).toReal := ENNReal.toReal_pos hne hlt.ne
  have hc0 : 0 < c := by
    by_contra hle
    push_neg at hle
    nlinarith [volU_pos N]
  refine ⟨hc0.le, ?_⟩
  rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_mul hc0.le, h1]
