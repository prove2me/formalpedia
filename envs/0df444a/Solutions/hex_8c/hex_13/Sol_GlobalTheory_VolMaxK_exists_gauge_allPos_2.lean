-- Prove2me | solution 2 for GlobalTheory.VolMaxK.exists_gauge_allPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:39:54.497177+00:00
-- url     : https://prove2.me/submissions/0dfc8af7-054a-4b1a-a50b-ee24d0a28982

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_a7.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoOfSqueeze
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
import Definitions.hex_2d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInterStatement
import Definitions.hex_83.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeWholeGroupStatement
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEqStatement
import Definitions.hex_9b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeUnitaryMaximalCompactEqProd
import Theorems.hex_6d.hex_cb.Thm_GlobalTheory_VolMaxK_volU_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_b5.Thm_GlobalTheory_GaugeConst_gauge_exists_pos_unique
import Theorems.hex_0c.hex_d9.Thm_GlobalTheory_T_riemannianHaarGauge_volume_unitaryGroup_eq
import Theorems.hex_90.hex_7c.Thm_GlobalTheory_T_riemannianHaarGauge_whole_group
import Theorems.hex_9b.hex_44.Thm_GlobalTheory_UnitaryVolume_volU_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
namespace GlobalTheory.VolMaxK
theorem _root_.solution (N : ℕ) : ∃ ν : Measure (UJ (allPos N)), IsFiniteMeasure ν ∧ ν.IsMulLeftInvariant ∧
    Asym ν (fun g => hs (uMat g - 1)) (N ^ 2) ∧ ν Set.univ = ENNReal.ofReal (volU N) := by
  obtain ⟨c, hc0, hc, -⟩ := GlobalTheory.GaugeConst.gauge_exists_pos_unique N (allPos N)
  have hsub := ((GlobalTheory.T.riemannianHaarGauge_whole_group N (allPos N)).1 c hc).2
  have hvol := GlobalTheory.T.riemannianHaarGauge_volume_unitaryGroup_eq N c hc
  have hfin : Formalism.REAL.muG (allPos N) Set.univ ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top, mul_zero] at hvol
    exact (volU_pos N).ne hvol
  refine ⟨ENNReal.ofReal c • Formalism.REAL.muG (allPos N), ⟨?_⟩, ⟨fun g => hsub.2.1 g trivial⟩, hsub.2.2, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top
  · rw [Measure.smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hc0.le, hvol]
end GlobalTheory.VolMaxK
