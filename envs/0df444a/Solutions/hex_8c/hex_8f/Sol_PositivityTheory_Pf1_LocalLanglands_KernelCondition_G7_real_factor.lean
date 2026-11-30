-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7.real_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:32:52.072126+00:00
-- url     : https://prove2.me/submissions/2c5670b6-0068-4ba0-89d1-64aa9d884c63

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_6f.hex_46.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ContinuousOfIsSmoothChar
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ca.hex_92.Thm_GroundTheory_LocalField_residueCard_pos_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.KernelCondition PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
open ValuativeRel GroundTheory.LocalField
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
omit [MeasurableSpace k] [BorelSpace k]
namespace PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
theorem _root_.solution (t : ℝ) (n : ℤ) :
    ((t / (residueCard k : ℝ) ^ ((n : ℝ) / 2) : ℝ) : ℂ) * (residueCard k : ℂ) ^ (-(n : ℂ) / 2) =
      ((t * (residueCard k : ℝ) ^ (-n) : ℝ) : ℂ) := by
  have hq : (0 : ℝ) < (residueCard k : ℝ) := residueCard_pos_real
  rw [show (residueCard k : ℂ) ^ (-(n : ℂ) / 2) = (((residueCard k : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) by
    rw [Complex.ofReal_cpow hq.le]; push_cast; ring_nf]
  rw [← Complex.ofReal_mul]
  congr 1
  rw [div_eq_mul_inv, ← Real.rpow_neg hq.le, mul_assoc, ← Real.rpow_add hq, ← Real.rpow_intCast]
  congr 2
  push_cast
  ring
end PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
