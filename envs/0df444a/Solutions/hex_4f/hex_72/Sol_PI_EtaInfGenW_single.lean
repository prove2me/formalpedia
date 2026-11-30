-- Prove2me | solution 1 for PI.EtaInfGenW.single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:28:08.783584+00:00
-- url     : https://prove2.me/submissions/29fbd46b-8b9a-4203-a433-28e174038cf4

import Definitions.hex_63.hex_7b.Def_Formalism_PeriodIntegrals_EtaInfGen
import Definitions.hex_ee.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteEtaGenerators_CompEqEmbedding
import Theorems.hex_31.hex_d2.Thm_PI_EtaInfGenW_comp_eq_embedding
import Theorems.hex_fa.hex_61.Thm_PI_EtaInfGenW_div_norm_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host
open PI PI.EtaInfGenW
variable {L : Type} [Field L] [NumberField L] {F : Type} [Field F] [NumberField F] [Algebra F L]
namespace PI.EtaInfGenW
theorem _root_.solution (φ : L →+* ℂ) (w : InfinitePlace F) (hw : w.IsReal)
    (h : (InfinitePlace.mk φ).comap (algebraMap F L) = w) (k : Fˣ) :
    φ ((upF F k : Lˣ) : L) / ((‖φ ((upF F k : Lˣ) : L)‖ : ℝ) : ℂ) = ((etaInf F w k : ℂˣ) : ℂ) := by
  have hφ : φ ((upF F k : Lˣ) : L) = ((InfinitePlace.embedding_of_isReal hw (k : F) : ℝ) : ℂ) := by
    rw [InfinitePlace.embedding_of_isReal_apply, ← comp_eq_embedding φ w hw h]
    rfl
  have hne : (InfinitePlace.embedding_of_isReal hw (k : F) : ℝ) ≠ 0 :=
    (map_ne_zero _).mpr k.ne_zero
  rw [hφ, div_norm_real _ hne, etaInf, InfinitePlace.embedding_of_isReal_apply]
  split_ifs <;> simp
end PI.EtaInfGenW
