-- Prove2me | solution 1 for Formalism.L2.KerInert.ISd.good_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:47:53.146409+00:00
-- url     : https://prove2.me/submissions/03cca9c8-5fa6-4cae-afc7-5664de5fdb9e

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_d7.hex_2c.Thm_Formalism_L2_KerInert_ISd_lamC_of_mem
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ISd
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.KerInert.ISd
theorem _root_.solution {a b : ℂ} (ha : Good lam a) (hb : Good lam b) : Good lam (a * b) := by
  refine ⟨mul_mem ha.1 hb.1, ?_⟩
  have h : lamC lam (a * b) = lamC lam a * lamC lam b := by
    rw [lamC_of_mem lam ha.1, lamC_of_mem lam hb.1, lamC_of_mem lam (mul_mem ha.1 hb.1), ← map_mul]
    rfl
  have h1 := ha.2
  have h2 := hb.2
  unfold IsIntP at *
  rw [h, norm_mul]
  exact mul_le_one₀ h1 (norm_nonneg _) h2
end Formalism.L2.KerInert.ISd
