-- Prove2me | solution 1 for GlobalTheory.ExpFrame.Inhab.th_occurs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T19:07:11.225588+00:00
-- url     : https://prove2.me/submissions/fd4627fd-aa17-4d7c-be16-92503caf5243

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_2a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapExists
import Definitions.hex_05.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JKInvOfTriv
import Definitions.hex_cf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOkEig
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_39.hex_03.Thm_Formalism_GradedWeylDivisibility_one_mem_dualWeyl
import Theorems.hex_35.hex_c7.Thm_GlobalTheory_ExpFrame_GLInhab_grp_oneVec
import Theorems.hex_82.hex_c3.Thm_GlobalTheory_ExpFrame_GLInhab_oneVec_ne_zero
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.L2.DIV Formalism.ConjugateSelfDual Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
open GlobalTheory.ExpFrame.GLInhab (oneVec oneVec_ne_zero grp_oneVec one_mem_dualWeyl)
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Inhab
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.ExpFrame.Inhab
theorem _root_.solution (ev : ℕ → ℤ) : (scReads l ev).Occurs ⊤ (th l ev) := by
  let f : (dat ev).S.Forms := ⟨fun _ => (1 : ℚ), fun _ _ => rfl⟩
  refine ⟨(scReads l ev).rd f, Submodule.subset_span ⟨f, trivial, rfl⟩, fun h0 => ?_, (scReads l ev).form f, fun i g => ?_⟩
  · have h2 := congrArg (cc l) (congrFun h0 (1 : GL (Fin 3) ℤ_[l]))
    change cc l (algebraMap ℚ (PadicAlgCl l) 1 • oneVec l 3) = cc l 0 at h2
    rw [map_smul, cc_one, smul_eq_mul, mul_one, map_zero, map_one] at h2
    exact one_ne_zero h2
  · change embZ l (ev ((show Fin 3 from i) + 1) : ℤ_[l]) • ∑ s ∈ ({1} : Finset (GL (Fin 3) ℤ_[l])), algebraMap ℚ (PadicAlgCl l) 1 • oneVec l 3 =
      (ev ((show Fin 3 from i) + 1) : PadicAlgCl l) • algebraMap ℚ (PadicAlgCl l) 1 • oneVec l 3
    rw [Finset.sum_singleton, map_intCast]
end GlobalTheory.ExpFrame.Inhab
