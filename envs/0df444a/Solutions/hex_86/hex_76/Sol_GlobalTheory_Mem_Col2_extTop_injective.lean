-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.extTop_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:06:52.933407+00:00
-- url     : https://prove2.me/submissions/a687312d-8af9-4bf8-8486-db93f51668ec

import Mathlib
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Theorems.hex_74.hex_0d.Thm_GlobalTheory_Mem_Col2_incl_extTop
import Theorems.hex_97.hex_b1.Thm_Formalism_L2_Col_diagEmb_injective
import Theorems.hex_d7.hex_58.Thm_GlobalTheory_Mem_Col2_extQ_injective
import Theorems.hex_48.hex_73.Thm_GlobalTheory_Mem_Col2_sumE_inj
import Theorems.hex_ff.hex_1b.Thm_GlobalTheory_TopStep_extGH_apply
import Theorems.hex_f0.hex_7f.Thm_GlobalTheory_TopStep_extUH_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (P : LevFam X.E X.K R.r Pr.vGs)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution : Function.Injective (extTop Ch sel mu cst P) := by
  intro a b h
  have e := congrArg (FrmG.incl _ _) h
  rw [incl_extTop, incl_extTop, Prod.mk.injEq, Prod.mk.injEq] at e
  refine Prod.ext (Subtype.ext (sumE_inj (N_m_succ R) (t := 1) ?_)) (Prod.ext (Subtype.ext (funext fun w => ?_))
    (Subtype.ext (extQ_injective _ e.2.2)))
  · rw [← extUH_val, ← extUH_val, e.1]
  · have := congrFun e.2.1 w
    rw [extGH_apply, extGH_apply] at this
    exact diagEmb_injective _ this
end GlobalTheory.Mem.Col2
