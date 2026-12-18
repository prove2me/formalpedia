-- Prove2me | solution 1 for GlobalTheory.CxForm.HolAtlas.HSm.fil_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:51:28.761303+00:00
-- url     : https://prove2.me/submissions/2f7cd786-df50-4681-93c6-583679fd5521

import Mathlib
import Definitions.hex_eb.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DifferentiableAtDirD
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExactFormsLeClosedForms
import Theorems.hex_da.hex_d7.Thm_Formalism_BranchingDeterminantCap_BsForm_eq_zero
import Theorems.hex_77.hex_d4.Thm_Formalism_L2_Col_IsFrameMod_eq_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_91.hex_8b.Thm_GlobalTheory_Cartier_CartierDiv_Eff_eq_zero
import Theorems.hex_7c.hex_c4.Thm_GlobalTheory_Cartier_CartierDiv_VanishesOn_eq_zero
import Theorems.hex_e5.hex_0c.Thm_GlobalTheory_CxForm_HolAtlas_TypeGe_eq_zero
import Theorems.hex_c7.hex_54.Thm_GlobalTheory_FlagZ_IsHh_eq_zero
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_19.hex_e6.Thm_GlobalTheory_HasQExpansion_eq_zero
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_0a.hex_0d.Thm_GlobalTheory_KS_Sym_Der_eq_zero
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_21.hex_b1.Thm_GlobalTheory_LogDR_IsNabla_eq_zero
import Theorems.hex_62.hex_af.Thm_GlobalTheory_PsiCompare_LevelOneEq_eq_zero
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.HolAtlas
variable {M M' M'' : Type} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace M''] {n n' n'' : ℕ}
  (A : HolAtlas M n) (A' : HolAtlas M' n') (A'' : HolAtlas M'' n'')
variable {A}
open GlobalTheory.CxForm.HolAtlas.HSm
variable (A)
namespace GlobalTheory.CxForm.HolAtlas.HSm
theorem _root_.solution {p : ℕ} (hp : n < p) (k : ℕ) : fil A p k = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨α, hα, rfl⟩
  rw [Submodule.mem_bot, show α = 0 from Subtype.ext (hα.eq_zero hp), map_zero]
end GlobalTheory.CxForm.HolAtlas.HSm
