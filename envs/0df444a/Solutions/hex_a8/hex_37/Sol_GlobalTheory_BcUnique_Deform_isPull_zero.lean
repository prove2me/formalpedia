-- Prove2me | solution 1 for GlobalTheory.BcUnique.Deform.isPull_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:28:39.563537+00:00
-- url     : https://prove2.me/submissions/9111b110-fde5-46ca-ba8e-6c4114b21afd

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_34.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeformationToSplit
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_d0.hex_71.Thm_GlobalTheory_FlagBundle_Par_mono
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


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
open Set Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open ReciprocityTheory.AnForm.M (crd0 crd1 projectiveLineChartAtZero projectiveLineChartAtInfinity)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.BcUnique GlobalTheory.BcUnique.Deform
variable {M : Type} [TopologicalSpace M] {n r s : ℕ} {A : HolAtlas M n}
namespace GlobalTheory.BcUnique.Deform
theorem _root_.solution {T : HermSeq A r s} (hT : IsInduced T) :
    (graded T).IsPull (family T) (fib ((0 : ℂ) : OnePoint ℂ)) := by
  refine ⟨fun a b => (graded T).g a.1 b,
    fun a b i j c => ((graded T).holo a.1 b i j c).mono fun v hv => ⟨hv.1, hv.2.1.1, hv.2.2⟩, ?_⟩
  have k (i : Bool) (h : ((0 : ℂ) : OnePoint ℂ) ∈ dom i) : i = false := by
    cases i
    exacts [rfl, (h rfl).elim]
  rintro ⟨a, i⟩ b y ⟨ha, hi⟩ hb
  obtain rfl := k i hi
  obtain ⟨p₁, p₂, p₃⟩ := (graded T).trans a b y ⟨ha, hb⟩
  refine ⟨(graded T).tri a b y ⟨ha, hb⟩, ?_, fun b' h => (graded T).g_mul a b b' y ⟨⟨ha, hb⟩, h⟩, p₁, ?_, ?_⟩
  · rintro ⟨a', i⟩ ⟨ha', hi⟩
    obtain rfl := k i hi
    exact (graded T).g_mul a' a b y ⟨⟨ha', ha⟩, hb⟩
  · change _ = chg _ (dGram 0 1 (T.mid a y) (T.quot a y))
    rw [dGram_zero_one, ← (hT a y ha).1]
    exact p₂
  · change _ = chg _ ((0 * conj 0 + 1 * conj 1 : ℂ) • T.quot a y)
    rw [zero_mul, zero_add, map_one, mul_one, one_smul]
    exact p₃
end GlobalTheory.BcUnique.Deform
