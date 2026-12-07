-- Prove2me | solution 1 for GlobalTheory.SecForm.extTrace_midIn_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:26:58.024054+00:00
-- url     : https://prove2.me/submissions/f0786f35-550a-49bc-b3dd-693bee945a90

import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
import Definitions.hex_07.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceChartIndep
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_d0.hex_71.Thm_GlobalTheory_FlagBundle_Par_mono
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_FlagBundle_Par_one
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_HermFrame_extTrace_chg
import Theorems.hex_64.hex_cf.Thm_GlobalTheory_HermFrame_extTrace_congr
import Theorems.hex_f3.hex_75.Thm_GlobalTheory_IsAdicFamily_of_le
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_94.hex_d0.Thm_GlobalTheory_PPAS_RiemannData_posDef
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_85.hex_e9.Thm_GlobalTheory_SecForm_holo_gIn
import Theorems.hex_b6.hex_5e.Thm_GlobalTheory_SecForm_isOpen_chartSet
import Theorems.hex_3b.hex_a0.Thm_GlobalTheory_SecForm_isPosFrame_midIn
import Theorems.hex_2c.hex_e0.Thm_GlobalTheory_SecForm_trans_eventually
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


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
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.SecForm
namespace GlobalTheory.SecForm
theorem _root_.solution {M : Type} [TopologicalSpace M] {n : ℕ} {A : HolAtlas M n} (T : HermSeq A 1 1)
    (a b : T.κ) (i : A.ι) {v : V n} (hv : v ∈ chartSet T a i ∩ chartSet T b i) :
    extTrace (midIn T a i) v = extTrace (midIn T b i) v := by
  have hh := trans_eventually T a b i hv
  have e : midIn T b i =ᶠ[𝓝 v] fun w => chg (gIn T a b i w) (midIn T a i w) := hh.mono fun w hw => hw.2.2.1
  have hK : MContDiffAt 1 (midIn T a i) v := (isPosFrame_midIn T a i).isHermFrame.one hv.1
  have hp : ∀ᶠ x in 𝓝 v, (midIn T a i x).PosDef :=
    mem_of_superset ((isOpen_chartSet T a i).mem_nhds hv.1) fun x hx => (isPosFrame_midIn T a i).posDef x hx
  have hg := holo_gIn T a b i hv
  have hA : MContDiffAt 1 (gIn T a b i) v := hg.1.of_le (by norm_cast)
  have hA0 : ∀ η, mdbar (gIn T a b i) v η = 0 := hg.2.self_of_nhds
  have ht : ∀ᶠ x in 𝓝 v, (gIn T a b i x).toBlocks₂₁ = 0 := hh.mono fun w hw => hw.2.2.2.2
  have hu : IsUnit (gIn T a b i v).det := by
    have ha : (A.e i).symm v ∈ T.U a := hv.1.2
    have hb : (A.e i).symm v ∈ T.U b := hv.2.2
    have h1 : T.g a b ((A.e i).symm v) * T.g b a ((A.e i).symm v) = 1 := by
      rw [T.g_mul a b a _ ⟨⟨ha, hb⟩, ha⟩, T.g_self a _ ha]
    exact Matrix.isUnit_det_of_right_inverse h1
  rw [extTrace_congr e, extTrace_chg hK hp hA hu hA0 ht]
end GlobalTheory.SecForm
