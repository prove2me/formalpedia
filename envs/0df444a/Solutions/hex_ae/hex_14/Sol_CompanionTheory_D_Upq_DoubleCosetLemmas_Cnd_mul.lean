-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Cnd.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:16:06.841938+00:00
-- url     : https://prove2.me/submissions/49702e06-c797-4dbc-892f-12b39f86716f

import Definitions.hex_92.hex_ca.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocSets
import Definitions.hex_1a.hex_10.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_LocLaw
import Theorems.hex_ab.hex_81.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_IntM_add
import Theorems.hex_af.hex_dc.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_UnM_mul
import Theorems.hex_26.hex_5e.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_un_add_sm
import Theorems.hex_bb.hex_61.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_IntM_mul
import Theorems.hex_0e.hex_81.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_IntM_mul_sm
import Theorems.hex_74.hex_8c.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_SmM_add
import Theorems.hex_c8.hex_6e.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_SmM_int
import Theorems.hex_47.hex_6e.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_SmM_mul_int
import Theorems.hex_12.hex_21.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_bAA_mul
import Theorems.hex_30.hex_79.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_bAD_mul
import Theorems.hex_eb.hex_1e.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_bDA_mul
import Theorems.hex_75.hex_33.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_bDD_mul
import Theorems.hex_a7.hex_1f.Thm_CompanionTheory_D_Upq_DoubleCosetLemmas_unitCharExtendedByZero_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.LFun GlobalTheory.CompanionTheory.Ipf.Val MeasureTheory
open GlobalTheory.CompanionTheory.QL (bAA bAD bDA bDD chi0 pEl instMeasMat)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {r d c : ℕ}
  {δ : (Cv v)ˣ →* ℂˣ}
namespace CompanionTheory.D.Upq.DoubleCosetLemmas
namespace Cnd
theorem _root_.solution (hδ : IsTame v δ) {e : ℕ} {x : Matrix (Fin (r + e)) (Fin (r + d)) (Cv v)}
    {y : Matrix (Fin (r + d)) (Fin (r + c)) (Cv v)} (hx : Cnd x) (hy : Cnd y) :
    Cnd (x * y) ∧ chi0 δ (bAA (x * y)).det = chi0 δ (bAA x).det * chi0 δ (bAA y).det := by
  have h := un_add_sm hδ (hx.1.mul hy.1) (hx.2.2.1.mul_sm hy.2.1)
  rw [Cnd, bAA_mul, bDA_mul, bAD_mul, bDD_mul, h.2, det_mul, unitCharExtendedByZero_mul]
  exact ⟨⟨h.1, (hx.2.1.mul_int hy.1.1).add (hx.2.2.2.mul_sm hy.2.1),
    (hx.1.1.mul hy.2.2.1).add (hx.2.2.1.mul hy.2.2.2),
    (hx.2.1.int.mul hy.2.2.1).add (hx.2.2.2.mul hy.2.2.2)⟩, rfl⟩
end Cnd
end CompanionTheory.D.Upq.DoubleCosetLemmas
