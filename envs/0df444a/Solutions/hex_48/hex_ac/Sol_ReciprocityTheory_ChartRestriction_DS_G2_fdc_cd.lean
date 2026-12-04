-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.fdc_cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:09:19.950632+00:00
-- url     : https://prove2.me/submissions/c631b46f-1716-4b7f-b9c1-b597acb7c97f

import Definitions.hex_cc.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_FormalDegreeG2_ThmFD
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer
import Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
import Definitions.hex_62.hex_ae.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_FormalDegreeG2_FdConsA
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_9e.hex_78.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_FormalDegreeG2_ExistsHilbertRepOfPsi
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_86.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_FormalDegreeG2_FdCons
import Theorems.hex_77.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_G2_anyF
import Theorems.hex_af.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_G2_exists_hilbert_rep_of_psi
import Theorems.hex_c9.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_G2_fdcD_eq
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_G2_fdcGood_of_isDS
import Theorems.hex_41.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_G2_fdc_model
import Theorems.hex_7e.hex_71.Thm_ReciprocityTheory_ChartRestriction_DS_G2_fdc_stdGap
import Theorems.hex_a0.hex_82.Thm_ReciprocityTheory_ChartRestriction_DS_G2_fdc_step
import Theorems.hex_1c.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_G2_fdc_w_ne
import Theorems.hex_4c.hex_c2.Thm_ReciprocityTheory_ChartRestriction_DS_G2_gap_lamT
import Theorems.hex_50.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_G2_isDS_sigLam
import Theorems.hex_08.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_G2_isHCParam_lamT
import Theorems.hex_aa.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_G2_thmFD
import Theorems.hex_2b.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists
import Theorems.hex_0b.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_b3
import Theorems.hex_01.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_anyF
import Theorems.hex_dd.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_exp_pmat_inUJ
import Theorems.hex_67.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_isDS_sigLam
import Theorems.hex_4b.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_psM_exp_pmat
import Theorems.hex_c4.hex_10.Thm_ReciprocityTheory_ChartRestriction_DS_psiM_exp_pmat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution {ε : Fin n → Bool} (hp : 1 ≤ pOf ε) (hq : 1 ≤ qOf ε) {lam : Fin n → ℝ} (hlam : IsHCParam lam)
    {h : ℝ} (hgap : GapAtLeast ε lam h) (hh : thrS ε + 1 < h) : fdcD ε lam = dimVlam lam := by
  have hgt : ∀ t : ℕ, GapAtLeast ε (lamT lam t) h := fun t a b hab =>
    le_trans (by linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]) (gap_lamT hlam.1 hgap t a b hab)
  have hct := isHCParam_lamT hlam
  have hT : ∀ t : ℕ, Nonempty (KType ε (lowK ε (lamT lam t))) := fun t => HW.kType_exists ε _ (hct t)
  let T : ∀ t : ℕ, KType ε (lowK ε (lamT lam t)) := fun t => Classical.choice (hT t)
  choose m hm hP using fun t => fdc_model hp hq (hct t) (hgt t) hh (T t)
  have hsg : ∀ t, StdGap ε (lamT lam t) := fun t => fdc_stdGap (hct t) (hgt t) hh
  have hDS : ∀ t, Formalism.MainNotions.S.IsDS ε (lamT lam t) (sigLam ε (PsiM (T t) (m t)) (T t).w) :=
    fun t => isDS_sigLam (hsg t) (hP t) (fdc_w_ne (T t))
  choose j hj1 hj2 hj3 hj4 using fun t => anyF (hDS t) (hsg t) (hP t)
  refine thmFD Lap.Base.b3 hp hq hlam hgap hh (fdcD ε) (fdc_step hp hq hh)
    (fun t => ↥(Hlam ε (PsiM (T t) (m t)) (T t).w)) (fun t => sigLam ε (PsiM (T t) (m t)) (T t).w) T j ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun t => ⟨(hDS t).2.2.1, hj1 t, hj2 t, fun z => ?_⟩
    rw [hj4 t _ (exp_pmat_inUJ z), psiM_exp_pmat, psM_exp_pmat (hm t)]
  · refine Filter.Eventually.of_forall fun t => ?_
    obtain ⟨H', i1, i2, σ', w', hsm, heq⟩ := exists_hilbert_rep_of_psi n ε (lamT lam t) (T t) _ (hsg t) (hP t)
    refine ⟨H', i1, i2, σ', w', hsm, fun z => ?_⟩
    rw [heq _ (exp_pmat_inUJ z), psiM_exp_pmat, psM_exp_pmat (hm t)]
  · refine Filter.Eventually.of_forall fun t => ?_
    obtain ⟨d, hd⟩ := fdcGood_of_isDS (hDS t)
    rw [fdcD_eq (hct t) (hgt t) hh ⟨_, inferInstance, inferInstance, _, hDS t, hd⟩]
    exact hd
end ReciprocityTheory.ChartRestriction.DS.G2
