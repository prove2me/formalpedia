-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.IndexUAAux.step1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:59:08.449665+00:00
-- url     : https://prove2.me/submissions/b1d49924-282e-4f70-a47d-99dd5b5d9dfb

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Definitions.hex_d8.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_IndexUA
import Theorems.hex_68.hex_c1.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_relIndex_transfer
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_94.hex_2b.Thm_GlobalTheory_CompanionTheory_DomGLVal_diag_data
import Theorems.hex_1b.hex_ad.Thm_GlobalTheory_CompanionTheory_DomGLVal_low_mem
import Theorems.hex_49.hex_84.Thm_GlobalTheory_CompanionTheory_DomGLVal_mem_IwGL_iff
import Theorems.hex_a9.hex_06.Thm_GlobalTheory_CompanionTheory_DomGLVal_ratio_le
import Theorems.hex_42.hex_96.Thm_GlobalTheory_CompanionTheory_DomGLVal_v_le_of_ordL_le
import Theorems.hex_14.hex_90.Thm_GlobalTheory_CompanionTheory_DomGLVal_val_inv_diag
import Theorems.hex_b0.hex_3f.Thm_GlobalTheory_CompanionTheory_DomGLVal_valuation_triple_mul_lt_one
import Theorems.hex_34.hex_7f.Thm_GlobalTheory_CompanionTheory_IwGLV_fact_up
import Theorems.hex_d5.hex_7a.Thm_GlobalTheory_CompanionTheory_IwGLV_mem_IwGL_iff
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_03.hex_bd.Thm_GlobalTheory_LGrp_mem_borelU_U
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_16.hex_04.Thm_PositivityTheory_SphericalProduct_iwahori_u
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.BCT GlobalTheory.BorelUMod GlobalTheory.LGrp
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
theorem _root_.solution [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q : ℕ} (hU : IsUnramInv ϖ σ q) (t : GU σ n)
    (ht : PositivityTheory.SphericalProduct.IsDiagM (t : GL (Fin n) L))
    (hdom : ∀ i j : Fin n, i ≤ j → ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) j j) ≤
      ordL (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i i)) :
    ((PositivityTheory.SphericalProduct.IwU σ n).map (MulAut.conj t).toMonoidHom).relIndex (PositivityTheory.SphericalProduct.IwU σ n) =
      ((PositivityTheory.SphericalProduct.IwU σ n).map (MulAut.conj t).toMonoidHom).relIndex
        (PositivityTheory.SphericalProduct.IwU σ n ⊓ (borelU σ n).U) := by
  obtain ⟨D, hJ, hN, hNm, hT⟩ := PositivityTheory.SphericalProduct.iwahori_u L ϖ σ q hU n
  obtain ⟨d, hTd, hTne⟩ : ∃ d : Fin n → L, ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
      Matrix.diagonal d ∧ ∀ i, d i ≠ 0 := ⟨_, GlobalTheory.CompanionTheory.DomGLVal.diag_data ht⟩
  have hdom' : ∀ i j : Fin n, i ≤ j → ordL (d j) ≤ ordL (d i) := fun i j hij => by
    have h1 := hdom i j hij
    rwa [hTd, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h1
  have hTinv : ((((t : GL (Fin n) L))⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
      Matrix.diagonal (fun i => (d i)⁻¹) := GlobalTheory.CompanionTheory.DomGLVal.val_inv_diag hTne hTd
  have hmap : ∀ z : GU σ n, t⁻¹ * z * t ∈ PositivityTheory.SphericalProduct.IwU σ n →
      z ∈ (PositivityTheory.SphericalProduct.IwU σ n).map (MulAut.conj t).toMonoidHom := fun z hz =>
    (Subgroup.mem_map).2 ⟨_, hz, show t * (t⁻¹ * z * t) * t⁻¹ = z by group⟩
  refine relIndex_transfer inf_le_left fun x hx => ?_
  rw [← hJ] at hx
  obtain ⟨c, hc, b, hb, a, ha, rfl⟩ := D.fact_up x hx
  have hc' := Subgroup.mem_inf.1 hc
  have hb' := Subgroup.mem_inf.1 hb
  have ha' := Subgroup.mem_inf.1 ha
  have hcJ : c ∈ PositivityTheory.SphericalProduct.IwU σ n := hJ ▸ hc'.1
  have hbJ : b ∈ PositivityTheory.SphericalProduct.IwU σ n := hJ ▸ hb'.1
  have haJ : a ∈ PositivityTheory.SphericalProduct.IwU σ n := hJ ▸ ha'.1
  have hbT : t⁻¹ * b * t = b := by
    obtain ⟨db, hBd, -⟩ : ∃ db : Fin n → L, ((b : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
        Matrix.diagonal db ∧ ∀ i, db i ≠ 0 := ⟨_, GlobalTheory.CompanionTheory.DomGLVal.diag_data ((hT b).1 hb'.2)⟩
    apply Subtype.ext
    apply Units.ext
    show ((((t : GL (Fin n) L))⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) *
        ((b : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
      ((b : GL (Fin n) L) : Matrix (Fin n) (Fin n) L)
    rw [hTinv, hBd, hTd, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_comm (d i)⁻¹ (db i), mul_assoc, inv_mul_cancel₀ (hTne i), mul_one]
  have haI : ((a : GL (Fin n) L)) ∈ PositivityTheory.SphericalProduct.IwGL L n := haJ
  have hInt := (GlobalTheory.CompanionTheory.DomGLVal.mem_IwGL_iff _).1 haI
  have hg : PositivityTheory.SphericalProduct.IsLowUniM (a : GL (Fin n) L) := (hNm a).1 ha'.2
  have hg' : PositivityTheory.SphericalProduct.IsLowUniM ((a : GL (Fin n) L))⁻¹ :=
    (hNm a⁻¹).1 (Subgroup.mem_inf.1 ((D.J ⊓ D.Nm).inv_mem ha)).2
  have hratio : ∀ i j : Fin n, j < i → Valued.v ((d i)⁻¹) * Valued.v (((d j)⁻¹)⁻¹) ≤ 1 := by
    intro i j hji
    have h1 := GlobalTheory.CompanionTheory.DomGLVal.v_le_of_ordL_le (hTne i) (hTne j) (hdom' j i hji.le)
    have h2 := GlobalTheory.CompanionTheory.DomGLVal.ratio_le (hTne i) h1
    rw [inv_inv, mul_comm]
    exact h2
  have hlow := GlobalTheory.CompanionTheory.DomGLVal.low_mem (s := ((t : GL (Fin n) L))⁻¹) (e := fun i => (d i)⁻¹)
    (fun i => inv_ne_zero (hTne i)) hTinv hg hg'
    (fun i j hji => GlobalTheory.CompanionTheory.DomGLVal.valuation_triple_mul_lt_one (hratio i j hji) (hInt.1.2 i j hji))
    (fun i j hji => GlobalTheory.CompanionTheory.DomGLVal.valuation_triple_mul_lt_one (hratio i j hji) (hInt.2.2 i j hji))
  have hta : t⁻¹ * a * t ∈ PositivityTheory.SphericalProduct.IwU σ n := by
    have e : (((t⁻¹ * a * t : GU σ n)) : GL (Fin n) L) =
        ((t : GL (Fin n) L))⁻¹ * (a : GL (Fin n) L) * (((t : GL (Fin n) L))⁻¹)⁻¹ := by
      rw [inv_inv]
      rfl
    show (((t⁻¹ * a * t : GU σ n)) : GL (Fin n) L) ∈ PositivityTheory.SphericalProduct.IwGL L n
    rw [e]
    exact hlow.1
  refine ⟨c, Subgroup.mem_inf.2 ⟨hcJ, (GlobalTheory.LGrp.mem_borelU_U σ n c).2 ((hN c).1 hc'.2)⟩, b * a,
    hmap _ ?_, mul_assoc c b a⟩
  have e2 : t⁻¹ * (b * a) * t = (t⁻¹ * b * t) * (t⁻¹ * a * t) := by group
  rw [e2, hbT]
  exact (PositivityTheory.SphericalProduct.IwU σ n).mul_mem hbJ hta
end PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
