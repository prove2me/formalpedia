-- Prove2me | solution 2 for GlobalTheory.HWL.IoLayer.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:56:33.811596+00:00
-- url     : https://prove2.me/submissions/321911af-8b7a-4f43-babd-cd09ff50bc06

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Definitions.hex_ac.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichPow
import Theorems.hex_67.hex_8d.Thm_P2M_GlobalTheory_HWL_IoLayer_sepRA__1c726794c691
import Theorems.hex_d1.hex_85.Thm_GlobalTheory_HWL_IoLayer_teich_pow
import Theorems.hex_81.hex_d5.Thm_P2M_GlobalTheory_HWL_IoLayer____X_eq_14488bd3747f
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_Cyc_exists_integral_cyclotomicChar
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_1f.hex_aa.Thm_GlobalTheory_ExpImage_io_zl
import Theorems.hex_49.hex_8e.Thm_GlobalTheory_HWL_IoLayer_actT_tilt
import Theorems.hex_46.hex_31.Thm_GlobalTheory_HWL_IoLayer_assemble
import Theorems.hex_60.hex_a8.Thm_GlobalTheory_HWL_IoLayer_cst_apply
import Theorems.hex_a5.hex_2e.Thm_GlobalTheory_HWL_IoLayer_gRA_teich
import Theorems.hex_61.hex_99.Thm_GlobalTheory_HWL_IoLayer_inclR_gRA
import Theorems.hex_cd.hex_ea.Thm_GlobalTheory_HWL_IoLayer_io_binomial
import Theorems.hex_33.hex_f1.Thm_GlobalTheory_HWL_IoLayer_io_zl
import Theorems.hex_3b.hex_bf.Thm_GlobalTheory_HWL_IoLayer_isUnit_inclR
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_HWL_IoLayer_let_exists
import Theorems.hex_20.hex_27.Thm_GlobalTheory_HWL_IoLayer_sigma_root
import Theorems.hex_6f.hex_5e.Thm_GlobalTheory_HWL_IoLayer_tilt_pow
import Theorems.hex_b1.hex_a7.Thm_GlobalTheory_HWL_IoLayer_tmul_sub_one
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_91.hex_39.Thm_GlobalTheory_MemLoc_exists_isTiltOf
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_1f.hex_6c.Thm_GlobalTheory_UnramIdem_exists_prod_hom
import Theorems.hex_36.hex_65.Thm_GlobalTheory_UnramIdem_tilt_pow
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_6d.hex_74.Thm_P2M_GlobalTheory_Cyc__root_ne_one_939f020ee850
import Theorems.hex_7d.hex_10.Thm_P2M_GlobalTheory_HWL_IoLayer__RA_teich_4349a93de74f
import Theorems.hex_95.hex_5d.Thm_P2M_GlobalTheory_HWL_IoLayer__root_ne_one_2fc2ce950db8
import Theorems.hex_63.hex_40.Thm_P2M_GlobalTheory_HWL_IoLayer__root_sub_not_unit_845d4fe65a1f
import Theorems.hex_dc.hex_58.Thm_P2M_GlobalTheory_HWL_IoLayer_comm___883c3623f9fd
import Theorems.hex_0e.hex_a6.Thm_P2M_GlobalTheory_HWL_IoLayer_comm___baca2cd3eef3
import Theorems.hex_32.hex_27.Thm_P2M_GlobalTheory_HWL_IoLayer_inclR__RA_510919701eaf
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoLayer
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
set_option maxHeartbeats 1000000
namespace GlobalTheory.HWL.IoLayer
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ), ∃ I : IoS AI R, IoW I := by
  intro l _ P AI K s LL hG Γ R
  haveI := (P.PD K).finK₀
  haveI : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨u, hu, huniq⟩ := GlobalTheory.UnramIdem.exists_prod_hom l P K s LL hG Γ.emb Γ.emb_bij
  have he := εroot_sub_not_unit AI s
  haveI := (GlobalTheory.HWL.TensorWitt.main l LL).2.2.2.2 _ he
  obtain ⟨io, hπ, hc⟩ := let_exists
    ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l (AI.εroot s) - 1) : RA LL) u
  have hπ' := hπ.trans (tmul_sub_one LL _)
  have h0 : R.φ₀ X = (1 + X) ^ l - 1 := by rw [R.φ₀_X, R.q₀_def, P.PD_p]
  have h1 : io.comp (letφ R.φ₀) = (φRA LL).comp io := by
    have ht := teich_pow LL (AI.εroot s)
    have he' : ¬ IsUnit (AI.εroot s ^ l - 1) := fun h => he (by
      rw [← geom_sum_mul] at h
      exact isUnit_of_mul_isUnit_right h)
    refine comm_φ l R.φ₀ h0 io u hc (φRA LL) _ hπ' ((φRA_teich LL _).trans ht) ?_
      (sepRA' LL _ he' _ ht)
    refine huniq _ _ _ fun c m hm hl hcm o ho => ?_
    obtain ⟨xb, hxb⟩ := GlobalTheory.MemLoc.exists_isTiltOf (c : Om l) m hm hl hcm
    have e1 := hu c m hm hl hcm xb hxb o ho
    have e2 := hu (c ^ l) m hm hl
      (by rw [SubmonoidClass.coe_pow, ← pow_mul, mul_comm, pow_mul, hcm, one_pow]) (xb ^ l)
      (tilt_pow hxb l) (shift _ _ o) (fun i => by
        have := DFunLike.congr_fun (Γ.emb_σ (i - 1)) c
        rw [sub_add_cancel, AlgHom.comp_apply, sigma_root K c m hm hl hcm] at this
        rw [this]
        exact ho (i - 1))
    exact e2.trans ((congrArg (φRA LL) e1).trans (φRA_teich LL xb)).symm
  have h2 : ∀ g : ↥(GK K), io.comp (letγ (R.γ₀ (Γ.resΓ g))) = (gRA AI LL (g : GQ l)).comp io := by
    intro g
    obtain ⟨χ, hχ, -⟩ := GlobalTheory.Cyc.exists_integral_cyclotomicChar l P
    obtain ⟨⟨io0, hio0, -⟩, -⟩ := GlobalTheory.Cyc.IoMap.main l _ he
    have he' : ¬ IsUnit (AI.actT g (AI.εroot s) - 1) := fun h => he (by
      have := h.map (AI.actT g).symm
      rwa [map_sub, map_one, RingEquiv.symm_apply_apply] at this)
    have e0 := (io_zl LL _ _ he io hπ io0 hio0 (binomialSeries ℤ_[l] (χ g : ℤ_[l]))).trans
      (congrArg (fun w : Ainf l => ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] w : RA LL))
        (io_binomial AI s g _ (hχ g) io0 hio0))
    refine comm_γ _ _ (γ₀_X_eq R g _ (hχ g)) io u hc (gRA AI LL g) _ _ hπ' e0 (gRA_teich AI LL g _) ?_
      (sepRA' LL _ he' _ rfl)
    refine huniq _ _ _ fun c m hm hl hcm o ho => ?_
    obtain ⟨xb, hxb⟩ := GlobalTheory.MemLoc.exists_isTiltOf (c : Om l) m hm hl hcm
    have e1 := hu c m hm hl hcm xb hxb o ho
    have e2 := actT_tilt AI g c (g.2 ⟨c, c.2.1⟩) m hm hl xb hxb
    have e3 := gRA_teich AI LL g xb
    rw [e2] at e3
    exact e1.trans ((congrArg (gRA AI LL g) e1).trans e3).symm
  obtain ⟨I, hI⟩ := assemble R (inclR LL) (φRW LL) (fun g : ↥(GK K) => AI.gRW LL (g : GQ l)) _
    (φRA LL) (fun g : ↥(GK K) => gRA AI LL (g : GQ l)) (inclR_φRA LL) (fun g => inclR_gRA AI LL g)
    (by rw [P.PD_p]; exact (GlobalTheory.HWL.TensorWitt.main l LL).1) io hπ
    (isUnit_inclR LL _ (εroot_ne_one AI s)) h1 h2
  refine ⟨I, fun c m hm hl hcm xb hxb o ho => ?_⟩
  rw [hI, ← cst_apply, hc]
  exact hu c m hm hl hcm xb hxb o ho
end GlobalTheory.HWL.IoLayer
