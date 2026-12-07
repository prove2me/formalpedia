-- Prove2me | solution 1 for GlobalTheory.CoefUniq.exists_root_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:03:32.779382+00:00
-- url     : https://prove2.me/submissions/308f14d5-9d34-4f14-958b-39892c812b4d

import Mathlib
import Definitions.hex_91.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SignAtBasePlaceEqEmbedding
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjFormsRescale
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftVanishesSingleCoefficientOfKernelKills
import Definitions.hex_6e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StarMulSelfOfPair
import Theorems.hex_f1.hex_11.Thm_Formalism_L2_DIV_nabAtr_isLattice
import Theorems.hex_17.hex_19.Thm_GlobalTheory_CoefUniq_isIntegral_of_keeps
import Theorems.hex_cd.hex_a3.Thm_GlobalTheory_CoefUniq_mem_of_coords
import Theorems.hex_a3.hex_04.Thm_GlobalTheory_CoefUniq_pair_ne_zero
import Theorems.hex_70.hex_da.Thm_GlobalTheory_CoefUniq_pow_eq_one_of_cmMax
import Theorems.hex_6e.hex_50.Thm_GlobalTheory_CoefUniq_scalar_of_basis
import Theorems.hex_95.hex_97.Thm_GlobalTheory_CoefUniq_schur_scalar
import Theorems.hex_9a.hex_50.Thm_GlobalTheory_CoefUniq_star_mul_self_of_pair
import Theorems.hex_a3.hex_e5.Thm_GlobalTheory_GalLift_rescale_inj
import Theorems.hex_85.hex_e1.Thm_GlobalTheory_RepsCompare_isLattice_hLat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.CoefUniq
open GlobalTheory.CoefModel
theorem solution : ∀ (D : D7) (X : RealSide D) (c c₂ : ∀ j : Fin D.R.m, VV D.what₂.LL (FWT.lamV D j) →ₛₗ[D.what₂.embLL] (X.R.cV j).W), IsCoef X c → IsCoef X c₂ → ∀ j, ∃ (ζ : ℂ) (n : ℕ), n ≠ 0 ∧ ζ ^ n = 1 ∧ ∀ F, c₂ j F = ζ • c j F := by
  intro D X c c₂ hc hc₂ j
  obtain ⟨g, c0R, h⟩ := hc
  obtain ⟨g₂, c0R₂, h₂⟩ := hc₂
  obtain ⟨ζ, hζ⟩ := schur_scalar D (Vc D j) X.R.θ (X.R.cV j) (FWT.lamV D j) (c j) (c₂ j) X.char.models.inf
    (X.char.models.cV j) (h.mapL j) (h₂.mapL j)
  rcases subsingleton_or_nontrivial (VV D.what₂.LL (FWT.lamV D j)) with hs | hs
  · refine ⟨1, 1, one_ne_zero, one_pow _, fun F => ?_⟩
    rw [Subsingleton.elim F 0, map_zero, map_zero, smul_zero]
  obtain ⟨e, hrat, hco, hpa, hnab, -⟩ := h.coefL j X.A3.A.μ0
  obtain ⟨e₂, hrat₂, hco₂, hpa₂, hnab₂, -⟩ := h₂.coefL j X.A3.A.μ0

  have hφ : ∀ v, c j ((e₂.symm.trans e) v) = ζ • c j v := fun v =>
    (hco (e₂.symm v)).symm.trans ((hco₂ _).trans ((congrArg (c₂ j) (e₂.apply_symm_apply v)).trans (hζ v)))
  haveI : Nonempty _ := (bVV D.what₂.LL (FWT.lamV D j)).index_nonempty
  obtain ⟨a, hζa, ha⟩ := scalar_of_basis D.what₂.embLL (bVV D.what₂.LL (FWT.lamV D j)) (c j) (h.mapL j).2.1
    (e₂.symm.trans e).toLinearMap ζ hφ
  have hea : ∀ x, e x = a • e₂ x := fun x =>
    (congrArg e (e₂.symm_apply_apply x)).symm.trans (ha (e₂ x))
  haveI := e.toEquiv.nontrivial
  obtain ⟨i0⟩ := (X.A3.A.MtCSD j X.A3.A.μ0).bV.index_nonempty
  have hx0 := (X.A3.A.MtCSD j X.A3.A.μ0).bV.ne_zero i0
  have hy0 : e₂ ((X.A3.A.MtCSD j X.A3.A.μ0).bV i0) ≠ 0 := fun h0 => hx0 (e₂.injective (h0.trans (map_zero e₂).symm))
  have hm : a ∈ Formalism.DivisionValues.cmMax D.what₂.LL :=
    mem_of_coords _ (bVV D.what₂.LL (FWT.lamV D j)) a hy0 (fun k => hea _ ▸ hrat i0 k) (hrat₂ i0)
  have hs : star a * a = 1 := by
    have hinj := GlobalTheory.GalLift.rescale_inj _ D.what₂.embLL _ (X.R.B.L j X.A3.A.μ0).pres.coef_li
    have hp0 := pair_ne_zero D.what₂.embLL _ hinj _ (X.R.B.L j X.A3.A.μ0).pres.coef_pair hx0
    refine star_mul_self_of_pair _ a ((hpa₂ _ _).trans_ne hp0) ?_
    rw [← hea, hpa, hpa₂]
  have hi : IsIntegral ℤ a := by
    obtain ⟨cl, -⟩ := ((X.R.B.L j X.A3.A.μ0).pres.reps 1).exists
    have hL := nabAtr_isLattice (labLL D) (FWT.lamV D j) _
      (GlobalTheory.RepsCompare.isLattice_hLat (Vc D j) ((X.R.B.L j X.A3.A.μ0).pres.y cl))
    refine isIntegral_of_keeps _ (fun h0 => ?_) hL.fg a (fun n hn => ?_)
    · have h1 := hL.span_eq_top
      rw [h0, Submodule.bot_coe, Submodule.span_zero_singleton] at h1
      exact bot_ne_top h1
    · rw [← hnab₂ cl] at hn
      obtain ⟨m, hm, rfl⟩ := hn
      rw [← hnab cl]
      exact ⟨m, hm, hea m⟩
  obtain ⟨n, hn, han⟩ := pow_eq_one_of_cmMax hm hs hi
  exact ⟨ζ, n, hn, by rw [← hζa, ← map_pow, han, map_one], hζ⟩
