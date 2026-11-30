-- Prove2me | solution 1 for GlobalTheory.TruncDiag.diag_of_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:15:25.933776+00:00
-- url     : https://prove2.me/submissions/f3b998be-6945-4457-834f-a3d47bc8abcc

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLines
import Definitions.hex_94.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRescaleEigenSeriesZero
import Definitions.hex_bf.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveOfSpan
import Theorems.hex_d3.hex_74.Thm_GlobalTheory_TruncDiag_mem_of_gens
import Theorems.hex_ef.hex_a9.Thm_GlobalTheory_TruncDiag_tr_eq_zero
import Theorems.hex_35.hex_ec.Thm_GlobalTheory_TruncDiag_tr_surjective
import Theorems.hex_d8.hex_81.Thm_GlobalTheory_TruncDiag_tr_opD_congr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4c.hex_d8.Thm_GlobalTheory_exists_rescale_eigen_series
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.SenLines GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen TensorProduct
open GlobalTheory GlobalTheory.TruncDiag
namespace GlobalTheory.TruncDiag
theorem _root_.solution {F Q : Type} [Field F] [AddCommGroup Q] [Module F Q] (r m : ℕ) (p : F⟦X⟧) (χ : F)
    (κ : Fin r → F) (hp : constantCoeff p ≠ 0) (hχ0 : χ ≠ 0) (hχ : ∀ k : ℕ, 0 < k → χ ^ k ≠ 1)
    (hκ : ∀ u, κ u ≠ 0) (f : Q →ₗ[F] Q) (Ψ : Q →ₗ[F] (Fin r × Fin m → F)) (hΨ : Function.Bijective Ψ)
    (hI : ∀ q, ∃ y, Ψ q = tr F r m y ∧ Ψ (f q) = tr F r m (opD p χ κ y)) :
    DiagWith f ((Finset.univ : Finset (Fin r × Fin m)).val.map
      fun x => (κ x.1 * χ ^ (x.2 : ℕ) - 1) / constantCoeff p) := by
  classical
  choose hs hs0 hseq using fun (u : Fin r) (n : ℕ) =>
    GlobalTheory.exists_rescale_eigen_series p χ (κ u) n hp (hκ u) hχ0 hχ
  have hsu : ∀ u n, IsUnit (hs u n) := fun u n => by
    rw [isUnit_iff_constantCoeff, hs0]; exact isUnit_one
  obtain ⟨ys, hys⟩ : ∃ ys : Fin r × Fin m → (Fin r → F⟦X⟧),
      ys = fun x => Pi.single x.1 ((X : F⟦X⟧) ^ (x.2 : ℕ) * hs x.1 x.2) := ⟨_, rfl⟩
  have hopD : ∀ x, opD p χ κ (ys x) = ((κ x.1 * χ ^ (x.2 : ℕ) - 1) / constantCoeff p) • ys x := by
    intro x
    funext v
    show p⁻¹ * (C (κ v) * rescale χ (ys x v) - ys x v)
      = ((κ x.1 * χ ^ (x.2 : ℕ) - 1) / constantCoeff p) • ys x v
    rw [hys]
    by_cases hv : v = x.1
    · subst hv
      simp only [Pi.single_eq_same]
      rw [hseq, smul_eq_C_mul]
      linear_combination (C ((κ x.1 * χ ^ (x.2 : ℕ) - 1) / constantCoeff p) *
        ((X : F⟦X⟧) ^ (x.2 : ℕ) * hs x.1 x.2)) * PowerSeries.inv_mul_cancel p hp
    · simp only [Pi.single_eq_of_ne hv, map_zero, mul_zero, sub_zero, smul_zero]
  have hspan : ⊤ ≤ Submodule.span F (Set.range fun x => tr F r m (ys x)) := by
    intro t _
    obtain ⟨y, rfl⟩ := tr_surjective F r m t
    refine mem_of_gens (S := F) m hs hsu
      ((Submodule.span F (Set.range fun x => tr F r m (ys x))).comap (tr F r m)) ?_ ?_ y
    · intro y hy
      rw [Submodule.mem_comap, (tr_eq_zero y).mpr hy]
      exact Submodule.zero_mem _
    · intro k n hn
      rw [Submodule.mem_comap]
      exact Submodule.subset_span ⟨(k, ⟨n, hn⟩), by rw [hys]⟩
  have hcard : Fintype.card (Fin r × Fin m) = Module.finrank F (Fin r × Fin m → F) :=
    (Module.finrank_fintype_fun_eq_card F).symm
  obtain ⟨bW, hbW⟩ : ∃ bW : Module.Basis (Fin r × Fin m) F (Fin r × Fin m → F),
      ⇑bW = fun x => tr F r m (ys x) :=
    ⟨basisOfTopLeSpanOfCardEqFinrank _ hspan hcard, coe_basisOfTopLeSpanOfCardEqFinrank _ _ _⟩
  obtain ⟨Ψe, hΨe⟩ : ∃ Ψe : Q ≃ₗ[F] (Fin r × Fin m → F), ⇑Ψe = ⇑Ψ :=
    ⟨LinearEquiv.ofBijective Ψ hΨ, rfl⟩
  refine ⟨r * m, (bW.map Ψe.symm).reindex finProdFinEquiv,
    fun j => (κ (finProdFinEquiv.symm j).1 * χ ^ ((finProdFinEquiv.symm j).2 : ℕ) - 1) / constantCoeff p,
    ?_, ?_⟩
  · intro j
    simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, hbW]
    apply hΨ.1
    obtain ⟨y, hy1, hy2⟩ := hI (Ψe.symm (tr F r m (ys (finProdFinEquiv.symm j))))
    have hq : Ψ (Ψe.symm (tr F r m (ys (finProdFinEquiv.symm j))))
        = tr F r m (ys (finProdFinEquiv.symm j)) := by
      rw [← hΨe]; exact Ψe.apply_symm_apply _
    rw [hy2, map_smul, hq, tr_opD_congr p χ κ y _ (hy1.symm.trans hq), hopD, map_smul]
  · have he : (Finset.univ : Finset (Fin (r * m))).val.map finProdFinEquiv.symm
        = (Finset.univ : Finset (Fin r × Fin m)).val := by
      exact Multiset.map_univ_val_equiv (finProdFinEquiv (m := r) (n := m)).symm
    rw [← he, Multiset.map_map]
    rfl
end GlobalTheory.TruncDiag
