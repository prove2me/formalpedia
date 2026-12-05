-- Prove2me | solution 1 for Formalism.L2.SG.Closed.volume_determined
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:23:52.698405+00:00
-- url     : https://prove2.me/submissions/72795404-6f35-4afd-bc84-fb736308f22e

import Definitions.hex_97.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolIdxFinP
import Definitions.hex_91.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlkOfOfPtEntry
import Definitions.hex_25.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerLatticeCoordinatesOf
import Definitions.hex_ff.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LatBAsm
import Definitions.hex_be.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolOne3CHolds
import Definitions.hex_72.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_VolumeDeterminedOfChart
import Theorems.hex_8e.hex_2e.Thm_Bl_general_b_fact_right_bis_other_goal1
import Theorems.hex_00.hex_66.Thm_Formalism_L2_SG_NGCut_StabilizerCovolume_covolOne3C_holds
import Theorems.hex_04.hex_6c.Thm_Formalism_L2_SG_Pf_BlockPermutation_X_of_st
import Theorems.hex_f9.hex_12.Thm_Formalism_L2_SG_Pf_BlockPermutation_conj_apply
import Theorems.hex_24.hex_98.Thm_Formalism_L2_SG_Pf_BlockPermutation_cv_ne
import Theorems.hex_49.hex_d0.Thm_Formalism_L2_SG_Pf_BlockPermutation_pinv_inj
import Theorems.hex_70.hex_5c.Thm_Formalism_L2_SG_Pf_BlockPermutation_pval_eq_blk
import Theorems.hex_eb.hex_d6.Thm_Formalism_L2_SG_Pf_StabIntCong_absNorm_ddI_ne_zero
import Theorems.hex_0e.hex_71.Thm_Formalism_L2_SG_Pf_StabIntCong_clear_den
import Theorems.hex_0a.hex_98.Thm_Formalism_L2_SG_Pf_StabIntCong_conj_mem_qq
import Theorems.hex_27.hex_15.Thm_Formalism_L2_SG_Pf_StabIntCong_gS_mem_qqE
import Theorems.hex_3d.hex_ff.Thm_Formalism_L2_SG_Pf_StabIntCong_intE_iff
import Theorems.hex_36.hex_16.Thm_Formalism_L2_SG_Pf_StabIntCong_mem_Sint_iff
import Theorems.hex_5a.hex_41.Thm_Formalism_L2_SG_Pf_StabIntCong_mem_dd_of_int
import Theorems.hex_e8.hex_fd.Thm_Formalism_L2_SG_Pf_StabIntCong_mem_qd_of_qq
import Theorems.hex_f8.hex_4b.Thm_Formalism_L2_SG_Pf_StabIntCong_mul_mem_one_FI
import Theorems.hex_28.hex_83.Thm_Formalism_L2_SG_Pf_StabIntCong_mul_mem_qq
import Theorems.hex_88.hex_d4.Thm_Formalism_L2_SG_Pf_StabIntCong_natCast_mem_one_FI
import Theorems.hex_b9.hex_39.Thm_Formalism_L2_SG_Pf_StabIntCong_one_mem_one_FI
import Theorems.hex_bf.hex_4b.Thm_Formalism_L2_SG_Pf_StabIntCong_qq_le_one
import Theorems.hex_e2.hex_2e.Thm_Formalism_L2_SG_Pf_StabIntCong_sign_mem_one
import Theorems.hex_1a.hex_bc.Thm_Formalism_L2_SG_Pf_StabIntLat_Psi_one
import Theorems.hex_df.hex_81.Thm_Formalism_L2_SG_Pf_StabIntLat_Psi_sub
import Theorems.hex_49.hex_1c.Thm_Formalism_L2_SG_Pf_StabIntLat_Xmat_coordX
import Theorems.hex_39.hex_74.Thm_Formalism_L2_SG_Pf_StabIntLat_condX_iff
import Theorems.hex_e1.hex_32.Thm_Formalism_L2_SG_Pf_StabIntSh_entryShape_iff
import Theorems.hex_3c.hex_c9.Thm_Formalism_L2_SG_Pf_StabIntSh_stabIntShape
import Theorems.hex_25.hex_bd.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_commens
import Theorems.hex_bf.hex_9b.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_deltaAE_holds
import Theorems.hex_78.hex_31.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_stClosed
import Theorems.hex_2e.hex_e6.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_volume_index_b_bounded
import Theorems.hex_6c.hex_58.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_volume_index_b_congruence
import Theorems.hex_da.hex_0a.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_volume_index_b_stable
import Theorems.hex_6e.hex_b3.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_volume_index_finite_of_hyps
import Theorems.hex_60.hex_6d.Thm_Formalism_L2_SG_Pf_VolPinAsm_dictC_holds
import Theorems.hex_1c.hex_9f.Thm_Formalism_L2_SG_Pf_VolPinAsm_hyps_of
import Theorems.hex_78.hex_bf.Thm_Formalism_L2_SG_Pf_VolPinAsm_volume_generic_odd_of
import Theorems.hex_fa.hex_c5.Thm_Formalism_L2_SG_PtCell_upU_det
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
namespace Formalism.L2.SG.Pf.StabIntCong
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem aBddOf (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) :
    Formalism.L2.SG.Pf.StabilizerIndexVolumes.ABddOf D u u' F0 what₂ δ M := by
  intro _ _ hA t w F' L U _ _ _ _
  refine ⟨Ideal.absNorm (ddI D) ^ D.R.rS, pow_ne_zero _ absNorm_ddI_ne_zero, fun h hh i j => ?_⟩
  rw [intE_iff]
  have hS := (stabIntShape D δ M hA u u' w h).1 hh
  obtain ⟨hlo, b, hb, hW, hE⟩ := hS
  push_cast
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hk : i.val - j.val ≤ D.R.rS := by have := i.isLt; omega
    rw [show ((Ideal.absNorm (ddI D) : ℕ) : D.host.E) ^ D.R.rS =
        ((Ideal.absNorm (ddI D) : ℕ) : D.host.E) ^ (D.R.rS - (i.val - j.val)) *
          ((Ideal.absNorm (ddI D) : ℕ) : D.host.E) ^ (i.val - j.val) by
        rw [← pow_add, Nat.sub_add_cancel hk], mul_assoc]
    exact mul_mem_one_FI (by rw [← Nat.cast_pow]; exact natCast_mem_one_FI _) (clear_den _ (hE i j hji).1)
  · rw [(hlo _ _).2 rfl, mul_one, ← Nat.cast_pow]; exact natCast_mem_one_FI _
  · rw [(hlo i j).1 hij, mul_zero]; exact FractionalIdeal.zero_mem _
end Formalism.L2.SG.Pf.StabIntCong
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
namespace Formalism.L2.SG.Pf.StabIntGrp
section Tri
variable {K : Type*} [CommRing K] {n : ℕ}
end Tri
end Formalism.L2.SG.Pf.StabIntGrp
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
namespace Formalism.L2.SG.Pf.StabIntGrp
section Tri
variable {K : Type*} [CommRing K] {n : ℕ}
end Tri
end Formalism.L2.SG.Pf.StabIntGrp
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
namespace Formalism.L2.SG.Pf.StabIntGrp
section Tri
variable {K : Type*} [CommRing K] {n : ℕ}
end Tri
end Formalism.L2.SG.Pf.StabIntGrp
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
namespace Formalism.L2.SG.Pf.StabIntGrp
section Tri
variable {K : Type*} [CommRing K] {n : ℕ}
end Tri
end Formalism.L2.SG.Pf.StabIntGrp
end
end
section
noncomputable section
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end Formalism.L2.SG.Pf.StabIntSh
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem mem_stabInt_iff_X (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ p, Agree δ M p) (u u' : D.what₂.Word)
    (w : Point D.host.E (D.R.rS + 1)) (β : GLR D) (hβ : IsLoUni (β : MatR D)) {b : MatR D} (hb : IsUpUni b)
    (hW : (β : MatR D) * ptMat w * b = ptMat w) :
    β ∈ stabInt D u u' δ M w ↔ CondX w ((ptMat w)⁻¹ * (β : MatR D) * ptMat w) := by
  rw [stabIntShape D δ M hA u u' w β]
  constructor
  · rintro ⟨-, b', hb', hW', hE⟩
    exact (entryShape_iff w hβ hb' hW').1 hE
  · intro h
    exact ⟨hβ, b, hb, hW, (entryShape_iff w hβ hb hW).2 h⟩
end Formalism.L2.SG.Pf.StabIntSh
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.PtCell Formalism.L2.SG.RealObj
  Formalism.L2.SG.Pf.BlockPermutation Formalism.L2.SG.Pf.StabIntSh Formalism.L2.SG.Pf.StabIntLat
namespace Formalism.L2.SG.Pf.StabIntCong
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem aCong (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (δ : ∀ p : PlF D, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) :
    Formalism.L2.SG.Pf.StabilizerIndexVolumes.ACong D u u' F0 what₂ δ M := by
  intro _ hA t w F' L U _ _ _ _
  refine ⟨gS D, fun h0 => gS_ne (D := D) (by rw [h0]; simp), fun a ha hc => ?_⟩
  obtain ⟨hlo, b, hb, hW⟩ := ha
  have hq : ∀ i j, (a : MatR D) i j - (1 : MatR D) i j ∈ (qq D : FI D) := by
    intro i j
    have h1 := (intE_iff _).1 (hc i j)
    have := gS_mem_qqE _ h1
    rwa [mul_div_cancel₀ _ gS_ne] at this
  rw [mem_stabInt_iff_X δ M hA u u' w a hlo hb hW]
  obtain ⟨-, hU, hB⟩ := X_of_st w hlo hb hW
  set X := (ptMat w)⁻¹ * (a : MatR D) * ptMat w with hXdef
  have hXe : ∀ c d, X c d - (1 : MatR D) c d ∈ (qq D : FI D) := by
    intro c d
    by_cases hs : blkOf w.1 c.val = blkOf w.1 d.val
    · have hcv : cv w c = cv w d := pval_eq_blk w c d hs
      have hone : (1 : MatR D) c d = (1 : MatR D) (pinv w c) (pinv w d) := by
        by_cases hcd : c = d
        · rw [hcd]; simp
        · have : pinv w c ≠ pinv w d := fun e => hcd (pinv_inj w e)
          rw [Matrix.one_apply_ne hcd, Matrix.one_apply_ne this]
      rw [hXdef, conj_apply, hcv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (cv_ne w d), one_mul, hone]
      exact hq _ _
    · have hcd : c ≠ d := fun e => hs (by rw [e])
      rw [hB c d hs, Matrix.one_apply_ne hcd, sub_zero]
      exact FractionalIdeal.zero_mem _
  have hX1 : ∀ c d, X c d ∈ (1 : FI D) := by
    intro c d
    have := (1 : FI D).coeToSubmodule.add_mem (qq_le_one (hXe c d))
      (show (1 : MatR D) c d ∈ (1 : FI D) by
        by_cases h : c = d
        · rw [h, Matrix.one_apply_eq]; exact one_mem_one_FI
        · rw [Matrix.one_apply_ne h]; exact FractionalIdeal.zero_mem _)
    rwa [sub_add_cancel] at this
  have hXi1 : ∀ c d, X⁻¹ c d ∈ (1 : FI D) := by
    have hL : StabIntGrp.LoIn (Sint D) X.transpose := by
      refine ⟨fun c => (hU c c).2 rfl, fun c d h => (hU d c).1 h, fun c d => (mem_Sint_iff _).2 (hX1 d c)⟩
    have := StabIntGrp.loIn_inv hL
    rw [← Matrix.transpose_nonsing_inv] at this
    intro c d
    exact (mem_Sint_iff _).1 (this.2.2 d c)
  have hXd : IsUnit X.det := by rw [upU_det hU]; exact isUnit_one
  have hXie : ∀ c d, X⁻¹ c d - (1 : MatR D) c d ∈ (qq D : FI D) := by
    have hm : X⁻¹ - 1 = -(X⁻¹ * (X - 1)) := by
      rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hXd, Matrix.mul_one, neg_sub]
    intro c d
    rw [← Matrix.sub_apply, hm, Matrix.neg_apply, Matrix.mul_apply]
    refine (qq D : FI D).coeToSubmodule.neg_mem (Submodule.sum_mem _ fun e _ => ?_)
    rw [Matrix.sub_apply]
    exact mul_mem_qq (hXi1 c e) (hXe e d)
  have hPe : ∀ c d, Psi w X⁻¹ c d - (1 : MatR D) c d ∈ (qq D : FI D) := by
    intro c d
    rw [← Matrix.sub_apply, show Psi w X⁻¹ - 1 = Psi w (X⁻¹ - 1) by rw [Psi_sub, Psi_one]]
    simp only [Formalism.L2.SG.Pf.StabIntLat.Psi]
    exact mul_mem_qq (sign_mem_one c d) (conj_mem_qq (by rw [Matrix.sub_apply]; exact hXie _ _))
  rw [← Xmat_coordX w hU hB, condX_iff, Xmat_coordX w hU hB]
  refine ⟨fun q => mem_dd_of_int (hX1 _ _), fun q => mem_qd_of_qq ?_⟩
  rw [Matrix.sub_apply, show X q.1.1 q.1.2 - Psi w X⁻¹ q.1.1 q.1.2 =
    (X q.1.1 q.1.2 - (1 : MatR D) q.1.1 q.1.2) - (Psi w X⁻¹ q.1.1 q.1.2 - (1 : MatR D) q.1.1 q.1.2) by ring]
  exact (qq D : FI D).coeToSubmodule.sub_mem (hXe _ _) (hPe _ _)
end Formalism.L2.SG.Pf.StabIntCong
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
namespace Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem volIdxFinP (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) (hPH : PrimeHyp D u (Tu D u')) :
    Formalism.L2.SG.Pf.StabilizerIndexVolumes.VolumeIndexFiniteNonzero D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M := Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_finite_of_hyps D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M (hyps_of Y u u' hPH)
    Formalism.L2.SG.Pf.StabilizerIndexVolumes.commens Formalism.L2.SG.Pf.StabilizerIndexVolumes.stClosed (Formalism.L2.SG.Pf.StabilizerIndexVolumes.deltaAE_holds D _ _)
    (Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_a_stable D u u' _ _ _ _) (Formalism.L2.SG.Pf.StabIntCong.aBddOf u u' _ _ _ _)
    (Formalism.L2.SG.Pf.StabIntCong.aCong u u' _ _ _ _) (Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_stable D u u' _ _ _ _)
    (Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_bounded D u u' _ _ _ _) (Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_congruence D u u' _ _ _ _)
end Formalism.L2.SG.Pf.VolPinAsm
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
namespace Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem volume_generic_odd_of_rep (hD : DictC) (hC : CovolOne3C) : Formalism.L2.SG.VolPin.VolumeOddGeneric := by
  refine volume_generic_odd_of hD hC (fun D X Y u u' hPH t w F' L U hrel hgen hNR hG => ?_)
    (fun D X Y u u' h => volIdxFinP D X Y u u' h)
  exact Formalism.L2.SG.Pf.StabilizerIndexVolumes.volume_index_b_stable D u u' (X.Fu u) (Y.what₂ u) Y.δ Y.M Formalism.L2.SG.Pf.StabilizerIndexVolumes.stClosed
    (hyps_of Y u u' hPH) Y.agree t.toTerm w F' L U hrel hgen hNR hG
end Formalism.L2.SG.Pf.VolPinAsm
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
theorem solution : Formalism.L2.SG.VolPin.VolumeOddGeneric := by
  exact Formalism.L2.SG.Pf.VolPinAsm.volume_generic_odd_of_rep Formalism.L2.SG.Pf.VolPinAsm.dictC_holds Formalism.L2.SG.NGCut.StabilizerCovolume.covolOne3C_holds
