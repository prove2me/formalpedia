-- Prove2me | solution 1 for Formalism.L2.DIV.InertDat3.inert_parts_span_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:48:52.747589+00:00
-- url     : https://prove2.me/submissions/551bcb59-1f5b-4ddd-9443-e95dd6fb0e2c

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_DIV_InertDat3_splitOver_opAll
import Theorems.hex_3e.hex_de.Thm_Formalism_L2_DIV_InertDat3_inert_part_eq_comap
import Theorems.hex_9c.hex_6f.Thm_Formalism_L2_DIV_InertDat3_excl3
import Theorems.hex_43.hex_37.Thm_Formalism_L2_DIV_InertDat3_commute_gaOp
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_37.hex_9c.Thm_Formalism_L2_Col_commute_eigProj
import Theorems.hex_9c.hex_56.Thm_Formalism_L2_Col_eigProj_apply_mem
import Theorems.hex_be.hex_db.Thm_Formalism_L2_DIV_BlockDat_exists_zE
import Theorems.hex_6c.hex_ea.Thm_Formalism_L2_DIV_BlockDat_mem_goodPart_iff
import Theorems.hex_54.hex_bb.Thm_Formalism_L2_DIV_BlockDat_toF_apply
import Theorems.hex_32.hex_89.Thm_Formalism_L2_DIV_BlockDat_toF_injective
import Theorems.hex_f7.hex_00.Thm_Formalism_L2_DIV_BlockDat_zE_mem
import Theorems.hex_e2.hex_81.Thm_Formalism_L2_DIV_CSD_gaMat_mulVec_equivFun
import Theorems.hex_95.hex_4e.Thm_Formalism_L2_DIV_eigProj_mem_of_stable
import Theorems.hex_69.hex_45.Thm_Formalism_L2_DIV_good_at_spec
import Theorems.hex_d2.hex_b9.Thm_Formalism_L2_DIV_group_action_matrix_hom
import Theorems.hex_d1.hex_75.Thm_Formalism_L2_DIV_image_idempotent_spec
import Theorems.hex_e5.hex_16.Thm_Formalism_L2_DIV_sum_eigProj
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.InertDat3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty : Type}
  {B : BlockDat K G Pl0} (D : InertDat3 B I0 Ty) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms)
namespace Formalism.L2.DIV.InertDat3
theorem _root_.solution {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s) (hD : D.Ok3)
    (hX : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ) (hZ : D.Stable3 Z) {ι : Type} [Fintype ι]
    (ps : ι → Typ3 K Pl0 I0 Ty) (hsep : ∀ i j, i ≠ j → D.DiffAt (ps i) (ps j))
    (hsame : B.Z0 ℓ Z ≤ B.inV0 ℓ (Col.eigSum D.opAll fun x => ∃ i, D.HasRes3 (ps i) x)) :
    (⨆ i, D.part3 ℓ Z (ps i)) = ⊤ := by
  have hs := D.splitOver_opAll h hD
  rw [eq_top_iff]
  intro y _
  set a := goodAt ℓ.X ℓ.P ℓ.ψ with ha
  have hidem : a * a = a := (good_at_spec K v0 hv0 G ℓ.X hX ℓ.P ℓ.ψ).idem
  have hmul := (group_action_matrix_hom K B.S G B.r).2
  have hrange : LinearMap.range (B.vE ℓ).mulVecLin = LinearMap.range (B.S.gaMat B.r a).mulVecLin :=
    (image_idempotent_spec K B.S.dim (B.S.gaMat B.r a)).2
  set φ := B.toF ℓ Z y with hφ
  have hex : ∀ i j, i ≠ j → ∀ x, D.HasRes3 (ps i) x → ¬ D.HasRes3 (ps j) x :=
    fun i j hij x hx => D.excl3 (hsep i j hij) x hx
  have h1 : φ ∈ Col.eigSum D.opAll fun x => ∃ i, D.HasRes3 (ps i) x :=
    (B.mem_goodPart_iff ℓ _ _).1 (hsame (B.zE_mem ℓ Z y))
  have hAφ : B.S.gaOp B.r a φ = φ := by
    apply B.S.basis.equivFun.injective
    rw [← CSD.gaMat_mulVec_equivFun, hφ, BlockDat.toF_apply, LinearEquiv.apply_symm_apply]
    obtain ⟨z, hz⟩ : (B.vE ℓ).mulVecLin ((B.zE ℓ Z).mulVec y) ∈
        LinearMap.range (B.S.gaMat B.r a).mulVecLin := by rw [← hrange]; exact ⟨_, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hz
    rw [← hz, Matrix.mulVec_mulVec, ← hmul, hidem]
  have hcomm : ∀ k, Commute (D.opAll k) (B.S.gaOp B.r a) := D.commute_gaOp h hD a
  have key : ∀ i, ∃ yi, B.toF ℓ Z yi = Col.eigProj hD.comm hs (D.HasRes3 (ps i)) φ := by
    intro i
    set ψ := Col.eigProj hD.comm hs (D.HasRes3 (ps i)) φ with hψ
    have hψA : B.S.gaOp B.r a ψ = ψ := by
      have := (Col.commute_eigProj hD.comm hs (D.HasRes3 (ps i)) hcomm).eq
      have h2 := congrArg (fun f : Module.End K B.S.Forms => f φ) this
      simp only [Module.End.mul_apply] at h2
      rw [hψ, ← h2, hAφ]
    obtain ⟨u, hu⟩ : B.S.basis.equivFun ψ ∈ LinearMap.range (B.vE ℓ).mulVecLin := by
      rw [hrange]
      exact ⟨B.S.basis.equivFun ψ, by
        rw [Matrix.mulVecLin_apply, CSD.gaMat_mulVec_equivFun, hψA]⟩
    rw [Matrix.mulVecLin_apply] at hu
    have hu0 : u ∈ B.Z0 ℓ Z := by
      rw [BlockDat.Z0, BlockDat.mem_goodPart_iff, hu, LinearEquiv.symm_apply_apply]
      exact eigProj_mem_of_stable hD.comm hs _ hZ ((B.mem_goodPart_iff ℓ _ _).1 (B.zE_mem ℓ Z y))
    obtain ⟨yi, hyi⟩ := B.exists_zE ℓ Z hu0
    exact ⟨yi, by rw [BlockDat.toF_apply, hyi, hu, LinearEquiv.symm_apply_apply]⟩
  choose yy hyy using key
  have hsum : y = ∑ i, yy i := by
    apply B.toF_injective ℓ Z
    rw [map_sum, Finset.sum_congr rfl fun i _ => hyy i]
    exact (sum_eigProj hD.comm hs _ hex h1).symm
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
  rw [inert_part_eq_comap, Submodule.mem_comap, hyy i]
  exact Col.eigProj_apply_mem hD.comm hs _ φ
end Formalism.L2.DIV.InertDat3
