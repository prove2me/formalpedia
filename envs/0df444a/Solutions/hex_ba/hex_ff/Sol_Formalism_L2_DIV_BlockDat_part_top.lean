-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.part_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:46:46.8502+00:00
-- url     : https://prove2.me/submissions/8ec3a96c-695a-464e-abb4-3ab09b1eca00

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_e5.hex_16.Thm_Formalism_L2_DIV_sum_eigProj
import Theorems.hex_95.hex_4e.Thm_Formalism_L2_DIV_eigProj_mem_of_stable
import Theorems.hex_e2.hex_81.Thm_Formalism_L2_DIV_CSD_gaMat_mulVec_equivFun
import Theorems.hex_54.hex_bb.Thm_Formalism_L2_DIV_BlockDat_toF_apply
import Theorems.hex_32.hex_89.Thm_Formalism_L2_DIV_BlockDat_toF_injective
import Theorems.hex_6c.hex_ea.Thm_Formalism_L2_DIV_BlockDat_mem_goodPart_iff
import Theorems.hex_94.hex_87.Thm_Formalism_L2_DIV_BlockDat_part_eq_comap
import Theorems.hex_f7.hex_00.Thm_Formalism_L2_DIV_BlockDat_zE_mem
import Theorems.hex_be.hex_db.Thm_Formalism_L2_DIV_BlockDat_exists_zE
import Theorems.hex_aa.hex_c9.Thm_Formalism_L2_DIV_BlockDat_HasRes_excl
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
import Theorems.hex_69.hex_45.Thm_Formalism_L2_DIV_good_at_spec
import Theorems.hex_d2.hex_b9.Thm_Formalism_L2_DIV_group_action_matrix_hom
import Theorems.hex_d1.hex_75.Thm_Formalism_L2_DIV_image_idempotent_spec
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
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms)
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s)
    (hX : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ) (hZ : ∀ i, Z ≤ Z.comap (B.op i)) {ι : Type} [Fintype ι]
    (Sg : ι → Pl0 → K[X]) (hsep : ∀ i j, i ≠ j → ∃ P : B.Pl, Sg i (B.pl P) ≠ Sg j (B.pl P))
    (hsame : B.Z0 ℓ Z ≤ B.inV0 ℓ (Col.eigSum B.op fun x => ∃ i, B.HasRes (Sg i) x)) :
    (⨆ i, B.part ℓ Z (Sg i)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  set a := goodAt ℓ.X ℓ.P ℓ.ψ with ha
  have hidem : a * a = a := (good_at_spec K v0 hv0 G ℓ.X hX ℓ.P ℓ.ψ).idem
  have hmul := (group_action_matrix_hom K B.S G B.r).2
  have hrange : LinearMap.range (B.vE ℓ).mulVecLin = LinearMap.range (B.S.gaMat B.r a).mulVecLin :=
    (image_idempotent_spec K B.S.dim (B.S.gaMat B.r a)).2
  set φ := B.toF ℓ Z y with hφ
  have hex : ∀ i j, i ≠ j → ∀ x, B.HasRes (Sg i) x → ¬ B.HasRes (Sg j) x :=
    fun i j hij x hx => HasRes.excl B (hsep i j hij) x hx
  have h1 : φ ∈ Col.eigSum B.op fun x => ∃ i, B.HasRes (Sg i) x :=
    (B.mem_goodPart_iff ℓ _ _).1 (hsame (B.zE_mem ℓ Z y))

  have hAφ : B.S.gaOp B.r a φ = φ := by
    apply B.S.basis.equivFun.injective
    rw [← CSD.gaMat_mulVec_equivFun, hφ, toF_apply, LinearEquiv.apply_symm_apply]
    obtain ⟨z, hz⟩ : (B.vE ℓ).mulVecLin ((B.zE ℓ Z).mulVec y) ∈
        LinearMap.range (B.S.gaMat B.r a).mulVecLin := by rw [← hrange]; exact ⟨_, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hz
    rw [← hz, Matrix.mulVec_mulVec, ← hmul, hidem]
  have hcomm : ∀ k, Commute (B.op k) (B.S.gaOp B.r a) := by
    intro k
    unfold CSD.gaOp
    exact Commute.sum_right _ _ _ fun t _ => (h.opG k t).smul_right _
  have key : ∀ i, ∃ yi, B.toF ℓ Z yi = Col.eigProj h.comm h.split (B.HasRes (Sg i)) φ := by
    intro i
    set ψ := Col.eigProj h.comm h.split (B.HasRes (Sg i)) φ with hψ
    have hψA : B.S.gaOp B.r a ψ = ψ := by
      have := (Col.commute_eigProj h.comm h.split (B.HasRes (Sg i)) hcomm).eq
      have h2 := congrArg (fun f : Module.End K B.S.Forms => f φ) this
      simp only [Module.End.mul_apply] at h2
      rw [hψ, ← h2, hAφ]
    obtain ⟨u, hu⟩ : B.S.basis.equivFun ψ ∈ LinearMap.range (B.vE ℓ).mulVecLin := by
      rw [hrange]
      exact ⟨B.S.basis.equivFun ψ, by
        rw [Matrix.mulVecLin_apply, CSD.gaMat_mulVec_equivFun, hψA]⟩
    rw [Matrix.mulVecLin_apply] at hu
    have hu0 : u ∈ B.Z0 ℓ Z := by
      rw [Z0, mem_goodPart_iff, hu, LinearEquiv.symm_apply_apply]
      exact eigProj_mem_of_stable h.comm h.split _ hZ ((B.mem_goodPart_iff ℓ _ _).1 (B.zE_mem ℓ Z y))
    obtain ⟨yi, hyi⟩ := B.exists_zE ℓ Z hu0
    exact ⟨yi, by rw [toF_apply, hyi, hu, LinearEquiv.symm_apply_apply]⟩
  choose yy hyy using key
  have hsum : y = ∑ i, yy i := by
    apply B.toF_injective ℓ Z
    rw [map_sum, Finset.sum_congr rfl fun i _ => hyy i]
    exact (sum_eigProj h.comm h.split _ hex h1).symm
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ?_
  rw [part_eq_comap, Submodule.mem_comap, hyy i]
  exact Col.eigProj_apply_mem h.comm h.split _ φ
end Formalism.L2.DIV.BlockDat
