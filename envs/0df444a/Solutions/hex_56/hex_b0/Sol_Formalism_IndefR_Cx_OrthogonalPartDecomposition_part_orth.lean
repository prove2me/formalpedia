-- Prove2me | solution 1 for Formalism.IndefR.Cx.OrthogonalPartDecomposition.part_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:24:43.380658+00:00
-- url     : https://prove2.me/submissions/d5cbec1e-09e3-41e6-bb5b-1f424ecb851b

import Mathlib
import Definitions.hex_d8.hex_bd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutEP
import Definitions.hex_ac.hex_2c.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCutPO
import Theorems.hex_dd.hex_7c.Thm_Formalism_IndefR_Cx_OrthogonalPartDecomposition_adjC
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_de.hex_41.Thm_Formalism_DivisionValues_StepBAux_majAt_eq
import Theorems.hex_48.hex_03.Thm_Formalism_DivisionValues_majAt_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1a.hex_d6.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_Pq_tV
import Theorems.hex_10.hex_bf.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_cx_quot_orth
import Theorems.hex_f0.hex_61.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_eigSum_le_comap_of
import Theorems.hex_2f.hex_24.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_emb_mem_eigSum
import Theorems.hex_f7.hex_17.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_linF_commute
import Theorems.hex_df.hex_8c.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_mem_eigSum_of_emb
import Theorems.hex_b3.hex_7c.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_tV_comm
import Theorems.hex_79.hex_0c.Thm_Formalism_IndefR_Cx_EigenprojectionMatrices_vE_tV
import Theorems.hex_00.hex_e1.Thm_Formalism_L2_DIV_BlockDat_equivFun_op
import Theorems.hex_0b.hex_3b.Thm_Formalism_L2_DIV_BlockDat_lf_v_proj
import Theorems.hex_6c.hex_ea.Thm_Formalism_L2_DIV_BlockDat_mem_goodPart_iff
import Theorems.hex_58.hex_cc.Thm_Formalism_L2_DIV_CyclotomicLifting_equivFun_op
import Theorems.hex_4b.hex_37.Thm_Formalism_L2_DIV_CyclotomicLifting_hv_spec
import Theorems.hex_ee.hex_90.Thm_Formalism_L2_DIV_CyclotomicLifting_opMat_comm
import Theorems.hex_7a.hex_2e.Thm_Formalism_L2_DIV_CyclotomicLifting_pq_orth
import Theorems.hex_f4.hex_cb.Thm_Formalism_L2_DIV_emb_mulVec
import Theorems.hex_0b.hex_34.Thm_Formalism_L2_DIV_frameOfSpec
import Theorems.hex_7c.hex_80.Thm_Formalism_L2_DIV_majAt_eq
import Theorems.hex_d0.hex_8d.Thm_Formalism_L2_DIV_map_surj
import Theorems.hex_ea.hex_3a.Thm_Formalism_L2_DIV_quotRestrPosDef
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2 Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.DIV.CyclotomicLifting Formalism.IndefR.Cx.EigenprojectionMatrices
open Formalism.IndefR.Cx.OrthogonalPartDecomposition
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {v0 : InfinitePlace K} {s : ℕ} {Z : Submodule K B.S.Forms}
namespace Formalism.IndefR.Cx.OrthogonalPartDecomposition
theorem _root_.solution (h : BlockHyp B ℓ v0 s) (hH : B.OkH) (hZ : ∀ i, Z ≤ Z.comap (B.op i)) (v : InfinitePlace K)
    {Sg Sg' : Pl0 → K[X]} (hSS : ∀ x, B.HasRes Sg' x → ¬ B.HasRes Sg x)
    {x y : Fin (B.dZ ℓ Z) → K} (hx : x ∈ B.part ℓ Z Sg) (hy : y ∈ B.part ℓ Z Sg') :
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) (B.XQ ℓ Z) v x y = 0 := by
  classical
  have hpq := (pq_orth (Z := Z) h).1
  have hsurj : Function.Surjective (B.Pq ℓ Z).mulVec := fun w =>
    ⟨(B.zE ℓ Z) *ᵥ w, by rw [Matrix.mulVec_mulVec, hpq, Matrix.one_mulVec]⟩
  have hA : ((B.HV ℓ).map v.embedding).PosDef := (hv_spec h).2.2 v
  have hQ : (quotMetC ((B.Pq ℓ Z).map v.embedding) ((B.HV ℓ).map v.embedding)).PosDef :=
    (quotRestrPosDef _ _ _ hA).1 _ (map_surj v.embedding _ hsurj)
  have hmet : metOf (B.XQ ℓ Z v) = quotMetC ((B.Pq ℓ Z).map v.embedding) ((B.HV ℓ).map v.embedding) :=
    (frameOfSpec _ _ hQ).2
  have hR : IsUnit (((B.Pq ℓ Z).map v.embedding) * ((B.HV ℓ).map v.embedding)⁻¹ *
      ((B.Pq ℓ Z).map v.embedding)ᴴ).det := by
    have : IsUnit (quotMetC ((B.Pq ℓ Z).map v.embedding) ((B.HV ℓ).map v.embedding)).det :=
      isUnit_iff_ne_zero.2 hQ.det_pos.ne'
    rwa [quotMetC, Matrix.isUnit_nonsing_inv_det_iff] at this
  have hc : Col.PairComm (linF fun i => (tV B ℓ i).map v.embedding) := fun i j =>
    linF_commute (by rw [← Matrix.map_mul, ← Matrix.map_mul, tV_comm h])
  have hs : Col.SplitOver (linF fun i => (tV B ℓ i).map v.embedding) := fun i =>
    Module.End.iSup_maxGenEigenspace_eq_top _
  have hcf : Col.PairComm (linF fun i => (B.opMat i).map v.embedding) := fun i j =>
    linF_commute (by rw [← Matrix.map_mul, ← Matrix.map_mul, opMat_comm h.ok.comm])
  have hvv : B.vPr ℓ * B.vE ℓ = 1 := (BlockDat.lf_v_proj h).1.1
  have hΨ : (B.vPr ℓ).map v.embedding * (B.vE ℓ).map v.embedding = 1 := by
    rw [← Matrix.map_mul, hvv, map_one']
  have hΦ : ∀ i, (B.vE ℓ).map v.embedding * (tV B ℓ i).map v.embedding =
      (B.opMat i).map v.embedding * (B.vE ℓ).map v.embedding := fun i => by
    rw [← Matrix.map_mul, ← Matrix.map_mul, vE_tV h]
  have hmem : ∀ {S : Pl0 → K[X]} {z : Fin (B.dZ ℓ Z) → K}, z ∈ B.part ℓ Z S →
      (fun a => v.embedding ((B.zE ℓ Z *ᵥ z) a)) ∈ Col.eigSum (linF fun i => (tV B ℓ i).map v.embedding)
        (fun w => ∃ x, B.HasRes S x ∧ w = fun i => v.embedding (x i)) := by
    intro S z hz
    have h0 : B.S.basis.equivFun.symm (B.vE ℓ *ᵥ (B.zE ℓ Z *ᵥ z)) ∈ Col.eigSum B.op (B.HasRes S) := by
      have := hz
      rw [BlockDat.part, Submodule.mem_comap, BlockDat.mem_goodPart_iff] at this
      exact this
    have h1 : B.vE ℓ *ᵥ (B.zE ℓ Z *ᵥ z) ∈ Col.eigSum (fun i => Matrix.toLin' (B.opMat i)) (B.HasRes S) := by
      have := eigSum_le_comap_of (B.S.basis.equivFun : B.S.Forms →ₗ[K] (Fin B.S.dim → K)) B.op
        (fun i => Matrix.toLin' (B.opMat i)) (fun i f => by rw [Matrix.toLin'_apply]; exact equivFun_op i f) _ h0
      rwa [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    have h2 := emb_mem_eigSum v.embedding B.opMat (B.HasRes S) h1
    refine mem_eigSum_of_emb _ _ ((B.vE ℓ).map v.embedding) ((B.vPr ℓ).map v.embedding) hΨ hΦ hc hs hcf _ ?_
    rw [← emb_mulVec]
    exact h2
  have hPN : ∀ i, (B.Pq ℓ Z).map v.embedding * (tV B ℓ i).map v.embedding =
      (B.Pq ℓ Z * tV B ℓ i * B.zE ℓ Z).map v.embedding * (B.Pq ℓ Z).map v.embedding := fun i => by
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    exact congrArg (fun M => M.map v.embedding) (Pq_tV h hH hZ i)
  have hCC : ∀ w, (fun w => ∃ x, B.HasRes Sg' x ∧ w = fun i => v.embedding (x i)) w →
      ¬ (fun w => ∃ x, B.HasRes Sg x ∧ w = fun i => v.embedding (x i)) w := by
    rintro w ⟨x', hx', rfl⟩ ⟨x, hx, e⟩
    have : x' = x := funext fun i => v.embedding.injective (by simpa using congrFun e i)
    subst this
    exact hSS x' hx' hx
  have key := cx_quot_orth (fun i => (tV B ℓ i).map v.embedding) ((B.HV ℓ).map v.embedding) hA
    (adjC h hH v.embedding) ((B.Pq ℓ Z).map v.embedding) _ hPN hR hc hs hCC (hmem hx) (hmem hy)
  have ex : ∀ z : Fin (B.dZ ℓ Z) → K,
      (B.Pq ℓ Z).map v.embedding *ᵥ (fun a => v.embedding ((B.zE ℓ Z *ᵥ z) a)) = fun a => v.embedding (z a) := by
    intro z
    rw [← emb_mulVec, Matrix.mulVec_mulVec, hpq, Matrix.one_mulVec]
  rw [ex, ex] at key
  rw [Formalism.L2.DIV.majAt_eq, hmet]
  exact key
end Formalism.IndefR.Cx.OrthogonalPartDecomposition
