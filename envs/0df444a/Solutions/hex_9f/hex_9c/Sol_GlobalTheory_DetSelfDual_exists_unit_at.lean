-- Prove2me | solution 1 for GlobalTheory.DetSelfDual.exists_unit_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:59:44.459396+00:00
-- url     : https://prove2.me/submissions/0e6500d2-453e-49d0-8283-f35ea24341b2

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
import Theorems.hex_c0.hex_3b.Thm_GlobalTheory_DetSelfDual_star_mem_one
import Theorems.hex_e3.hex_36.Thm_GlobalTheory_DetSelfDual_det_mem_detLat
import Theorems.hex_c9.hex_e9.Thm_GlobalTheory_DetSelfDual_exists_denom
import Theorems.hex_ab.hex_dc.Thm_GlobalTheory_DetSelfDual_exists_max_det
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_85.hex_29.Thm_Formalism_L2_DIV_CSD_star_mem_one
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.DetSelfDual
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace GlobalTheory.DetSelfDual
theorem _root_.solution {N : Submodule (𝓞 E) (Sp E n)} (hN : IsSdLat N) (P : HeightOneSpectrum (𝓞 E)) :
    ∃ a ∈ detLat N, ∃ b ∈ detLat N, ∃ t : 𝓞 E, t ∉ P.asIdeal ∧ star a * b = algebraMap (𝓞 E) E t := by
  classical
  obtain ⟨B, hB, hB0, hmax⟩ := exists_max_det hN P
  have hvB : P.valuation E B.det ≠ 0 := by simpa using hB0
  have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hB0
  have h1 : ∀ x ∈ N, ∀ i, P.valuation E ((B⁻¹ *ᵥ x) i) ≤ 1 := by
    intro x hx i
    have hc := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer B x hu) i
    rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hc
    have := hmax (B.updateCol i x) (fun j => by
      by_cases hj : j = i
      · subst hj
        convert hx using 1
        funext k; simp [Matrix.col]
      · convert hB j using 1
        funext k; simp [Matrix.col, Matrix.updateCol_ne hj])
    rw [← hc, map_mul] at this
    exact (mul_le_iff_le_one_right (zero_lt_iff.2 hvB)).1 this
  obtain ⟨S, hS⟩ := hN.1.fg
  obtain ⟨t, ht, H⟩ := exists_denom P ((S ×ˢ (Finset.univ : Finset (Fin n))).image fun p => (B⁻¹ *ᵥ p.1) p.2)
    (by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      exact h1 _ (hS ▸ Submodule.subset_span (Finset.mem_product.1 hp).1) _)
  have h2 : ∀ x ∈ N, ∀ i, t • (B⁻¹ *ᵥ x) i ∈ (1 : Submodule (𝓞 E) E) := by
    intro x hx i
    rw [← hS] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact H _ (Finset.mem_image.2 ⟨(y, i), Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add, Pi.add_apply, smul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_comm]; exact Submodule.smul_mem _ r hx
  let A : Matrix (Fin n) (Fin n) E := (algebraMap (𝓞 E) E t • B⁻¹)ᴴ
  have hA : ∀ j, A.col j ∈ N := by
    intro j
    have hd : dual (hStd E n) N = N := hN.2
    rw [← hd, mem_dual]
    intro y hy
    convert star_mem_one (h2 y hy j) using 1
    rw [hStd_apply, Algebra.smul_def, Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [A, Matrix.col, Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul']
    ring
  refine ⟨A.det, det_mem_detLat hA, B.det, det_mem_detLat hB, t ^ n,
    fun h => ht (P.isPrime.mem_of_pow_mem n h), ?_⟩
  rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_conjTranspose, ← Matrix.det_mul, Matrix.smul_mul,
    Matrix.nonsing_inv_mul _ hu, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, map_pow]
end GlobalTheory.DetSelfDual
