-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.gp_sob_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:59:54.654157+00:00
-- url     : https://prove2.me/submissions/9348efe6-5c36-4552-ae31-a4f4172b761a

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_12.hex_77.Thm_Formalism_IndefR_SchurOrthogonalityAlt_sum_map_norm_nonneg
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution (M : DSModel V S) (τ : D.what₂.Tau) {ℓ : M.H τ →ₗ[ℂ] ℂ}
    (hℓ : Sobolev₂ (lieAt V τ) (M.rep τ) ℓ) :
    ∃ (L : List (List (Matrix (Fin V.rank) (Fin V.rank) ℂ))) (_ : ∀ l ∈ L, ∀ X ∈ l, X ∈ lieAt V τ)
      (g : (Fin L.length → M.H τ) →L[ℂ] ℂ), ∀ v, SmoothVec (lieAt V τ) (M.rep τ) v →
        ℓ v = g (fun i => (L.get i).foldr (dRep (M.rep τ)) v) := by
  obtain ⟨L, C, hL, hC⟩ := hℓ
  set T := gpWords M τ L hL with hT
  set ℓW : gpSv M τ →ₗ[ℂ] ℂ := ℓ.comp (gpSv M τ).subtype with hℓW
  have hbd : ∀ v : gpSv M τ, ‖ℓW v‖ ≤ (|C| * L.length) * ‖T v‖ := by
    intro v
    have h1 := hC (v : M.H τ) v.2
    have hs : (L.map fun l => ‖l.foldr (dRep (M.rep τ)) (v : M.H τ)‖).sum ≤ L.length * ‖T v‖ := by
      have h3 := List.sum_le_card_nsmul (L.map fun l => ‖l.foldr (dRep (M.rep τ)) (v : M.H τ)‖) ‖T v‖ (by
        intro x hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hl
        exact norm_le_pi_norm (T v) i)
      simpa [nsmul_eq_mul] using h3
    have h0 := sum_map_norm_nonneg (σ := M.rep τ) L (v : M.H τ)
    calc ‖ℓW v‖ = ‖ℓ v‖ := rfl
      _ ≤ C * (L.map fun l => ‖l.foldr (dRep (M.rep τ)) (v : M.H τ)‖).sum := h1
      _ ≤ |C| * (L.map fun l => ‖l.foldr (dRep (M.rep τ)) (v : M.H τ)‖).sum :=
          mul_le_mul_of_nonneg_right (le_abs_self C) h0
      _ ≤ |C| * (L.length * ‖T v‖) := mul_le_mul_of_nonneg_left hs (abs_nonneg C)
      _ = (|C| * L.length) * ‖T v‖ := by ring
  have hker : LinearMap.ker T ≤ LinearMap.ker ℓW := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h1 := hbd v
    rw [hv, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  set f0 : LinearMap.range T →ₗ[ℂ] ℂ :=
    ((LinearMap.ker T).liftQ ℓW hker).comp T.quotKerEquivRange.symm.toLinearMap with hf0def
  have hf0 : ∀ v : gpSv M τ, f0 ⟨T v, LinearMap.mem_range_self T v⟩ = ℓW v := by
    intro v
    rw [hf0def, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hf0b : ∀ y : LinearMap.range T, ‖f0 y‖ ≤ (|C| * L.length) * ‖y‖ := by
    intro y
    obtain ⟨v, hv⟩ := LinearMap.mem_range.1 y.2
    have ey : y = ⟨T v, LinearMap.mem_range_self T v⟩ := Subtype.ext hv.symm
    rw [ey, hf0 v]
    exact hbd v
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range T) (f0.mkContinuous _ hf0b)
  refine ⟨L, hL, g, fun v hv => ?_⟩
  have h1 := hg ⟨T ⟨v, hv⟩, LinearMap.mem_range_self T _⟩
  show ℓ v = g (T ⟨v, hv⟩)
  rw [h1, LinearMap.mkContinuous_apply, hf0]
  rfl
end Formalism.IndefR.SchurOrthogonalityAlt
