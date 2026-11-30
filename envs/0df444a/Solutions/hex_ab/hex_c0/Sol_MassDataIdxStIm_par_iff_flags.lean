-- Prove2me | solution 1 for MassDataIdxStIm.par_iff_flags
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:29:01.923699+00:00
-- url     : https://prove2.me/submissions/d3b6bd5f-5b1e-4385-b997-92c3bbfa11d8

import Definitions.hex_14.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CardNuGZmod
import Definitions.hex_6f.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MemSGIffFlags
import Theorems.hex_e1.hex_03.Thm_MassDataIdxStIm_det_shape
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_c8.Thm_MassDataIdxStIm_gpUnit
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
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
open Formalism.DoubleCosetMeasures (IsUpUni isUpUni_inv isUpUni_det)
variable {A : Type} [CommRing A] {r k : ℕ}
namespace MassDataIdxStIm
theorem _root_.solution (x y : Matrix (Idx r k) (Idx r k) A) (hxy : x * y = 1) (hyx : y * x = 1) :
    Par (fun h => IsUnit h.det) x ↔ ColC x ∧ RowC y := by
  constructor
  · intro hx
    have hy : Par (fun h : Matrix (Fin k) (Fin k) A => IsUnit h.det) y := par_rinv gpUnit hx hxy
    obtain ⟨h11, -, h21, h31, h32, h, -, h22⟩ := hx
    obtain ⟨-, g33, g21, g31, g32, g, -, g22⟩ := hy
    refine ⟨⟨h11, h21, h31, fun i => ?_, ?_, fun j => ?_⟩, ⟨g33, g31, g32, fun i => ?_, ?_, fun j => ?_⟩⟩
    · simpa [b22, midEmb, wI, zI] using congrFun (congrFun h22 (Sum.inl i)) (Sum.inr ())
    · simpa [b22, midEmb, zI] using congrFun (congrFun h22 (Sum.inr ())) (Sum.inr ())
    · simpa [b32, zI] using congrFun (congrFun h32 j) (Sum.inr ())
    · simpa [b22, midEmb, wI, zI] using congrFun (congrFun g22 (Sum.inr ())) (Sum.inl i)
    · simpa [b22, midEmb, zI] using congrFun (congrFun g22 (Sum.inr ())) (Sum.inr ())
    · simpa [b21, zI] using congrFun (congrFun g21 (Sum.inr ())) j
  · rintro ⟨⟨h11, h21, h31, hwz, hzz, hfz⟩, ⟨g33, g31, g32, gzw, gzz, gze⟩⟩

    set B := b33 y with hB
    have hBu : IsUnit B.det := by rw [isUpUni_det _ g33]; exact isUnit_one
    let R : Matrix (Fin r) (Idx r k) A := Matrix.of fun j c => x (Sum.inr (Sum.inr j)) c
    let E : Matrix (Fin r) (Idx r k) A :=
      Matrix.of fun j c => (1 : Matrix (Idx r k) (Idx r k) A) (Sum.inr (Sum.inr j)) c
    have z1 : ∀ j a, y (Sum.inr (Sum.inr j)) (Sum.inl a) = 0 := fun j a => congrFun (congrFun g31 j) a
    have z2 : ∀ j m, y (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl m)) = 0 :=
      fun j m => congrFun (congrFun g32 j) m
    have key : B * R = E := by
      ext j c
      rw [show E j c = (y * x) (Sum.inr (Sum.inr j)) c by rw [hyx]; rfl, Matrix.mul_apply (M := y) (N := x),
        Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [z1, z2, B, R, b33, Matrix.mul_apply]
    have hRE : R = B⁻¹ * E := by rw [← key, Matrix.nonsing_inv_mul_cancel_left _ _ hBu]
    have fw : ∀ j i, x (Sum.inr (Sum.inr j)) (Sum.inr (Sum.inl (Sum.inl i))) = 0 := by
      intro j i
      have := congrFun (congrFun hRE j) (Sum.inr (Sum.inl (Sum.inl i)))
      simpa [R, E, Matrix.mul_apply, Matrix.one_apply] using this
    have hb33 : b33 x = B⁻¹ := by
      ext j j'
      have := congrFun (congrFun hRE j) (Sum.inr (Sum.inr j'))
      simpa [R, E, b33, Matrix.mul_apply, Matrix.one_apply] using this
    have hb32 : b32 x = 0 := by
      ext j (i | u)
      · exact fw j i
      · exact hfz j

    have gze' : ∀ a, y (Sum.inr (Sum.inl (Sum.inr ()))) (Sum.inl a) = 0 := gze
    have gzw' : ∀ i, y (Sum.inr (Sum.inl (Sum.inr ()))) (Sum.inr (Sum.inl (Sum.inl i))) = 0 := gzw
    have gzz' : y (Sum.inr (Sum.inl (Sum.inr ()))) (Sum.inr (Sum.inl (Sum.inr ()))) = 1 := gzz
    have zw : ∀ i, x (Sum.inr (Sum.inl (Sum.inr ()))) (Sum.inr (Sum.inl (Sum.inl i))) = 0 := by
      intro i
      have := congrFun (congrFun hyx (Sum.inr (Sum.inl (Sum.inr ())))) (Sum.inr (Sum.inl (Sum.inl i)))
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at this
      simpa [gze', gzw', gzz', fw, Matrix.one_apply] using this
    let h : Matrix (Fin k) (Fin k) A := Matrix.of fun i j => x (wI i) (wI j)
    have hb22 : b22 x = midEmb h := by
      ext (i | u) (i' | u')
      · simp [b22, midEmb, h, wI]
      · simpa [b22, midEmb, wI, zI] using hwz i
      · simpa [b22, midEmb] using zw i'
      · simpa [b22, midEmb, zI] using hzz
    have hb33' : IsUpUni (b33 x) := by rw [hb33]; exact isUpUni_inv _ g33
    refine ⟨h11, hb33', h21, h31, hb32, h, ?_, hb22⟩
    show IsUnit h.det
    rw [← det_shape h11 hb33' h21 h31 hb32 h hb22]
    exact Matrix.isUnit_det_of_right_inverse hxy
end MassDataIdxStIm
