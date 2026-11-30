-- Prove2me | solution 1 for GlobalTheory.IwaInt.haarBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:19:07.764838+00:00
-- url     : https://prove2.me/submissions/d0e30de8-be38-492f-89da-20f748f408ef

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
import Theorems.hex_1a.hex_0b.Thm_GlobalTheory_IwaInt_det_Lc_Rc
import Theorems.hex_8a.hex_a6.Thm_GlobalTheory_IwaInt_prod_coordinates
import Theorems.hex_4c.hex_a0.Thm_GlobalTheory_IwaInt_haarSub
import Theorems.hex_e6.hex_d5.Thm_GlobalTheory_IwaInt_inW_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_80.hex_1b.Thm_GlobalTheory_IwaInt_crd_emb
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
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL
variable {n : ℕ}
namespace GlobalTheory.IwaInt
theorem _root_.solution (ε : Fin n → Bool) :
    ∃ μ : Measure (BC ε), SigmaFinite μ ∧ μ ≠ 0 ∧ μ.IsMulLeftInvariant ∧
      ∀ b : BC ε, μ = ENNReal.ofReal (∏ l, ‖b.1.1 l l‖ ^ (4 * rhoC ε l)) • Measure.map (fun x => x * b) μ := by
  obtain ⟨μ, h1, h2, h3, h4⟩ := haarSub (pW ε) (BC ε)
    (fun g => (inW_iff ε _).2 ⟨g.2.1, g.2.2.1, fun l => (Complex.pos_iff.1 (g.2.2.2 l)).2.symm⟩)
    (fun x y hx hy => by
      rw [inW_iff] at *
      refine ⟨Commute.mul_left hx.1 hy.1, isLo_mul hx.2.1 hy.2.1, fun l => ?_⟩
      rw [isLo_mul_diag hx.2.1 hy.2.1]
      simp [hx.2.2 l, hy.2.2 l])
    (by
      have hce : Continuous (emb (pW ε)) := LinearMap.continuous_of_finiteDimensional _
      have : IsOpen (⋂ l, {v | 0 < (emb (pW ε) v l l).re}) :=
        isOpen_iInter_of_finite fun l => isOpen_lt continuous_const
          (Complex.continuous_re.comp (hce.matrix_elem l l))
      convert this using 1
      ext v
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      constructor
      · rintro ⟨g, hg⟩ l
        rw [← hg]
        exact (Complex.pos_iff.1 (g.2.2.2 l)).1
      · intro hv
        have hW := (inW_iff ε (emb (pW ε) v)).1 (by rw [crd_emb])
        have hp : ∀ l, 0 < emb (pW ε) v l l := fun l => Complex.pos_iff.2 ⟨hv l, (hW.2.2 l).symm⟩
        have hu : IsUnit (emb (pW ε) v) := by
          rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_lowerTriangular _ (fun i j h => hW.2.1 i j h)]
          exact Ne.isUnit (Finset.prod_ne_zero_iff.2 fun l _ => (hp l).ne')
        exact ⟨⟨hu.unit, hW.1, hW.2.1, hp⟩, rfl⟩)
  refine ⟨μ, h1, h2, h3, fun b => ?_⟩
  have hd := det_Lc_Rc n (pW ε) b.1.1 b.2.2.1 b.2.2.2
  have hpos : ∀ l, 0 < ‖b.1.1 l l‖ := fun l => norm_pos_iff.2 (b.2.2.2 l).ne'
  have hp := (prod_coordinates n ε (fun l => ‖b.1.1 l l‖) hpos).2
  have h5 := h4 b
  rw [hd.1, hd.2, hp, abs_of_pos (Finset.prod_pos fun t _ => Real.rpow_pos_of_pos (hpos _) _)] at h5
  exact h5
end GlobalTheory.IwaInt
