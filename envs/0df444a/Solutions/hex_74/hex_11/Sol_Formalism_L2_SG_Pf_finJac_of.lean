-- Prove2me | solution 1 for Formalism.L2.SG.Pf.finJac_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:52:13.465181+00:00
-- url     : https://prove2.me/submissions/547e353a-4e1c-44de-9551-1b387271b6f4

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_fa.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FinJacAsm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets Formalism.L2.SG.LocVol
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF X.B.I.F) ℂ)
    (hJ : ∀ v : PlX X, JacLocAt X u u' ψ v) : FinJac X u u' ψ := by
  intro hP hT
  obtain ⟨-, -, -, hUo, -, hZm, -, hPP, -, -, hjm, -⟩ := hP
  have hJ' : ∀ v : PlX X, ZZX X u u' ψ v * jacX X v = localVolumeUnit X ψ v * ∏ l : Fin (D.R.rS + 1), PPX X u u' ψ l v :=
    fun v => hJ v (fun hv => hT ⟨v, hv⟩)

  have hL : HasProd (fun v : PlX X => ZZX X u u' ψ v * jacX X v)
      ((∏' v : PlX X, ZZX X u u' ψ v) * ∏' v : PlX X, jacX X v) := hZm.hasProd.mul hjm.hasProd

  set S : Set (PlX X) := {v | TypAt X v} with hSdef
  have hfin : Finite S := by
    have : Set.Finite S := (typSet X.B.I.F (D.host.g 0) (D.host.g 1)).finite_toSet
    exact this.to_subtype
  have hUS : HasProd (fun x : S => localVolumeUnit X ψ x.1) (∏' x : S, localVolumeUnit X ψ x.1) := Multipliable.of_finite.hasProd
  have hUSc : HasProd (fun x : (Sᶜ : Set (PlX X)) => localVolumeUnit X ψ x.1) (∏' v : OrdX X, localVolumeUnit X ψ v.1) := hUo.hasProd
  have hU : HasProd (localVolumeUnit X ψ) ((∏' x : S, localVolumeUnit X ψ x.1) * ∏' v : OrdX X, localVolumeUnit X ψ v.1) :=
    hUS.mul_isCompl isCompl_compl hUSc
  have hPPh : HasProd (fun v : PlX X => ∏ l : Fin (D.R.rS + 1), PPX X u u' ψ l v)
      (∏ l : Fin (D.R.rS + 1), ∏' v : PlX X, PPX X u u' ψ l v) :=
    hasProd_prod fun l _ => (hPP l).1.hasProd
  have hR := hU.mul hPPh
  have hLR : (∏' v : PlX X, ZZX X u u' ψ v) * ∏' v : PlX X, jacX X v =
      ((∏' x : S, localVolumeUnit X ψ x.1) * ∏' v : OrdX X, localVolumeUnit X ψ v.1) *
        ∏ l : Fin (D.R.rS + 1), ∏' v : PlX X, PPX X u u' ψ l v := by
    refine hL.unique ?_
    simpa only [hJ'] using hR
  have hTyp : (∏ p : TypX X, localVolumeUnit X ψ p.1) = ∏' x : S, localVolumeUnit X ψ x.1 := by
    rw [← tprod_fintype (L := SummationFilter.unconditional (TypX X)) (fun p : TypX X => localVolumeUnit X ψ p.1)]
    rfl
  show (∏' v : PlX X, ZZX X u u' ψ v) * ∏' v : PlX X, jacX X v =
    ((∏' v : OrdX X, localVolumeUnit X ψ v.1) * ∏ p : TypX X, localVolumeUnit X ψ p.1) *
      ∏ l : Fin (D.R.rS + 1), ∏' v : PlX X, PPX X u u' ψ l v
  rw [hLR, hTyp]
  ring
end Formalism.L2.SG.Pf
