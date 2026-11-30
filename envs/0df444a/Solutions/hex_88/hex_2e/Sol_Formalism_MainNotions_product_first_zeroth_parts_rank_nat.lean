-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.rank_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:18:43.35471+00:00
-- url     : https://prove2.me/submissions/36366d16-96a9-43c1-ae55-4b2f6e26c1ef

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_1e.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_finrankFiberSumZero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_5d.hex_d7.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_units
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
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (W : FreeT D u) :
    (D.mem u).A.du * ((D.mem u).A.T - 1) ^ D.R.f = D.duS u * ((D.mem u).A.T - 1 - 1) ^ D.R.f := by
  have : Fact ((D.mem u).A.T).Prime := ⟨(D.mem u).A.T_prime⟩
  let jU : ∀ v : (D.mem u).A.vT, (ZMod (D.mem u).A.T)ˣ ≃* ((D.mem u).A.Fv v)ˣ := fun v =>
    Units.mapEquiv (ZMod.ringEquivOfPrime ((D.mem u).A.Fv v) (D.mem u).A.T_prime ((D.mem u).A.card_Fv v)).toMulEquiv
  let J : ((D.mem u).A.vT → (ZMod (D.mem u).A.T)ˣ) ≃* (∀ v : (D.mem u).A.vT, ((D.mem u).A.Fv v)ˣ) :=
    MulEquiv.piCongrRight jU
  let _ : MulAction ((D.mem u).A.vT → (ZMod (D.mem u).A.T)ˣ) W.X := MulAction.compHom W.X J.toMonoidHom
  have hsm : ∀ (g : (D.mem u).A.vT → (ZMod (D.mem u).A.T)ˣ) (x : W.X), g • x = J g • x := fun _ _ => rfl
  have hJ : ∀ v c, J (Pi.mulSingle v c) = Pi.mulSingle v (jU v c) := by
    intro v c; funext w
    exact Pi.apply_mulSingle (fun w => (jU w : _ → _)) (fun w => map_one (jU w)) v c w
  have hfree : ∀ (g : (D.mem u).A.vT → (ZMod (D.mem u).A.T)ˣ) (x : W.X), g • x = x → g = 1 := by
    intro g x h
    have := W.free (J g) x h
    exact J.injective (by rw [this, map_one])
  have T2 := Formalism.LogVandermondeBounds.product_first_zeroth_parts.finrankFiberSumZero (D.mem u).A.vT (ZMod (D.mem u).A.T)ˣ W.X ℂ hfree
  have hsum : ∀ (ξ : W.X → ℂ) v x, ∑ c : (ZMod (D.mem u).A.T)ˣ,
      ξ ((Pi.mulSingle v c : (D.mem u).A.vT → (ZMod (D.mem u).A.T)ˣ) • x) =
      ∑ a, ξ ((Pi.mulSingle v a : ∀ v : (D.mem u).A.vT, ((D.mem u).A.Fv v)ˣ) • x) := by
    intro ξ v x
    refine Fintype.sum_equiv (jU v).toEquiv _ _ (fun c => ?_)
    rw [hsm, hJ]; rfl
  let R' : Submodule ℂ (D.mem u).A.Mu0 := Submodule.comap (D.mem u).A.Mu0.subtype (D.mem u).A.Mram
  have hmap : R'.map (W.Θ : (D.mem u).A.Mu0 →ₗ[ℂ] (W.X → ℂ)) =
      Formalism.LogVandermondeBounds.product_first_zeroth_parts.ramSub (D.mem u).A.vT (ZMod (D.mem u).A.T)ˣ W.X ℂ := by
    ext ξ
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      intro v x
      have hφ' : (φ : Fn D u 0) ∈ (D.mem u).A.Mram := hφ
      have h0 : (D.mem u).A.Nm v φ = 0 := (Submodule.mem_iInf _).mp hφ'.2 v
      have e := W.key v φ x
      rw [hsum]
      show ∑ a, W.Θ φ _ = 0
      rw [e]
      have : (⟨(D.mem u).A.Nm v φ, NmA_mem v φ⟩ : (D.mem u).A.Mu0) = 0 := Subtype.ext h0
      rw [this, map_zero]; rfl
    · intro hξ
      refine ⟨W.Θ.symm ξ, ?_, by simp⟩
      show ((W.Θ.symm ξ : (D.mem u).A.Mu0) : Fn D u 0) ∈ (D.mem u).A.Mram
      refine ⟨(W.Θ.symm ξ).2, (Submodule.mem_iInf _).mpr (fun v => ?_)⟩
      have : (⟨(D.mem u).A.Nm v (W.Θ.symm ξ), NmA_mem v _⟩ : (D.mem u).A.Mu0) = 0 := by
        apply W.Θ.injective
        funext x
        rw [← W.key v _ x, map_zero, LinearEquiv.apply_symm_apply, ← hsum]
        exact hξ v x
      exact congrArg Subtype.val this
  have hdu : (D.mem u).A.du =
      Module.finrank ℂ (Formalism.LogVandermondeBounds.product_first_zeroth_parts.ramSub (D.mem u).A.vT (ZMod (D.mem u).A.T)ˣ W.X ℂ) := by
    rw [← hmap]
    unfold ColumnsAtT.du
    rw [← (Submodule.comapSubtypeEquivOfLe (show (D.mem u).A.Mram ≤ (D.mem u).A.Mu0 from inf_le_left)).finrank_eq]
    exact (W.Θ.submoduleMap R').finrank_eq
  have hd : D.duS u = Fintype.card W.X := by
    unfold D7.duS
    rw [W.Θ.finrank_eq, Module.finrank_fintype_fun_eq_card]
  rw [hdu, hd, ← (D.mem u).A.card_vT, ← ZMod.card_units (D.mem u).A.T]
  exact T2
end Formalism.MainNotions.product_first_zeroth_parts
