-- Prove2me | solution 1 for GlobalTheory.BSP.SatMod.abstract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:11:19.727923+00:00
-- url     : https://prove2.me/submissions/85cc3dfa-0fb2-48de-add9-7806dd7d5add

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_13.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEvWIsUnitInjectiveDvd
import Definitions.hex_41.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDivisibilityBreuilKisinFacts
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinOEModPrimeLaurentField
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Definitions.hex_6e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmodEqIffDvd
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfClosedMembershipLimit
import Theorems.hex_8c.hex_56.Thm_GlobalTheory_BSP_SatMod_approx
import Theorems.hex_05.hex_e6.Thm_GlobalTheory_BSP_SatMod_le_of_det_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_fe.Thm_GlobalTheory_FrobInt_approx
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.SatMod
namespace GlobalTheory.BSP.SatMod
theorem _root_.solution {S R A F : Type} [CommRing S] [CommRing A] [IsDomain A] [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Field F] (l : ℕ) (ev : S →+* A) (red : S →+* R) (hred : Function.Surjective red)
    (cc : A →+* F) (eb : R →+* F) (heb : Function.Injective eb) (hc : ∀ s, cc (ev s) = eb (red s))
    (hcc : ∀ x, cc x = 0 → (l : A) ∣ x) {d : ℕ}
    (mem : (Fin d → A) → Prop) (h0 : mem 0) (hadd : ∀ y z, mem y → mem z → mem (y + z))
    (hsm : ∀ (c : S) y, mem y → mem (fun a => ev c * y a))
    (hsat : ∀ y, mem (fun a => (l : A) * y a) → mem y)
    (hA : ∀ x : A, (∀ k : ℕ, (l : A) ^ k ∣ x) → x = 0)
    (hS : ∀ f : ℕ → S, (∀ k, (l : S) ^ k ∣ f (k + 1) - f k) → ∃ z, ∀ k, (l : S) ^ k ∣ z - f k)
    (Y1 : Matrix (Fin d) (Fin d) A) (hY1 : Y1.det ≠ 0) (hm1 : ∀ c : Fin d → S, mem (Y1 *ᵥ fun a => ev (c a)))
    (P : Matrix (Fin d) (Fin d) F) (hP : P.det ≠ 0)
    (hPm : ∀ y, mem y → ∃ r : Fin d → R, (P *ᵥ fun a => cc (y a)) = fun a => eb (r a)) :
    ∃ Y : Matrix (Fin d) (Fin d) A, (Y.map cc).det ≠ 0 ∧
      ∀ y, mem y ↔ ∃ c : Fin d → S, y = Y *ᵥ fun a => ev (c a) := by
  classical
  let L : Submodule R (Fin d → R) :=
    { carrier := {r | ∃ y, mem y ∧ (P *ᵥ fun a => cc (y a)) = fun a => eb (r a)}
      zero_mem' := ⟨0, h0, by ext i; simp [mulVec, dotProduct]⟩
      add_mem' := by
        rintro r r' ⟨y, hy, h⟩ ⟨y', hy', h'⟩
        refine ⟨y + y', hadd _ _ hy hy', funext fun i => ?_⟩
        have e := congrFun h i
        have e' := congrFun h' i
        simp only [mulVec, dotProduct, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib] at e e' ⊢
        rw [e, e']
      smul_mem' := by
        rintro t r ⟨y, hy, h⟩
        obtain ⟨s, rfl⟩ := hred t
        refine ⟨_, hsm s y hy, funext fun i => ?_⟩
        have e := congrFun h i
        simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_mul, hc] at e ⊢
        rw [← e, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring }
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin d)) L
  have hli : LinearIndependent R fun j => (b j : Fin d → R) := b.linearIndependent.map' L.subtype L.ker_subtype
  have hnd : n ≤ d := by simpa using hli.fintype_card_le_finrank
  have hb : ∀ j, ∃ y, mem y ∧ (P *ᵥ fun a => cc (y a)) = fun a => eb ((b j : Fin d → R) a) := fun j => (b j).2
  choose yb hyb hyb' using hb
  let Y : Matrix (Fin d) (Fin n) A := Matrix.of fun i j => yb j i
  let B : Matrix (Fin d) (Fin n) R := Matrix.of fun i j => (b j : Fin d → R) i
  have hPY : P * Y.map cc = B.map eb := by
    ext i j
    exact congrFun (hyb' j) i
  have hY : ∀ c : Fin n → S, mem (Y *ᵥ fun a => ev (c a)) := by
    intro c
    have : ∀ T : Finset (Fin n), mem (∑ j ∈ T, fun i => ev (c j) * yb j i) := fun T =>
      Finset.sum_induction _ mem hadd h0 fun j _ => hsm _ _ (hyb j)
    convert this Finset.univ using 1
    funext i
    simp [mulVec, dotProduct, Y, Finset.sum_apply, mul_comm]
  have hgen : ∀ y, mem y → ∃ c : Fin n → S, ∀ i, (l : A) ∣ y i - (Y *ᵥ fun a => ev (c a)) i := by
    intro y hy
    obtain ⟨r, hr⟩ := hPm y hy
    choose c hc' using fun j => hred (b.repr ⟨r, y, hy, hr⟩ j)
    refine ⟨c, fun i => hcc _ ?_⟩
    have e1 : r = B *ᵥ fun j => red (c j) := by
      have := congrArg (fun x : L => (x : Fin d → R)) (b.sum_repr ⟨r, y, hy, hr⟩)
      funext i
      have := congrFun this i
      simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at this
      rw [← this]
      simp [mulVec, dotProduct, B, hc', mul_comm]
    have e2 : P *ᵥ ((fun a => cc (y a)) - Y.map cc *ᵥ fun j => eb (red (c j))) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, hPY, hr, e1]
      funext i
      simp [mulVec, dotProduct]
    have e3 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hP e2) i
    simpa [mulVec, dotProduct, hc] using e3
  have hall := approx l ev mem hadd hsm hsat hA hS Y hY hgen
  have hdn : d ≤ n := by
    choose C hC using fun j => hall _ (hm1 (Pi.single j 1))
    refine le_of_det_ne_zero Y (Matrix.of fun a j => ev (C j a)) ?_
    convert hY1 using 2
    ext i j
    have := congrFun (hC j) i
    simp only [mulVec, dotProduct, Pi.single_apply, apply_ite ev, map_one, map_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [this]; rfl
  obtain rfl : n = d := le_antisymm hnd hdn
  refine ⟨Y, fun h => ?_, fun y => ⟨hall y, fun ⟨c, hc⟩ => hc ▸ hY c⟩⟩
  have hB : B.det ≠ 0 := by
    intro hB
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hB
    have : Function.Injective B.mulVec := Matrix.mulVec_injective_iff.2 hli
    exact hv (this (by rw [hv0, mulVec_zero]))
  have := congrArg Matrix.det hPY
  rw [det_mul, h, mul_zero, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
  exact hB (heb (by rw [← this, map_zero]))
end GlobalTheory.BSP.SatMod
