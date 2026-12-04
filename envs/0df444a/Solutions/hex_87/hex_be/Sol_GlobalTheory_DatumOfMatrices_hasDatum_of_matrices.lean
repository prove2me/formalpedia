-- Prove2me | solution 1 for GlobalTheory.DatumOfMatrices.hasDatum_of_matrices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:15:45.993303+00:00
-- url     : https://prove2.me/submissions/ceb77079-d76e-4aa5-b86d-0f52b538ba28

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichKernelRangeExact
import Definitions.hex_07.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIntegers
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_e3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSumEpsPairingSmul
import Theorems.hex_ee.hex_8d.Thm_GlobalTheory_DatumOfMatrices_eq_sum_epsPairing_smul
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_26.hex_22.Thm_GlobalTheory_DetInv_ker_bC_eq_range_alC_and_ker_alC_eq_range_bC
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_6e.hex_57.Thm_GlobalTheory_PDivGroup_hodgeTate_smul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_74.hex_6b.Thm_GlobalTheory_PDivGroup_resOne_succ
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PDivGroup_resOne_zero
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_d9.hex_cb.Thm_GlobalTheory_PDivGroup_rigLevel_mk
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_PDiv_CocycleSum_val_tmul
import Theorems.hex_bf.hex_a9.Thm_GlobalTheory_PDiv_SemiBialgHom_levelRig_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_37.hex_d4.Thm_GlobalTheory_PDiv_omega_finite_projective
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.PDiv.CocycleSum.val_tmul
attribute [local simp] GlobalTheory.PDiv.SemiBialgHom.levelRig_mk
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.resOne_succ
attribute [local simp] GlobalTheory.PDivGroup.resOne_zero
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.PDivGroup.rigLevel_mk
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply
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
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.DatumOfMatrices
namespace GlobalTheory.DatumOfMatrices
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ (G : PDivGroup p O) (d k : ℕ), d + k = G.height → ∀ (tb : Module.Basis (Fin G.height) ℤ_[p] G.Tate) (χ : Fin G.height → G.dual.Tate) (w : Module.Basis (Fin d) O G.omega) (lb : Module.Basis (Fin k) O G.dual.Lie) (Fa : Matrix (Fin d ⊕ Fin k) (Fin G.height) (Ainf p O)) (Ga : Matrix (Fin G.height) (Fin d ⊕ Fin k) (Ainf p O)) (Ψ Ψ' : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) (Ainf p O)), Ga * Fa = Sandwich.mu ε • (1 : Matrix (Fin G.height) (Fin G.height) (Ainf p O)) → Fa = Ψ * Fa.map (phiInv p O) → Ψ * Ψ' = xi ε • (1 : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) (Ainf p O)) → (∀ m m', epsPairing hε G (tb m) (χ m') = if m = m' then 1 else 0) → (∀ i m, WittVector.fontaineTheta O p (Fa (Sum.inl i) m) = 0) → (∀ j m, WittVector.fontaineTheta O p (Fa (Sum.inr j) m) = lb j (hodgeTate G (tb m))) → (∀ m j, WittVector.fontaineTheta O p (Ga m (Sum.inr j)) = 0) → (∀ m, dlog G (χ m) = ∑ i, WittVector.fontaineTheta O p (Ga m (Sum.inl i)) • w i) → HasDatum hε G := by
  intro p _ C _ _ _ v O _ _ _ _ _ hv ε hε G d k hdk tb χ w lb Fa Ga Ψ Ψ' hGF hF hΨ hpair hθl hθr
    hGr hdlog
  classical
  have := hv.isFractionRing
  have := hv.isIntegrallyClosed
  have : IsIntegrallyClosedIn O C :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn C).1 inferInstance
  obtain ⟨hfin, hproj⟩ := GlobalTheory.PDiv.omega_finite_projective p C v O hv G.dual
  haveI := hfin
  haveI := hproj
  have hζ : IsPrimitiveRoot (root ε).untilt p := by simpa [zeta] using hε 1
  set σ := sumIdx hdk with hσ
  set D := datumOf ε hdk Fa Ga Ψ Ψ' hGF hF hΨ with hD
  have hal : ∀ y a, D.al y (σ a) = ∑ m, WittVector.fontaineTheta O p (Fa a m) * y m := by
    intro y a
    simp [D, datumOf, Datum.al, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, σ]
  have hbb : ∀ y m', D.bb y m' =
      ∑ i, WittVector.fontaineTheta O p (Ga m' (Sum.inl i)) * y (σ (Sum.inl i)) := by
    intro y m'
    have h1 : D.bb y m' = ∑ a, WittVector.fontaineTheta O p (Ga m' a) * y (σ a) := by
      simp only [D, datumOf, Datum.bb, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Matrix.submatrix_apply, id]
      rw [← Equiv.sum_comp σ]
      simp [σ]
    rw [h1, Fintype.sum_sum_type]
    simp [hGr]

  have hbC : ∀ z : Fin G.height → O, GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.bC C D (fun l => algebraMap O C (z l)) =
      fun m' => algebraMap O C (D.bb z m') := by
    intro z
    funext m'
    simp [GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.bC, GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.redC, Datum.bb, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, map_sum, map_mul]
  have halC : ∀ (y : Fin G.height → C) a, GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.alC C D y (σ a) =
      ∑ m, algebraMap O C (WittVector.fontaineTheta O p (Fa a m)) * y m := by
    intro y a
    simp [GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.alC, GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.redC, D, datumOf, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, σ]
  let projL : (Fin G.height → O) →ₗ[O] (Fin d → O) := LinearMap.funLeft O O (σ ∘ Sum.inl)
  let projR : (Fin G.height → O) →ₗ[O] (Fin k → O) := LinearMap.funLeft O O (σ ∘ Sum.inr)
  have hFil : D.Fil = LinearMap.ker projL := by
    ext m
    change D.bb m = 0 ↔ projL m = 0
    constructor
    · intro hm
      have hker : (fun l => algebraMap O C (m l)) ∈ LinearMap.ker (GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.bC C D) := by
        rw [LinearMap.mem_ker, hbC, hm]
        funext m'
        simp
      rw [(GlobalTheory.DetInv.ker_bC_eq_range_alC_and_ker_alC_eq_range_bC p C v O hv ε hζ ℤ_[p]
        G.height D).1] at hker
      obtain ⟨y, hy⟩ := hker
      funext i
      apply hv.hom_inj
      have h1 := congrFun hy (σ (Sum.inl i))
      rw [halC] at h1
      simp only [hθl, map_zero, zero_mul, Finset.sum_const_zero] at h1
      simpa [projL] using h1.symm
    · intro hm
      funext m'
      rw [hbb]
      have h2 : ∀ i, m (σ (Sum.inl i)) = 0 := fun i => congrFun hm i
      simp [h2]

  let coordE : G.dual.omega ≃ₗ[O] (Fin k → O) :=
    Module.evalEquiv O G.dual.omega ≪≫ₗ lb.dualBasis.equivFun
  have hcoordE : ∀ x j, coordE x j = lb j x := by
    intro x j
    simp [coordE]
  let incl : (Fin k → O) →ₗ[O] (Fin G.height → O) :=
    { toFun := fun c l => Sum.elim (0 : Fin d → O) c (σ.symm l)
      map_add' := by
        intro a b
        funext l
        rcases h : σ.symm l with i | j <;> simp [h]
      map_smul' := by
        intro r a
        funext l
        rcases h : σ.symm l with i | j <;> simp [h] }
  have hincl : ∀ c a, incl c (σ a) = Sum.elim (0 : Fin d → O) c a := by
    intro c a
    simp [incl]
  have hinclF : ∀ c, incl c ∈ D.Fil := by
    intro c
    rw [hFil, LinearMap.mem_ker]
    funext i
    simp [projL, hincl]
  let filE : (Fin k → O) ≃ₗ[O] D.Fil :=
    { toFun := fun c => ⟨incl c, hinclF c⟩
      map_add' := by intro a b; ext1; simp
      map_smul' := by intro r a; ext1; simp
      invFun := fun m => projR m
      left_inv := by
        intro c
        funext j
        simp [projR, hincl]
      right_inv := by
        intro m
        ext1
        funext l
        obtain ⟨a, rfl⟩ := σ.surjective l
        have hFil' : ∀ y, y ∈ D.Fil ↔ projL y = 0 := fun y => by rw [hFil, LinearMap.mem_ker]
        have hm : projL (m : Fin G.height → O) = 0 := (hFil' _).1 m.2
        rcases a with i | j
        · simp only [hincl, Sum.elim_inl, Pi.zero_apply]
          exact (congrFun hm i).symm
        · simp [hincl, projR] }
  let fil : G.dual.omega ≃ₗ[O] D.Fil := coordE ≪≫ₗ filE
  have hfil : ∀ x a, (fil x : Fin G.height → O) (σ a) =
      Sum.elim (0 : Fin d → O) (fun j => lb j x) a := by
    intro x a
    change incl (coordE x) (σ a) = _
    rw [hincl]
    congr 1
    funext j
    exact hcoordE x j
  have hsurjL : Function.Surjective projL := by
    intro c
    refine ⟨fun l => Sum.elim c (0 : Fin k → O) (σ.symm l), ?_⟩
    funext i
    simp [projL]
  let lie : ((Fin G.height → O) ⧸ D.Fil) ≃ₗ[O] G.Lie :=
    Submodule.quotEquivOfEq _ _ hFil ≪≫ₗ projL.quotKerEquivOfSurjective hsurjL ≪≫ₗ
      w.dualBasis.equivFun.symm
  have hlie : ∀ m i, lie (D.Fil.mkQ m) (w i) = m (σ (Sum.inl i)) := by
    intro m i
    change (w.dualBasis.equivFun.symm (projL.quotKerEquivOfSurjective hsurjL
      (Submodule.quotEquivOfEq _ _ hFil (D.Fil.mkQ m)))) (w i) = _
    rw [← Module.Basis.dualBasis_equivFun, LinearEquiv.apply_symm_apply]
    rfl

  have hexpHT : ∀ j t, lb j (hodgeTate G t) =
      ∑ m, lb j (hodgeTate G (tb m)) * padicToO p O (tb.repr t m) := by
    intro j t
    conv_lhs => rw [← tb.sum_repr t]
    rw [map_sum (hodgeTate G), map_sum (lb j)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hodgeTate_smul (padicToO p O), map_smul, smul_eq_mul, mul_comm]
  have hχexp : ∀ χ0 : G.dual.Tate, χ0 = ∑ m', epsPairing hε G (tb m') χ0 • χ m' :=
    eq_sum_epsPairing_smul hε C G tb χ hpair
  have he : ∀ i, (tb.equivFun).symm (Pi.single i 1) = tb i := by
    intro i
    simp
  refine ⟨D, tb.equivFun, fil, lie, fun t => ?_, fun x χ0 => ?_⟩
  · funext l
    obtain ⟨a, rfl⟩ := σ.surjective l
    rw [hal, hfil]
    rcases a with i | j
    · simp [hθl]
    · simp only [Sum.elim_inr, hθr, toO, Module.Basis.equivFun_apply]
      rw [hexpHT j t]
  · obtain ⟨m, hm⟩ := D.Fil.mkQ_surjective (lie.symm x)
    have hx : x = lie (D.Fil.mkQ m) := by rw [hm, LinearEquiv.apply_symm_apply]
    subst hx
    rw [LinearEquiv.symm_apply_apply]
    have hbq : bQuot D (D.Fil.mkQ m) = D.bb m := rfl
    rw [hbq]
    have hbbx : ∀ m', D.bb m m' = lie (D.Fil.mkQ m) (dlog G (χ m')) := by
      intro m'
      rw [hbb, hdlog, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hlie, smul_eq_mul]
    rw [pairingO]
    simp only [hbbx, he]
    conv_rhs => rw [hχexp χ0]
    rw [map_sum (dlog G), map_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [dlog_smul (padicToO p O), map_smul, smul_eq_mul, mul_comm]
end GlobalTheory.DatumOfMatrices
