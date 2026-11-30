-- Prove2me | solution 1 for GlobalTheory.TwistDet.exists_subgroup_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:48:40.727995+00:00
-- url     : https://prove2.me/submissions/e657bda1-719b-4a54-9763-71cbe6b2f65b

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9b.hex_2b.Thm_GlobalTheory_TwistDet_antiHom_cConj
import Theorems.hex_c0.hex_75.Thm_GlobalTheory_TwistDet_cConj_mem_ine
import Theorems.hex_86.hex_2d.Thm_GlobalTheory_TwistDet_exists_frob_of_conj
import Theorems.hex_cc.hex_30.Thm_GlobalTheory_TwistDet_exists_isConjPl
import Theorems.hex_88.hex_44.Thm_GlobalTheory_TwistDet_isOpen_comap_cConj
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_TwistDet_isPlaceOver_moveVal_cc
import Theorems.hex_7e.hex_28.Thm_GlobalTheory_TwistDet_mem_placesOver_conj
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.AntiRamConj
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace GlobalTheory.TwistDet
theorem _root_.solution (Y : NExp D.R D.host D.what₂ D.LL0 N X) (i : X.Tw) (z : GE N)
    (hg : ∀ s, goodE Y i s) (h8 : ∀ s, characterTwistExists X Y i s) (h0 : ∀ s P, X.hEig i s 0 P = 1) (hz : IsTameInertiaElementAtTwistPrime X i z) :
    ∃ H : Subgroup (GE N), IsOpen (H : Set (GE N)) ∧ H.Normal ∧ ∀ P P' : PlE D.host, Over P P' →
      IsSplitPl D.host P' → P' ∉ X.S0 i →
      (∀ σ : GE N, IsFrob (N.plOm.1 P) (normV P) σ → ∃ g : GE N, g * σ * g⁻¹ * z⁻¹ ∈ H) →
      ∀ s, IsUnit (1 + ∑ n ∈ Finset.Icc 1 D.R.r,
        ((-1 : X.O i) ^ n * ((normV P' : ℕ) : X.O i) ^ (n * (n - 1) / 2)) * X.hEig i s n P') := by
  choose η hηc _ hηD hηF using fun s => h8 s (hg s)
  let ρ := IsLocalRing.residue (X.O0 i)
  let W : X.Sig i → GE N → Matrix (Fin D.R.r) (Fin D.R.r) (X.O0 i) := fun s g =>
    ((η s g : (X.O0 i)ˣ) : X.O0 i) • ((X.rhoS i s g : GL (Fin D.R.r) (X.O0 i)) : Matrix _ _ (X.O0 i))
  let Wb : X.Sig i → GE N →* Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (X.O0 i)) := fun s =>
    { toFun := fun g => (W s g).map ρ
      map_one' := by simp [W]
      map_mul' := fun g h => by
        rw [← Matrix.map_mul]
        simp only [W, map_mul, Units.val_mul, smul_mul_smul_comm] }
  have hm : IsOpen (IsLocalRing.maximalIdeal (X.O0 i) : Set (X.O0 i)) := by
    simpa using (isAdic_iff.1 (X.twistBaseCoefficientRing_isAdic i)).1 1
  have hopen : ∀ s, IsOpen ((Wb s).ker : Set (GE N)) := by
    intro s
    have hc : Continuous (W s) := (hηc s).smul (X.rhoS_cont i s)
    have e : ((Wb s).ker : Set (GE N)) = ⋂ a, ⋂ b, (fun g => W s g a b - (1 : Matrix _ _ (X.O0 i)) a b) ⁻¹'
        (IsLocalRing.maximalIdeal (X.O0 i) : Set (X.O0 i)) := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_preimage,
        ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero, ← Matrix.ext_iff]
      refine forall₂_congr fun a b => ?_
      have : (1 : Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (X.O0 i))) a b =
          ρ ((1 : Matrix (Fin D.R.r) (Fin D.R.r) (X.O0 i)) a b) := by
        simp [Matrix.one_apply, apply_ite]
      rw [this]
      rfl
    rw [e]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      hm.preimage ((hc.matrix_elem a b).sub continuous_const)
  let H₀ : Subgroup (GE N) := ⨅ s, (Wb s).ker
  have hH₀ : IsOpen (H₀ : Set (GE N)) := by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hopen
  have hn₀ : H₀.Normal := Subgroup.normal_iInf_normal fun s => inferInstance
  refine ⟨H₀ ⊓ H₀.comap (cConj X), hH₀.inter (isOpen_comap_cConj X hH₀), inferInstance, ?_⟩
  intro P P' hPP' hs hS hF s
  obtain ⟨v, hv, A, hA, hzA, hu, -⟩ := hz
  set δ := X.delta i z with hδ
  have hsc : ∀ z' : GE N, (X.delta i z' = δ ∨ X.delta i z' = δ⁻¹) → (∃ v ∈ X.pD i, ∃ A : ValuationSubring N.Om,
      IsPlaceOver A v ∧ z' ∈ Ine (F := D.host.E) A) → ∀ σ g : GE N, g * σ * g⁻¹ * z'⁻¹ ∈ H₀ →
      ∃ c : (X.O0 i)ˣ, (c = δ ∨ c = δ⁻¹) ∧ Wb s σ⁻¹ = ρ c • (1 : Matrix _ _ _) := by
    rintro z' hz' ⟨v, hv, A, hA, hzA⟩ σ g hH
    have h1 : ∃ c : (X.O0 i)ˣ, (c = δ ∨ c = δ⁻¹) ∧ W s z'⁻¹ = (c : X.O0 i) • (1 : Matrix _ _ _) := by
      rcases hηD s v hv A hA with h | h
      · refine ⟨_, ?_, h _ (inv_mem hzA)⟩
        rw [map_inv]
        rcases hz' with e | e
        · exact Or.inr (by rw [e])
        · exact Or.inl (by rw [e, inv_inv])
      · refine ⟨_, ?_, h _ (inv_mem hzA)⟩
        rw [map_inv, inv_inv]; exact hz'
    obtain ⟨c, hc, hW⟩ := h1
    refine ⟨c, hc, ?_⟩
    have h2 : Wb s z'⁻¹ = ρ c • (1 : Matrix _ _ _) := by
      change (W s z'⁻¹).map ρ = _
      rw [hW]
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab]
    have h3 : Wb s (g * σ * g⁻¹ * z'⁻¹)⁻¹ = 1 := Subgroup.mem_iInf.1 (inv_mem hH) s
    have e : σ⁻¹ = g⁻¹ * (z'⁻¹ * (g * σ * g⁻¹ * z'⁻¹)⁻¹) * g := by group
    rw [e, map_mul, map_mul, map_mul, h2, h3, mul_one, mul_smul_comm, mul_one, smul_mul_assoc, ← map_mul,
      inv_mul_cancel, map_one]
  obtain ⟨σ, hσ⟩ := exists_isFrob (F := D.host.E) (N.plOm.2 P')
  have h4 : ∃ c : (X.O0 i)ˣ, (c = δ ∨ c = δ⁻¹) ∧ Wb s σ⁻¹ = ρ c • (1 : Matrix _ _ _) := by
    rcases hPP' with rfl | hPP'
    · obtain ⟨g, hg⟩ := hF σ hσ
      exact hsc z (Or.inl rfl) ⟨v, hv, A, hA, hzA⟩ σ g hg.1
    · obtain ⟨σ₀, g', hσ₀, rfl⟩ := exists_frob_of_conj X hPP' hσ
      obtain ⟨g, hg⟩ := hF σ₀ hσ₀
      obtain ⟨v', hv'⟩ := exists_isConjPl v
      refine hsc (cConj X z) (Or.inr (antiHom_cConj X (X.delta_anti i) z))
        ⟨v', ?_, _, isPlaceOver_moveVal_cc X hv' hA, cConj_mem_ine X hzA⟩ _ (cConj X g * g'⁻¹) ?_
      · rw [← Finset.mem_coe, X.pD_eq] at hv ⊢
        exact mem_placesOver_conj hv' hv
      · have : cConj X (g * σ₀ * g⁻¹ * z⁻¹) ∈ H₀ := hg.2
        rw [map_mul, map_mul, map_mul, map_inv, map_inv] at this
        convert this using 1
        group
  obtain ⟨c, hc, hW⟩ := h4
  have h5 := hηF s P' hS hs σ⁻¹ (by rwa [inv_inv])
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), h0] at h5
  have e6 : Finset.Ico (0 + 1) (D.R.r + 1) = Finset.Icc 1 D.R.r := by
    ext a; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [e6] at h5
  simp only [pow_zero, zero_mul, Nat.zero_div, mul_one] at h5
  rw [h5]
  refine IsUnit.map _ ?_
  have hc1 : IsUnit (1 - (c : X.O0 i)) := by
    have hu1 : IsUnit ((δ : X.O0 i) - 1) :=
      isUnit_of_mul_isUnit_left (y := (δ : X.O0 i) + 1) (by convert hu using 1; ring)
    rcases hc with rfl | rfl
    · simpa using hu1.neg
    · have : 1 - ((δ⁻¹ : (X.O0 i)ˣ) : X.O0 i) = ((δ⁻¹ : (X.O0 i)ˣ) : X.O0 i) * ((δ : X.O0 i) - 1) := by
        rw [mul_sub, Units.inv_mul, mul_one]
      rw [this]
      exact (Units.isUnit _).mul hu1
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, map_sub, map_one]
  have e7 : (IsLocalRing.residue (X.O0 i)).mapMatrix (W s σ⁻¹) = ρ c • (1 : Matrix _ _ _) := hW
  rw [e7]
  have e8 : (1 : Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (X.O0 i))) - ρ c • 1 =
      ρ (1 - c) • (1 : Matrix _ _ _) := by rw [map_sub, map_one, sub_smul, one_smul]
  rw [e8, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ (hc1.map ρ).ne_zero
end GlobalTheory.TwistDet
