-- Prove2me | solution 1 for GlobalTheory.UnitModel.invariants_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:28:47.021711+00:00
-- url     : https://prove2.me/submissions/e4b6587f-8c17-4b58-88e7-754402afbece

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_62.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFieldCmCurvesUnitDiscriminant
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
import Definitions.hex_d9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRelationGradient
import Definitions.hex_6f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FirstOrderRigid
import Definitions.hex_50.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsogenyNumeratorCoeffNormLeOne
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_6b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointsDistinctModMaximalIdeal
import Definitions.hex_ee.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RelIndexMapMulLeftLatticeOfSqEqNeg
import Definitions.hex_e9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulSqrtNegOddPolynomialIdentity
import Definitions.hex_cd.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointTransportEmbedding
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Theorems.hex_68.hex_4b.Thm_GlobalTheory_UnitModel_coeff_fstP
import Theorems.hex_11.hex_14.Thm_GlobalTheory_UnitModel_coeff_sndP
import Theorems.hex_75.hex_fb.Thm_GlobalTheory_UnitModel_rigid
import Theorems.hex_38.hex_ca.Thm_GlobalTheory_UnitModel_norm_natCast_eq_one
import Theorems.hex_e6.hex_f1.Thm_GlobalTheory_UnitModel_norm_le_one_of_mem_Wp
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_d8.hex_6a.Thm_GlobalTheory_TorsionIntegral_norm_x_le_one_of_nsmul_eq_zero
import Theorems.hex_fc.hex_47.Thm_GlobalTheory_exists_mem_Wp_norm_sub_lt_one
import Theorems.hex_4c.hex_5e.Thm_GlobalTheory_exists_mul_sqrt_neg_odd_polynomial_identity
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_99.hex_d6.Thm_GlobalTheory_relIndex_map_mulLeft_lattice_of_sq_eq_neg
import Theorems.hex_87.hex_38.Thm_GlobalTheory_torsion_point_transport_embedding
import Theorems.hex_c1.hex_38.Thm_GlobalTheory_torsion_points_distinct_mod_maximal_ideal
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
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


attribute [local simp] GlobalTheory.UnitModel.coeff_fstP
attribute [local simp] GlobalTheory.UnitModel.coeff_sndP

set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum Polynomial
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.UnitModel
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.UnitModel
theorem _root_.solution (hp : 5 ≤ p) (lam : Qbar →+* ℂ_[p]) (L : PeriodPair) (A B α : Qbar) (m : ℕ)
    (eA : (A : ℂ) = -L.g₂ / 4) (eB : (B : ℂ) = -L.g₃ / 4) (hΔ : -16 * (4 * A ^ 3 + 27 * B ^ 2) = 1)
    (hA : ‖lam A‖ ≤ 1) (hB : ‖lam B‖ ≤ 1) (hm : ¬ p ∣ 2 * m + 1) (hα : α ^ 2 = -(2 * (m : Qbar) + 1))
    (hL : ∀ l ∈ L.lattice, (α : ℂ) * l ∈ L.lattice)
    (ht : ∀ t ∉ L.lattice, ((2 * m + 1 : ℕ) : ℂ) * t ∈ L.lattice →
      L.weierstrassP t ∈ Qbar ∧ L.derivWeierstrassP t ∈ Qbar) :
    lam A ∈ GL3Theta.Wp p ∧ lam B ∈ GL3Theta.Wp p := by
  let i : Qbar →+* ℂ := Qbar.val.toRingHom
  have hi : ∀ x : Qbar, i x = x := fun _ => rfl
  have hα' : (α : ℂ) ^ 2 = -(2 * (m : ℂ) + 1) := by
    have := congrArg i hα
    simp only [map_pow, map_neg, map_add, map_mul, map_ofNat, map_one, map_natCast] at this
    exact this
  have tor : ∀ t, (α : ℂ) * t ∈ L.lattice → ((2 * m + 1 : ℕ) : ℂ) * t ∈ L.lattice := fun t h => by
    have := L.lattice.neg_mem (hL _ h)
    rwa [show -((α : ℂ) * (α * t)) = ((2 * m + 1 : ℕ) : ℂ) * t by push_cast; linear_combination (-t) * hα'] at this
  have g2m : L.g₂ ∈ Qbar := by
    rw [show L.g₂ = -4 * (A : ℂ) by rw [eA]; ring]
    exact mul_mem (neg_mem (ofNat_mem _ 4)) A.2
  have g3m : L.g₃ ∈ Qbar := by
    rw [show L.g₃ = -4 * (B : ℂ) by rw [eB]; ring]
    exact mul_mem (neg_mem (ofNat_mem _ 4)) B.2
  obtain ⟨n, h, hn, hh, dn, dh, hc, hk, hr, e⟩ := GlobalTheory.exists_mul_sqrt_neg_odd_polynomial_identity L α m Qbar.toSubfield hα' hL
    (GlobalTheory.relIndex_map_mulLeft_lattice_of_sq_eq_neg L α (2 * m + 1) (by omega) (by push_cast; exact hα') hL) g2m g3m α.2
    fun t h1 h2 => (ht t h1 (tor t h2)).1
  obtain ⟨n₀, hn₀, dn₀, mn₀⟩ := lifts_and_natDegree_eq_and_monic (f := i) (p := n)
    ((lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, hk j⟩, rfl⟩) hn
  obtain ⟨T, hT⟩ : ∃ T : Multiset Qbar, T.map i = h.roots :=
    ⟨h.roots.attach.map fun r => ⟨r.1, by
      obtain ⟨t, h1, h2, h3⟩ := hr _ ((mem_roots hh.ne_zero).1 r.2)
      exact h3 ▸ (ht t h1 (tor t h2)).1⟩, by simp [hi]⟩
  set h₀ := (T.map fun r => X - C r).prod with h₀_def
  have hh₀ : h₀.map i = h := by
    rw [(IsAlgClosed.splits h).eq_prod_roots_of_monic hh, ← hT, Polynomial.map_multiset_prod]
    simp
  have mh₀ : h₀.Monic := monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r
  have e₀ : (X ^ 3 + C A * X + C B) * (derivative n₀ * h₀ - 2 * n₀ * derivative h₀) ^ 2 =
      n₀ ^ 3 + C (α ^ 4 * A) * n₀ * h₀ ^ 4 + C (α ^ 6 * B) * h₀ ^ 6 := by
    apply map_injective i i.injective
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_C, map_X,
      Polynomial.map_ofNat, ← derivative_map, hh₀, hn₀, map_mul, map_pow, hi, eA, eB]
    simpa only [map_mul, map_pow] using e
  have pts : ∀ x, (h₀.map lam).IsRoot x → ∃ (y : ℂ_[p])
      (hxy : (⟨0, 0, 0, lam A, lam B⟩ : WeierstrassCurve ℂ_[p]).toAffine.Nonsingular x y),
      (2 * m + 1) • (WeierstrassCurve.Affine.Point.some x y hxy) = 0 := fun x hx => by
    rw [IsRoot, h₀_def, Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.prod_eq_zero_iff] at hx
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp_apply, Polynomial.map_sub, map_X, map_C,
      eval_sub, eval_X, eval_C, sub_eq_zero] at hx
    obtain ⟨r, hrT, rfl⟩ := hx
    obtain ⟨t, h1, h2, h3⟩ := hr (i r) ((mem_roots hh.ne_zero).1 (hT ▸ Multiset.mem_map_of_mem i hrT))
    let y : Qbar := ⟨L.derivWeierstrassP t / 2, div_mem (ht t h1 (tor t h2)).2 (ofNat_mem _ 2)⟩
    have z : (2 * m + 1) • latticePoint L t = 0 := by
      rw [← latticePointHom_apply, ← map_nsmul, latticePointHom_apply, nsmul_eq_mul]
      exact latticePoint_of_mem L (tor t h2)
    rw [latticePoint_of_notMem L h1] at z
    have key : ∀ (V : WeierstrassCurve ℂ) (a b : ℂ) (hab : V.toAffine.Nonsingular a b), V = ⟨0, 0, 0, i A, i B⟩ →
        a = i r → b = i y → (2 * m + 1) • (WeierstrassCurve.Affine.Point.some a b hab) = 0 →
        ∃ h' : (⟨0, 0, 0, lam A, lam B⟩ : WeierstrassCurve ℂ_[p]).toAffine.Nonsingular (lam r) (lam y),
          (2 * m + 1) • (WeierstrassCurve.Affine.Point.some _ _ h') = 0 := by
      rintro _ _ _ hab rfl rfl rfl z
      exact GlobalTheory.torsion_point_transport_embedding Qbar ℂ ℂ_[p] i lam A B r y _ hab z
    exact ⟨lam y, key _ _ _ _ (by rw [latticeCurve, hi, hi, eA, eB]) h3 rfl z⟩
  have n2 : ‖(2 : ℂ_[p])‖ = 1 := norm_natCast_eq_one (N := 2) fun h => by have := Nat.le_of_dvd two_pos h; omega
  have n3 : ‖(3 : ℂ_[p])‖ = 1 := norm_natCast_eq_one (N := 3) fun h => by have := Nat.le_of_dvd three_pos h; omega
  have nN := norm_natCast_eq_one hm
  have hΔ' : -16 * (4 * lam A ^ 3 + 27 * lam B ^ 2) = 1 := by
    simpa only [map_mul, map_add, map_pow, map_neg, map_ofNat, map_one] using congrArg lam hΔ
  have hsq : lam α ^ 2 = -(2 * (m : ℂ_[p]) + 1) := by
    simpa only [map_pow, map_neg, map_add, map_mul, map_ofNat, map_one, map_natCast] using congrArg lam hα
  have na : ‖lam α‖ = 1 := by
    have := congrArg norm hsq
    push_cast at nN
    rw [norm_pow, norm_neg, nN] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have nD : ‖4 * lam A ^ 3 + 27 * lam B ^ 2‖ = 1 := by
    have := congrArg norm hΔ'
    rwa [norm_mul, norm_neg, show (16 : ℂ_[p]) = 2 ^ 4 by norm_num, norm_pow, n2, one_pow, one_mul, norm_one] at this
  have tI := fun x y h => GlobalTheory.TorsionIntegral.norm_x_le_one_of_nsmul_eq_zero ℂ_[p] (lam A) (lam B) (2 * m + 1) x y h hA hB nN
  have tU := GlobalTheory.torsion_points_distinct_mod_maximal_ideal ℂ_[p] (lam A) (lam B) (2 * m + 1) hA hB n2 nD (odd_two_mul_add_one m) tI
  refine rigid (GL3Theta.Wp p) (Subring.isClosed_topologicalClosure _) (fun _ => norm_le_one_of_mem_Wp)
    (GlobalTheory.exists_mem_Wp_norm_sub_lt_one p) (n := n₀.map lam) (h := h₀.map lam) n2 n3 hA hB na hsq hΔ' (mn₀.map _) (mh₀.map _)
    (by rw [mn₀.natDegree_map, dn₀, dn]) (by rw [mh₀.natDegree_map, ← mh₀.natDegree_map i, hh₀, dh])
    (IsAlgClosed.splits _) ?_ ?_ ?_ ?_ ?_
  · rw [isCoprime_map, ← isCoprime_map i, hn₀, hh₀]
    exact hc
  · simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_C, map_X,
      Polynomial.map_ofNat, ← derivative_map, map_mul, map_pow] using congrArg (Polynomial.map lam) e₀
  · intro x hx
    obtain ⟨y, hxy, z⟩ := pts x hx
    exact tI x y hxy z
  · intro x hx
    obtain ⟨y, hxy, z⟩ := pts x hx
    exact (tU x y hxy z).1
  · intro x x' hx hx'
    obtain ⟨y, hxy, z⟩ := pts x hx
    obtain ⟨y', hxy', z'⟩ := pts x' hx'
    exact (tU x y hxy z).2 x' y' hxy' z'
end GlobalTheory.UnitModel
