-- Prove2me | solution 1 for GlobalTheory.UnitModel.rigid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:47:01.299949+00:00
-- url     : https://prove2.me/submissions/6b4286ee-4f6b-4ead-a8b2-304224c190c1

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
import Theorems.hex_88.hex_fe.Thm_GlobalTheory_UnitModel_fstP_sub
import Theorems.hex_50.hex_f7.Thm_GlobalTheory_UnitModel_fstP_mul
import Theorems.hex_06.hex_84.Thm_GlobalTheory_UnitModel_fstP_C
import Theorems.hex_27.hex_62.Thm_GlobalTheory_UnitModel_fstP_X
import Theorems.hex_df.hex_88.Thm_GlobalTheory_UnitModel_fstP_derivative
import Theorems.hex_69.hex_8e.Thm_GlobalTheory_UnitModel_snd_eval
import Theorems.hex_7c.hex_b3.Thm_GlobalTheory_UnitModel_rigid_dual
import Theorems.hex_1d.hex_29.Thm_GlobalTheory_UnitModel_norm_le_one_of_mem_closure
import Theorems.hex_aa.hex_7d.Thm_GlobalTheory_UnitModel_units_at_root
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_75.hex_aa.Thm_Formalism_FrobeniusOrbits_ThickExists_coeff_zero
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1a.hex_b5.Thm_GlobalTheory_UnramifiedHensel_subset_of_unramified
import Theorems.hex_0c.hex_1d.Thm_GlobalTheory_isogeny_numerator_coeff_norm_le_one
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.UnitModel
theorem _root_.solution (W : Subring K) (hW : IsClosed (W : Set K)) (hW1 : ∀ w ∈ W, ‖w‖ ≤ 1)
    (hW2 : ∀ x : K, ‖x‖ ≤ 1 → ∃ w ∈ W, ‖x - w‖ < 1) {A B a : K} {m : ℕ} {n h : K[X]}
    (h2 : ‖(2 : K)‖ = 1) (h3 : ‖(3 : K)‖ = 1) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (ha : ‖a‖ = 1)
    (hsq : a ^ 2 = -(2 * (m : K) + 1)) (hΔ : -16 * (4 * A ^ 3 + 27 * B ^ 2) = 1) (hn : n.Monic) (hh : h.Monic)
    (dn : n.natDegree = 2 * m + 1) (dh : h.natDegree = m) (hs : h.Splits) (hc : IsCoprime n h)
    (e : (X ^ 3 + C A * X + C B) * (derivative n * h - 2 * n * derivative h) ^ 2 =
      n ^ 3 + C (a ^ 4 * A) * n * h ^ 4 + C (a ^ 6 * B) * h ^ 6)
    (hI : ∀ x, h.IsRoot x → ‖x‖ ≤ 1) (hF : ∀ x, h.IsRoot x → ‖x ^ 3 + A * x + B‖ = 1)
    (hd : ∀ x y, h.IsRoot x → h.IsRoot y → x ≠ y → ‖x - y‖ = 1) : A ∈ W ∧ B ∈ W := by
  have hprod := hs.eq_prod_roots_of_monic hh
  have lift_h : ∀ S : Subring K, (∀ x, h.IsRoot x → x ∈ S) →
      ∃ T : Multiset S, (T.map fun r => X - C r).prod.map S.subtype = h := fun S hS => by
    obtain ⟨T, hT⟩ : ∃ T : Multiset S, T.map S.subtype = h.roots :=
      ⟨h.roots.attach.map fun r => ⟨r.1, hS _ ((mem_roots hh.ne_zero).1 r.2)⟩, by simp⟩
    refine ⟨T, ?_⟩
    rw [hprod, ← hT, Polynomial.map_multiset_prod]
    simp
  have hhI : ∀ i, ‖h.coeff i‖ ≤ 1 := fun i => by
    obtain ⟨T, hT⟩ := lift_h (Subring.closure {x | ‖x‖ ≤ 1}) fun x hx => Subring.subset_closure (hI x hx)
    rw [← hT, coeff_map]
    exact norm_le_one_of_mem_closure (fun _ h => h) (Subtype.prop _)
  have hnI := GlobalTheory.isogeny_numerator_coeff_norm_le_one K A B _ _ n h hA hB (by simpa [ha] using hA) (by simpa [ha] using hB) hhI e
  set s : Set K := {A, B, a} ∪ {x | h.IsRoot x} ∪ Set.range n.coeff with hs_def
  have hfin : s.Finite := by
    refine ((Set.toFinite _).union ?_).union ?_
    · exact (h.roots.toFinset.finite_toSet).subset fun x hx => by simpa [hh.ne_zero] using hx
    · refine ((n.coeffs.finite_toSet).insert 0).subset ?_
      rintro _ ⟨i, rfl⟩
      by_cases hi : n.coeff i = 0
      · exact Or.inl hi
      · exact Or.inr (coeff_mem_coeffs hi)
  have key := GlobalTheory.UnramifiedHensel.subset_of_unramified K W hW hW1 hW2 s hfin ?_ ?_
  · exact ⟨key (by simp [s]), key (by simp [s])⟩
  · rintro x (((rfl | rfl | rfl) | hx) | ⟨i, rfl⟩)
    exacts [hA, hB, ha.le, hI x hx, hnI i]
  have hS : ∀ x ∈ s, x ∈ Subring.closure ((W : Set K) ∪ s) := fun x hx => Subring.subset_closure (Or.inr hx)
  generalize Subring.closure ((W : Set K) ∪ s) = S at hS ⊢
  intro k _ φ hu _
  let A₀ : S := ⟨A, hS _ (by simp [s])⟩
  let B₀ : S := ⟨B, hS _ (by simp [s])⟩
  let a₀ : S := ⟨a, hS _ (by simp [s])⟩
  obtain ⟨T, hT⟩ := lift_h S fun x hx => hS _ (Or.inl (Or.inr hx))
  obtain ⟨n₀, hn₀, dn₀, mn₀⟩ := lifts_and_natDegree_eq_and_monic (f := S.subtype) (p := n)
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hS _ (Or.inr ⟨i, rfl⟩)⟩, rfl⟩) hn
  set h₀ := (T.map fun r => X - C r).prod with h₀_def
  have mh₀ : h₀.Monic := monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r
  have dh₀ : h₀.natDegree = m := by rw [← dh, ← hT, mh₀.natDegree_map]
  have e₀ : (X ^ 3 + C A₀ * X + C B₀) * (derivative n₀ * h₀ - 2 * n₀ * derivative h₀) ^ 2 =
      n₀ ^ 3 + C (a₀ ^ 4 * A₀) * n₀ * h₀ ^ 4 + C (a₀ ^ 6 * B₀) * h₀ ^ 6 := by
    apply map_injective S.subtype Subtype.val_injective
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_C, map_X,
      Polynomial.map_ofNat, ← derivative_map, hT, hn₀]
    exact e
  have hev : ∀ (f : S[X]) (r : S), (fstP (f.map φ)).eval (φ r).fst = (φ (f.eval r)).fst := fun f r => by
    rw [← (snd_eval _ _).1, eval_map, eval₂_at_apply]
  have hev' : ∀ (f : S[X]) (r : S), ((f.eval r : S) : K) = (f.map S.subtype).eval (r : K) := fun f r => by
    rw [eval_map]; exact (eval₂_at_apply S.subtype r).symm
  have k2 : (2 : k) ≠ 0 := by have := hu 2 h2; rwa [map_ofNat] at this
  have k3 : (3 : k) ≠ 0 := by have := hu 3 h3; rwa [map_ofNat] at this
  have hsq₀ : φ a₀ ^ 2 = -(2 * (m : DualNumber k) + 1) := by
    have : a₀ ^ 2 = -(2 * (m : S) + 1) := S.subtype_injective (by
      simp only [map_pow, map_neg, map_add, map_mul, map_ofNat, map_one, map_natCast]; exact hsq)
    simpa [map_ofNat] using congrArg φ this
  have ha₀ : (φ a₀).snd = 0 := by
    have g := congrArg TrivSqZeroExt.snd hsq₀
    rw [show -(2 * (m : DualNumber k) + 1) = -((2 * m + 1 : ℕ) : DualNumber k) by push_cast; ring, sq,
      DualNumber.snd_mul, TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_natCast, neg_zero] at g
    exact (mul_eq_zero.1 (show (2 * (φ a₀).fst) * (φ a₀).snd = 0 by linear_combination g)).resolve_left
      (mul_ne_zero k2 (hu a₀ ha))
  have hroot : ∀ r ∈ T, h.IsRoot (r : K) := fun r hr => by
    rw [IsRoot, ← hT, ← hev', h₀_def, eval_multiset_prod, Multiset.prod_eq_zero]
    · rfl
    · simp only [Multiset.map_map, Multiset.mem_map]
      exact ⟨r, hr, by simp⟩
  have hco : IsCoprime (fstP (n₀.map φ)) (fstP (h₀.map φ)) := by
    have : ∀ T' : Multiset S, (∀ r ∈ T', h.IsRoot (r : K)) →
        IsCoprime (fstP (n₀.map φ)) (fstP ((T'.map fun r => X - C r).prod.map φ)) := fun T' hT' => by
      induction T' using Multiset.induction_on with
      | empty => simpa [fstP] using isCoprime_one_right
      | cons r T' ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, fstP_mul]
        refine IsCoprime.mul_right ?_ (ih fun x hx => hT' x (by simp [hx]))
        rw [Polynomial.map_sub, map_X, map_C, fstP_sub, fstP_X, fstP_C, isCoprime_comm,
          (irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot, hev]
        refine hu _ ?_
        rw [hev', hn₀]
        exact (units_at_root h2 hh hs hc e hF hd (hT' r (by simp))).1
    exact this T hroot
  obtain ⟨r1, r2, r3, r4⟩ := rigid_dual m (φ A₀) (φ B₀) (φ a₀) (n₀.map φ) (h₀.map φ) k2 k3 ha₀ (hu a₀ ha) hsq₀
    (by
      have : -16 * (4 * A₀ ^ 3 + 27 * B₀ ^ 2) = 1 := S.subtype_injective (by
      simp only [map_pow, map_neg, map_add, map_mul, map_ofNat, map_one, map_natCast]; exact hΔ)
      simpa [map_ofNat] using congrArg φ this)
    (mn₀.map _) (mh₀.map _) (by rw [mn₀.natDegree_map, dn₀, dn]) (by rw [mh₀.natDegree_map, dh₀]) hco
    (by simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_C, map_X,
      Polynomial.map_ofNat, ← derivative_map, map_mul, map_pow] using congrArg (Polynomial.map φ) e₀)
  rintro x (((hx | hx | hx) | hx) | ⟨i, hx⟩)
  · rwa [show x = A₀ from Subtype.ext hx]
  · rwa [show x = B₀ from Subtype.ext hx]
  · rwa [show x = a₀ from Subtype.ext hx]
  · have z : h₀.eval x = 0 := Subtype.ext (by rw [hev', hT]; exact hx)
    have g := (snd_eval (h₀.map φ) (φ x)).2
    rw [eval_map, eval₂_at_apply, z, r4, ← fstP_derivative, derivative_map, hev] at g
    have u : (φ ((derivative h₀).eval x)).fst ≠ 0 := hu _ (by
      rw [hev', ← derivative_map, hT]
      exact (units_at_root h2 hh hs hc e hF hd hx).2)
    simpa [u] using g
  · have : x = n₀.coeff i := Subtype.ext (by rw [← hx, ← hn₀, coeff_map]; rfl)
    have g := coeff_sndP (n₀.map φ) i
    rw [r3, coeff_map] at g
    rw [this, ← g, coeff_zero]
end GlobalTheory.UnitModel
