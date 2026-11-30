-- Prove2me | solution 1 for GlobalTheory.VacuumMove.genus_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:29:11.242999+00:00
-- url     : https://prove2.me/submissions/5cdee405-ed37-4b8d-851b-629b7a928bc4

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_a6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniquenessStatement
import Definitions.hex_b1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwinerSelfDualVacuumIsVacuum
import Theorems.hex_d1.hex_15.Thm_GlobalTheory_VacuumMove_even_im_hermitian_sub
import Theorems.hex_d8.hex_80.Thm_GlobalTheory_VacuumMove_exists_orthonormal_basis_family
import Theorems.hex_ee.hex_e0.Thm_GlobalTheory_VacuumMove_int_indep
import Theorems.hex_9e.hex_19.Thm_GlobalTheory_VacuumMove_half_mem
import Theorems.hex_21.hex_a0.Thm_Formalism_BasicNotions_Host_MuCond_even_im_hermitian_sub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_90.hex_31.Thm_GlobalTheory_LatticeInvariants_area_eq
import Theorems.hex_f9.hex_6c.Thm_GlobalTheory_OddTheta_area_eq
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.VacuumMove
namespace GlobalTheory.VacuumMove
theorem _root_.solution (D : D7) (L : PeriodPair) (Λ : AddSubgroup ℂ) (h : ∀ z, z ∈ Λ ↔ z ∈ L.lattice)
    (hw : ∀ w ∈ Λ, w0 D * w ∈ Λ) (G : ℂ → ℂ)
    (hG : ∀ ω ∈ Λ, ∀ z, U1 Λ ω G z = (if ω / 2 ∈ Λ then 1 else -1) * G z)
    (t : ℂ) (ht : GL3Theta.IsTwoTorsionPointUnkilled D Λ t) (ω : ℂ) (hω : ω ∈ Λ) :
    ∃ n : ℤ, (Real.sqrt D.host.d : ℂ) / 2 * (ω * starRingEnd ℂ ω / (area Λ : ℂ)) = n ∧
      ∀ z, (-1 : ℂ) ^ n * U1 Λ ω (U1 Λ t G) z = U1 Λ t G z := by
  have hd16 : D.host.d % 16 = 7 := D.host.hyp.2.2.2.1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, D.host.d + 1 = 8 * m := ⟨(D.host.d + 1) / 8, by omega⟩
  have hm' : (D.host.d : ℂ) + 1 = 8 * m := by exact_mod_cast hm
  set s : ℂ := (Real.sqrt D.host.d : ℂ) with hs
  have hs2 : s ^ 2 = D.host.d := by
    rw [hs, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  have hsc : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hw0 : w0 D = (1 + Complex.I * s) / 2 := rfl
  have hw0c : starRingEnd ℂ (w0 D) = (1 - Complex.I * s) / 2 := by
    rw [hw0, map_div₀, map_add, map_mul, hsc, Complex.conj_I, map_one, map_ofNat]; ring
  have hq : w0 D ^ 2 - w0 D + 2 * m = 0 := by
    rw [hw0]
    linear_combination (s ^ 2 / 4) * Complex.I_sq - (1 / 4) * hs2 - (1 / 4) * hm'
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.1 ((h _).1 (hw _ ((h _).2 L.ω₁_mem_lattice)))
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.1 ((h _).1 (hw _ ((h _).2 L.ω₂_mem_lattice)))
  obtain ⟨x, y, rfl⟩ := PeriodPair.mem_lattice.1 ((h _).1 hω)
  obtain ⟨u, v, huv⟩ := PeriodPair.mem_lattice.1 ((h _).1 ht.1)
  have hA := GlobalTheory.LatticeInvariants.area_eq h
  have r1 := int_indep L (p := a ^ 2 + b * c - a + 2 * m) (q := b * (a + d - 1)) (by
    push_cast
    linear_combination L.ω₁ * hq + (w0 D + a - 1) * hab + b * hcd)
  have r2 := int_indep L (p := c * (a + d - 1)) (q := d ^ 2 + b * c - d + 2 * m) (by
    push_cast
    linear_combination L.ω₂ * hq + (w0 D + d - 1) * hcd + c * hab)
  have had : a + d = 1 := by
    by_contra hne
    have hb : b = 0 := by
      rcases mul_eq_zero.1 r1.2 with h | h
      · exact h
      · omega
    have h1 : L.ω₁ ≠ 0 := by
      intro h0
      simpa using (int_indep L (p := 1) (q := 0) (by simp [h0])).1
    have h2 : w0 D = a := by
      apply mul_right_cancel₀ h1
      rw [← hab, hb]; simp
    have h3 : Complex.I * s = 0 := by
      have := hw0c
      rw [h2, map_intCast, ← h2, hw0] at this
      linear_combination this
    have h4 : (D.host.d : ℂ) = 0 := by
      linear_combination -hs2 + s ^ 2 * Complex.I_sq - (Complex.I * s) * h3
    have : D.host.d = 0 := by exact_mod_cast h4
    omega
  have hne : (L.ω₁ * starRingEnd ℂ L.ω₂).im ≠ 0 := by
    intro h0
    have hi := LinearIndependent.pair_iff.mp L.indep
    simp only [Complex.mul_im, Complex.conj_im, Complex.conj_re] at h0
    have h1 := hi L.ω₂.re (-L.ω₁.re) (by
      apply Complex.ext <;> simp
      · ring
      · linarith)
    have h2 := hi L.ω₂.im (-L.ω₁.im) (by
      apply Complex.ext <;> simp
      · linarith
      · ring)
    have h3 : L.ω₂ = 0 := Complex.ext h1.1 h2.1
    simpa using (hi 0 1 (by simp [h3])).2
  have hA0 : (area Λ : ℂ) ≠ 0 := by
    rw [hA]; exact_mod_cast abs_ne_zero.2 hne
  obtain ⟨e, he, hS⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      L.ω₁ * starRingEnd ℂ L.ω₂ - starRingEnd ℂ L.ω₁ * L.ω₂ = 2 * Complex.I * e * area Λ := by
    have h0 := Complex.sub_conj (L.ω₁ * starRingEnd ℂ L.ω₂)
    rw [map_mul, Complex.conj_conj] at h0
    rw [h0, hA]
    rcases abs_choice (L.ω₁ * starRingEnd ℂ L.ω₂).im with h1 | h1
    · exact ⟨1, Or.inl rfl, by rw [h1]; push_cast; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1]; push_cast; ring⟩
  have hab' := congrArg (starRingEnd ℂ) hab
  have hcd' := congrArg (starRingEnd ℂ) hcd
  have huv' := congrArg (starRingEnd ℂ) huv
  simp only [map_add, map_mul, map_intCast, map_ofNat, hw0c] at hab' hcd' huv'
  have h3 : ¬ (2 ∣ u * a + v * c ∧ 2 ∣ u * b + v * d) := by
    rw [← half_mem L, ← h]
    convert ht.2.1 using 2
    push_cast
    rw [← hs, ← hw0]
    linear_combination (u / 2 : ℂ) * hab + (v / 2 : ℂ) * hcd + (w0 D / 2) * huv
  have h4 : ¬ (2 ∣ u - (u * a + v * c) ∧ 2 ∣ v - (u * b + v * d)) := by
    rw [← half_mem L, ← h]
    convert ht.2.2 using 2
    push_cast
    rw [← hs]
    rw [hw0] at hab hcd
    linear_combination -(u / 2 : ℂ) * hab - (v / 2 : ℂ) * hcd + ((1 - Complex.I * s) / 4) * huv
  have hp := even_im_hermitian_sub a b c d u v x y (2 * m) e (by simp) he had r1.1 h3 h4
  refine ⟨e * ((x * a + y * c) * y - (x * b + y * d) * x), ?_, fun z => ?_⟩
  · rw [hw0] at hab hcd
    simp only [map_add, map_mul, map_intCast]
    field_simp
    push_cast
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination ((x * a + y * c) * y - (x * b + y * d) * x : ℂ) * hS
      - (x * starRingEnd ℂ L.ω₁ + y * starRingEnd ℂ L.ω₂) * (x * hab + y * hcd)
      + (x * L.ω₁ + y * L.ω₂) * (x * hab' + y * hcd')
  · have hU : U1 Λ (x * L.ω₁ + y * L.ω₂) G =
        fun z => (if ((x : ℂ) * L.ω₁ + y * L.ω₂) / 2 ∈ Λ then 1 else -1) * G z := funext (hG _ hω)
    have hE : Complex.exp (Real.pi * (t * starRingEnd ℂ (x * L.ω₁ + y * L.ω₂) -
        (x * L.ω₁ + y * L.ω₂) * starRingEnd ℂ t) / (area Λ : ℂ)) = (-1) ^ ((-e) * (x * v - y * u)) := by
      rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
      congr 1
      simp only [map_add, map_mul, map_intCast]
      field_simp
      push_cast
      linear_combination (-(x * v - y * u) / 2 : ℂ) * hS
        - (x * starRingEnd ℂ L.ω₁ + y * starRingEnd ℂ L.ω₂) / 2 * huv + (x * L.ω₁ + y * L.ω₂) / 2 * huv'
    rw [exists_orthonormal_basis_family, hE, hU, ← mul_assoc, ← zpow_add₀ (by norm_num), h, half_mem, ← hp]
    simp only [U1]
    split_ifs with h2
    · rw [Even.neg_one_zpow (even_iff_two_dvd.2 h2)]; ring
    · rw [Odd.neg_one_zpow (Int.not_even_iff_odd.1 fun h' => h2 (even_iff_two_dvd.1 h'))]; ring
end GlobalTheory.VacuumMove
