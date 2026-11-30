-- Prove2me | solution 1 for GlobalTheory.NewPrime.LocalRing.exists_truncation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:22:16.713584+00:00
-- url     : https://prove2.me/submissions/e6d11f31-719e-4adf-9338-c155aadedf74

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalRingPolyDividesVarPow
import Theorems.hex_ab.hex_7d.Thm_GlobalTheory_NewPrime_LocalRing_isUnit_of_map_ne_zero
import Theorems.hex_51.hex_6e.Thm_GlobalTheory_NewPrime_LocalRing_isLocalRing_of_map
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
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


section
open Polynomial
namespace GlobalTheory.NewPrime.LocalRing
private theorem finite_adjoinRoot_of_monic {R : Type} [CommRing R] [Finite R] {g : R[X]}
    (hg : g.Monic) : Finite (AdjoinRoot g) := by
  haveI := (AdjoinRoot.powerBasis' hg).finite
  exact Module.finite_of_finite R
end GlobalTheory.NewPrime.LocalRing
end

set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.LocalRing
namespace GlobalTheory.NewPrime.LocalRing
theorem _root_.solution {R L : Type} [CommRing R] [Finite R] [Field L] (ψ : R →+* L) (π : R)
    (n w N : ℕ) (hn : π ^ n = 0) (hπ : ∀ x, ψ x = 0 → π ∣ x) (P : R[X]) (d : ℕ) (hd : d ≤ w)
    (hP : ψ (P.coeff d) ≠ 0) :
    IsLocalRing (AdjoinRoot (X ^ (N + 1) : R[X])) ∧
      AdjoinRoot.mk (X ^ (N + 1) : R[X]) P ∣ AdjoinRoot.root (X ^ (N + 1) : R[X]) ^ (n * w) := by
  classical
  have hnil : ∀ x, ψ x = 0 → IsNilpotent x := fun x hx => by
    obtain ⟨c, rfl⟩ := hπ x hx
    exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩
  have hT : (X ^ (N + 1) : R[X]).Monic := Polynomial.monic_X_pow _
  have := finite_adjoinRoot_of_monic hT
  have hT0 : (X ^ (N + 1) : R[X]).eval₂ ψ 0 = 0 := by simp
  have hroot : AdjoinRoot.root (X ^ (N + 1) : R[X]) ^ (N + 1) = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  have hnil' : ∀ z, AdjoinRoot.lift ψ (0 : L) hT0 z = 0 → IsNilpotent z := by
    intro z hz
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [AdjoinRoot.lift_mk, Polynomial.eval₂_at_zero] at hz
    have hsplit : h = C (h.coeff 0) + X * h.divX :=
      (Polynomial.X_mul_divX_add h).symm.trans (add_comm _ _)
    rw [hsplit, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    refine Commute.isNilpotent_add (Commute.all _ _) ((hnil _ hz).map _) ?_
    exact ⟨N + 1, by rw [mul_pow, hroot, zero_mul]⟩
  refine ⟨isLocalRing_of_map _ hnil', ?_⟩
  have hex : ∃ i, ψ (P.coeff i) ≠ 0 := ⟨d, hP⟩
  obtain ⟨d0, hd0, hmin⟩ : ∃ d0, ψ (P.coeff d0) ≠ 0 ∧ ∀ i < d0, ψ (P.coeff i) = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.1 (Nat.find_min hex hi)⟩
  have hd0le : d0 ≤ d := by
    by_contra hlt
    exact hP (hmin d (by omega))
  have hbelow : ∀ i, ∃ c, i < d0 → P.coeff i = π * c := by
    intro i
    by_cases hi : i < d0
    · obtain ⟨c, hc⟩ := hπ _ (hmin i hi)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using hbelow
  obtain ⟨A', hA'⟩ : ∃ A' : R[X], A' = ∑ i ∈ Finset.range d0, C (c i) * X ^ i := ⟨_, rfl⟩
  have hA'coeff : ∀ j, A'.coeff j = if j < d0 then c j else 0 := by
    intro j
    rw [hA', Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_C_mul_X_pow]
  have hQ : X ^ d0 ∣ P - C π * A' := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hc j hj, hA'coeff, if_pos hj, sub_self]
  obtain ⟨V, hV⟩ := hQ
  have hV0 : V.coeff 0 = P.coeff d0 := by
    have h1 : (X ^ d0 * V).coeff d0 = V.coeff 0 := by
      rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    rw [← h1, ← hV, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hA'coeff, if_neg (lt_irrefl d0),
      mul_zero, sub_zero]
  have hu : IsUnit (AdjoinRoot.mk (X ^ (N + 1) : R[X]) V) := by
    refine isUnit_of_map_ne_zero _ hnil' ?_
    rw [AdjoinRoot.lift_mk, Polynomial.eval₂_at_zero, hV0]
    exact hd0
  have hy : AdjoinRoot.mk (X ^ (N + 1) : R[X]) P =
      AdjoinRoot.of (X ^ (N + 1) : R[X]) π * AdjoinRoot.mk (X ^ (N + 1) : R[X]) A' +
        AdjoinRoot.root (X ^ (N + 1) : R[X]) ^ d0 * AdjoinRoot.mk (X ^ (N + 1) : R[X]) V := by
    have hP' : P = C π * A' + X ^ d0 * V := by
      rw [← hV]
      ring
    rw [hP', map_add, map_mul, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  have hπ0 : AdjoinRoot.of (X ^ (N + 1) : R[X]) π ^ n = 0 := by
    rw [← map_pow, hn, map_zero]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  set J := Ideal.span {AdjoinRoot.mk (X ^ (N + 1) : R[X]) P} with hJ
  have h1 : Ideal.Quotient.mk J (AdjoinRoot.mk (X ^ (N + 1) : R[X]) P) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [hy, map_add] at h1
  have h2 := eq_neg_of_add_eq_zero_right h1
  have h3 : Ideal.Quotient.mk J ((AdjoinRoot.root (X ^ (N + 1) : R[X]) ^ d0 *
      AdjoinRoot.mk (X ^ (N + 1) : R[X]) V) ^ n) = 0 := by
    rw [map_pow, h2, neg_pow, ← map_pow, mul_pow, hπ0, zero_mul, map_zero, mul_zero]
  rw [mul_pow, ← pow_mul, map_mul] at h3
  have h4 := ((hu.pow n).map (Ideal.Quotient.mk J)).mul_left_eq_zero.1 h3
  have hw : n * w = d0 * n + n * (w - d0) := by
    have hdw : d0 ≤ w := hd0le.trans hd
    rw [mul_comm d0 n, ← mul_add, Nat.add_sub_cancel' hdw]
  rw [hw, pow_add (AdjoinRoot.root (X ^ (N + 1) : R[X])) (d0 * n) (n * (w - d0)), map_mul, h4,
    zero_mul]
end GlobalTheory.NewPrime.LocalRing
