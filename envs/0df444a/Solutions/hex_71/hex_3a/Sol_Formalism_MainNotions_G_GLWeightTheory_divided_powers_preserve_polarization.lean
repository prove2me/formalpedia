-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.divided_powers_preserve_polarization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:17:29.911593+00:00
-- url     : https://prove2.me/submissions/21dea6fd-4611-4c74-83f6-dda08ab2d87b

import Definitions.hex_4a.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerMonomial
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_dc.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralGeneratorsPreserveLattice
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
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {K : Type} [Field K] [CharZero K] {σ : Type}
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (p : ℕ) [Fact p.Prime] (Q : MvPolynomial σ K → Prop) (hQ : MonomialGradedLattice p Q) (ε : ℤ)
    (hε : ε.natAbs = 1) (v w : σ) (hvw : v ≠ w) : DividedPowersPreserve Q ((ε : K) • polarizationOperator K v w) := by
  classical
  intro k x hx
  show Q (((k.factorial : K)⁻¹ • ((ε : K) • polarizationOperator K v w) ^ k) x)
  refine hQ.lin ((k.factorial : K)⁻¹ • ((ε : K) • polarizationOperator K v w) ^ k) ?_ x hx
  intro m c hmc

  set mj : ℕ → (σ →₀ ℕ) := fun j => (m.update w (m w - j)).update v (m v + j) with hmj
  have hmjw : ∀ j, mj j w = m w - j := fun j => by
    simp [hmj, Finsupp.update_apply, Ne.symm hvw]
  have hmjv : ∀ j, mj j v = m v + j := fun j => by
    simp [hmj, Finsupp.update_apply]
  have hmjo : ∀ j i, i ≠ v → i ≠ w → mj j i = m i := fun j i hiv hiw => by
    simp [hmj, Finsupp.update_apply, hiv, hiw]
  have hT : ∀ j, (polarizationOperator K v w ^ j) (monomial m c) =
      monomial (mj j) (c * ((m w).descFactorial j : K)) := by
    intro j
    induction j with
    | zero =>
      have h0 : mj 0 = m := by
        ext i
        by_cases hiv : i = v
        · rw [hiv, hmjv]
          rfl
        · by_cases hiw : i = w
          · rw [hiw, hmjw]
            rfl
          · exact hmjo 0 i hiv hiw
      rw [h0]
      simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      show X v * pderiv w (monomial (mj j) (c * ((m w).descFactorial j : K))) = _
      rw [MvPolynomial.pderiv_monomial, hmjw,
        show (X v : MvPolynomial σ K) = monomial (Finsupp.single v 1) 1 from rfl,
        MvPolynomial.monomial_mul, one_mul]
      by_cases hj : j < m w
      · have hexp : Finsupp.single v 1 + (mj j - Finsupp.single w 1) = mj (j + 1) := by
          ext i
          by_cases hiv : i = v
          · rw [hiv]
            simp [hmjv, Finsupp.single_apply, hvw, Ne.symm hvw] <;> omega
          · by_cases hiw : i = w
            · rw [hiw]
              simp [hmjw, Finsupp.single_apply, hvw, Ne.symm hvw] <;> omega
            · simp [hmjo j i hiv hiw, hmjo (j + 1) i hiv hiw, Finsupp.single_apply, Ne.symm hiv,
                Ne.symm hiw]
        rw [hexp, Nat.descFactorial_succ, Nat.cast_mul]
        congr 1
        ring
      · have h1 : (m w).descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        have h2 : m w - j = 0 := by omega
        rw [h1, h2]
        simp
  have hk : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hval : ((k.factorial : K)⁻¹ • ((ε : K) • polarizationOperator K v w) ^ k) (monomial m c) =
      monomial (mj k) (c * (((ε ^ k * ((m w).choose k : ℤ) : ℤ)) : K)) := by
    rw [smul_pow, LinearMap.smul_apply, LinearMap.smul_apply, hT k, MvPolynomial.smul_monomial,
      MvPolynomial.smul_monomial, Nat.descFactorial_eq_factorial_mul_choose]
    congr 1
    simp only [smul_eq_mul]
    push_cast
    rw [inv_mul_eq_iff_eq_mul₀ hk]
    ring
  rw [hval]
  refine hQ.step m (mj k) c _ hmc ?_
  by_cases hkw : k ≤ m w
  · right
    have hz : padicValInt p (ε ^ k * ((m w).choose k : ℤ)) = padicValNat p ((m w).choose k) := by
      simp [padicValInt, Int.natAbs_mul, Int.natAbs_pow, hε]
    rw [hz]
    set s : Finset σ := m.support ∪ {v, w} with hs
    have hvs : v ∈ s := by simp [hs]
    have hws : w ∈ s.erase v := by simp [hs, Ne.symm hvw]
    have hsub1 : m.support ⊆ s := Finset.subset_union_left
    have hsub2 : (mj k).support ⊆ s := by
      intro i hi
      rw [Finsupp.mem_support_iff] at hi
      by_cases hiv : i = v
      · rw [hiv]
        simp [hs]
      · by_cases hiw : i = w
        · rw [hiw]
          simp [hs]
        · rw [hmjo k i hiv hiw] at hi
          exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hi)
    have hE : expFact m = (m v).factorial * ((m w).factorial *
        ∏ i ∈ (s.erase v).erase w, (m i).factorial) := by
      unfold expFact
      rw [Finsupp.prod_of_support_subset m hsub1 (fun _ k => k.factorial) (fun _ _ => rfl),
        ← Finset.mul_prod_erase s _ hvs, ← Finset.mul_prod_erase (s.erase v) _ hws]
    have hE' : expFact (mj k) = (m v + k).factorial * ((m w - k).factorial *
        ∏ i ∈ (s.erase v).erase w, (m i).factorial) := by
      unfold expFact
      rw [Finsupp.prod_of_support_subset (mj k) hsub2 (fun _ k => k.factorial) (fun _ _ => rfl),
        ← Finset.mul_prod_erase s _ hvs, ← Finset.mul_prod_erase (s.erase v) _ hws, hmjv, hmjw]
      congr 2
      refine Finset.prod_congr rfl fun i hi => ?_
      have hiw : i ≠ w := Finset.ne_of_mem_erase hi
      have hiv : i ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      rw [hmjo k i hiv hiw]
    have hid : expFact m * (m v + k).choose k = expFact (mj k) * (m w).choose k := by
      have e1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ m v + k by omega)
      rw [Nat.add_sub_cancel] at e1
      have e2 := Nat.choose_mul_factorial_mul_factorial hkw
      rw [hE, hE', ← e1, ← e2]
      ring
    have hEpos : expFact m ≠ 0 := by
      rw [hE]
      positivity
    have hE'pos : expFact (mj k) ≠ 0 := by
      rw [hE']
      positivity
    have hC1 : (m v + k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hC2 : (m w).choose k ≠ 0 := (Nat.choose_pos hkw).ne'
    have hv := congrArg (padicValNat p) hid
    rw [padicValNat.mul hEpos hC1, padicValNat.mul hE'pos hC2] at hv
    omega
  · left
    have : (m w).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [this]
end Formalism.MainNotions.G.GLWeightTheory
