-- Prove2me | solution 1 for GlobalTheory.SigmaConj.conj_sgStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:33:56.155549+00:00
-- url     : https://prove2.me/submissions/172233ed-3d27-42b3-b3a8-d32f5731b7a4

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_11.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsMulEqPolynomialWeierstrassP
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_81.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAll
import Theorems.hex_20.hex_23.Thm_GlobalTheory_SigmaConj_OdeSer_of_map
import Theorems.hex_b1.hex_2d.Thm_GlobalTheory_SigmaConj_EndSer_descend
import Theorems.hex_3a.hex_af.Thm_GlobalTheory_SigmaConj_theta_unique
import Theorems.hex_54.hex_22.Thm_GlobalTheory_SigmaConj_OdeSer_const_eq
import Theorems.hex_f0.hex_70.Thm_GlobalTheory_SigmaConj_coeff_tay
import Theorems.hex_6a.hex_4b.Thm_GlobalTheory_SigmaConj_odeSer_tay
import Theorems.hex_e4.hex_76.Thm_GlobalTheory_SigmaConj_endSer_tay_iff
import Theorems.hex_0f.hex_9f.Thm_GlobalTheory_SigmaConj_deriv_twist
import Theorems.hex_f0.hex_86.Thm_GlobalTheory_SigmaConj_wE_twist
import Theorems.hex_67.hex_4e.Thm_GlobalTheory_SigmaConj_coeff_tay_of_odd
import Theorems.hex_91.hex_f3.Thm_GlobalTheory_SigmaConj_exists_poly
import Theorems.hex_f5.hex_b2.Thm_GlobalTheory_SigmaConj_twist_eq_zero
import Theorems.hex_e5.hex_a5.Thm_GlobalTheory_SigmaConj_sgStar_facts
import Theorems.hex_fc.hex_ed.Thm_GlobalTheory_SigmaConj_liftM_coe
import Theorems.hex_c9.hex_2b.Thm_GlobalTheory_SigmaConj_coe_liftM
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_9a.Thm_GlobalTheory_LatticeInvariants_invariants_dictionary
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
open scoped BigOperators Topology
open Filter
noncomputable section
open GlobalTheory GlobalTheory.SigmaConj
namespace GlobalTheory.SigmaConj
theorem _root_.solution (L : PeriodPair) (Λ : AddSubgroup ℂ) (hL : ∀ z, z ∈ Λ ↔ z ∈ L.lattice)
    (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) {α : ℂ} {N : ℕ} (hαM : α ∈ M)
    (hρ : cj M ρ α = α) (hα : α * (starRingEnd ℂ) α = N) (hα0 : α ≠ 0) (hαN : α ^ 2 ≠ N)
    (hαL : ∀ ω ∈ Λ, α * ω ∈ Λ) (h2 : g2 Λ ∈ M) (h3 : g3 Λ ∈ M)
    (hc : ∀ n, coef1 (sgStar Λ) n ∈ M) (n : ℕ) :
    cj M ρ (coef1 (sgStar Λ) n) = coef1 (sgStar (lamConj M ρ Λ)) n := by
  obtain ⟨e2, e3, hΔ, -, -, -, hex⟩ := GlobalTheory.LatticeInvariants.invariants_dictionary L Λ hL
  obtain ⟨L', a2, a3⟩ := hex (ρ (liftM M (g2 Λ))) (ρ (liftM M (g3 Λ))) (by
    have : (liftM M (g2 Λ)) ^ 3 - 27 * (liftM M (g3 Λ)) ^ 2 ≠ 0 := fun h => hΔ (by
      have := congrArg (algebraMap M ℂ) h
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_zero] at this
      simpa [coe_liftM h2, coe_liftM h3, TaylorLogMetric.discr] using this)
    have := (map_ne_zero ρ).2 this
    simpa [map_ofNat] using this)
  obtain ⟨b2, b3, -, -, -, huniq, -⟩ := GlobalTheory.LatticeInvariants.invariants_dictionary L'
    L'.lattice.toAddSubgroup (fun _ => Iff.rfl)
  have hspec : g2 (lamConj M ρ Λ) = ρ (liftM M (g2 Λ)) ∧ g3 (lamConj M ρ Λ) = ρ (liftM M (g3 Λ)) :=
    Classical.epsilon_spec (p := fun Λ' : AddSubgroup ℂ =>
      g2 Λ' = ρ (liftM M (g2 Λ)) ∧ g3 Λ' = ρ (liftM M (g3 Λ)))
      ⟨L'.lattice.toAddSubgroup, b2.trans a2, b3.trans a3⟩
  have hL' : ∀ z, z ∈ lamConj M ρ Λ ↔ z ∈ L'.lattice := fun z => by
    rw [huniq _ (hspec.1.trans (b2.trans a2).symm) (hspec.2.trans (b3.trans a3).symm)]
    rfl
  obtain ⟨f, s, k, hf, f1, fo, f0, fp, fw⟩ := sgStar_facts L Λ hL
  obtain ⟨g, s', k', hg, g1, go, g0, gp, gw⟩ := sgStar_facts L' _ hL'
  rw [← hf] at hc ⊢
  rw [← hg]
  let A : PowerSeries M := PowerSeries.mk fun n => liftM M (coef1 f.1 n)
  have hA : PowerSeries.map (algebraMap M ℂ) A = tay f := by
    ext n; simp [A, coeff_tay, coe_liftM (hc n)]
  obtain ⟨c0, c1, c2⟩ := coeff_tay_of_odd f1 fo
  have ode := odeSer_tay L fw
  have hs : s ∈ M := by
    rw [ode.const_eq c0 c1 c2, coeff_tay]
    exact mul_mem (neg_mem (ofNat_mem M 2)) (hc 3)
  obtain ⟨m, q, hq⟩ := exists_poly (Ent.diff f) f0 fo fp hα
    (fun ω hω => (hL _).1 (hαL ω ((hL _).2 hω)))
  have en := (endSer_tay_iff L fw (fun z hz h => hz ((f0 z).1 h))).2 hq
  have ι : ∀ {x : ℂ}, x ∈ M → algebraMap M ℂ (liftM M x) = x := fun hx => coe_liftM hx
  rw [← hA, ← ι hs, ← e2, ← e3, ← ι h2, ← ι h3] at ode
  rw [← hA, ← ι hs, ← ι hαM] at en
  obtain ⟨q', en'⟩ := en.descend
  have ode' := (ode.of_map _ (algebraMap M ℂ).injective).map (ρ : M →+* ℂ)
  have en'' := en'.map (ρ : M →+* ℂ)
  simp only [RingHom.coe_coe] at ode' en''
  rw [← a2, ← a3] at ode'
  rw [show ρ (liftM M α) = α from hρ] at en''
  obtain ⟨c, hcs⟩ : ∃ c, ρ (liftM M s) = s' - 2 * c := ⟨(s' - ρ (liftM M s)) / 2, by ring⟩
  rw [hcs] at ode' en''
  have tw : ∀ z ∉ L'.lattice, (wE (s' - 2 * c) (twist c g)).1 z =
      L'.weierstrassP z * (twist c g).1 z ^ 2 := fun z hz => by
    rw [wE_twist, gw z hz]; simp only [twist]; ring
  obtain ⟨t0, t1, t2⟩ := coeff_tay_of_odd (f := twist c g)
    (by simp [deriv_twist, g1]) (fun z => by simp [twist, go])
  have cA : ∀ n, PowerSeries.coeff n (PowerSeries.map (ρ : M →+* ℂ) A) = cj M ρ (coef1 f.1 n) :=
    fun n => by simp [A, cj]
  have l0 : liftM M 0 = 0 := liftM_coe M 0
  have l1 : liftM M 1 = 1 := liftM_coe M 1
  have eq := theta_unique (by rw [cA, ← coeff_tay, c0, cj, l0, map_zero])
    (by rw [cA, ← coeff_tay, c1, cj, l1, map_one]) (by rw [cA, ← coeff_tay, c2, cj, l0, map_zero])
    t0 t1 t2 ode' (odeSer_tay L' tw)
  rw [eq, endSer_tay_iff L' tw (fun z hz =>
    mul_ne_zero (fun h => hz ((g0 z).1 h)) (Complex.exp_ne_zero _))] at en''
  have hc0 : c = 0 := twist_eq_zero (Ent.diff g) g0 gp hα hα0 hαN
    (R := fun x => ∑ j ∈ Finset.range (m + 1), ρ (q' j) * x ^ j) en''
  rw [← cA, eq, coeff_tay, hc0]
  simp [twist]
end GlobalTheory.SigmaConj
