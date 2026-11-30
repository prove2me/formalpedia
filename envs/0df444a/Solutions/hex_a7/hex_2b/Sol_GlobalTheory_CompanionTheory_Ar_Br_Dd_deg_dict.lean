-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Br.Dd.deg_dict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:23:28.877002+00:00
-- url     : https://prove2.me/submissions/cabfa1bd-8066-4c15-80c4-f50ca3ed48da

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_65.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogEmbeddingsEqNorm
import Definitions.hex_bb.hex_5b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NPlaces
import Definitions.hex_86.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocalValuationLogNormsExistence
import Theorems.hex_1c.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_natCast_mem_placeOf
import Theorems.hex_f7.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_lies_placeOf
import Theorems.hex_bd.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_Lies_eq_placeOf
import Theorems.hex_39.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_Lies_norm_unif_eq
import Theorems.hex_b8.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_finite_over
import Theorems.hex_f1.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Br_Dd_sum_lies
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_d0.hex_c4.Thm_PositivityTheory_Xgf_NP_exists_prime_mem
import Theorems.hex_94.hex_53.Thm_PositivityTheory_Xgf_NP_finite_over
import Theorems.hex_6e.hex_fa.Thm_PositivityTheory_Xgf_NP_prime_unique
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Dd
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
namespace GlobalTheory.CompanionTheory.Ar.Br.Dd
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (r : (K →+* ℂ) → ℝ) (ρ : HeightOneSpectrum (𝓞 K) → ℝ), (∀ (p : Nat.Primes) (κ : K →+* ℂ_[p]), ∃ (la : HeightOneSpectrum (𝓞 K)) (π : K), (∀ a : K, la.valuation K a ≤ 1 ↔ ‖κ a‖ ≤ 1) ∧ la.valuation K π = WithZero.exp (-1 : ℤ)) ∧ (∃ N : LogNorms K, (∀ σ, N.inf σ = Real.log (r σ)) ∧ ∀ (p : Nat.Primes) (κ : K →+* ℂ_[p]) (la : HeightOneSpectrum (𝓞 K)) (π : K), (∀ a : K, la.valuation K a ≤ 1 ↔ ‖κ a‖ ≤ 1) → la.valuation K π = WithZero.exp (-1 : ℤ) → N.fin p κ = ρ la * Real.log ‖κ π‖) ∧ ∀ N : LogNorms K, (∀ σ, N.inf σ = Real.log (r σ)) → (∀ (p : Nat.Primes) (κ : K →+* ℂ_[p]) (la : HeightOneSpectrum (𝓞 K)) (π : K), (∀ a : K, la.valuation K a ≤ 1 ↔ ‖κ a‖ ≤ 1) → la.valuation K π = WithZero.exp (-1 : ℤ) → N.fin p κ = ρ la * Real.log ‖κ π‖) → (N.IsAdelic ↔ (Function.support ρ).Finite) ∧ (N.IsAdelic → N.deg = GlobalTheory.FlatLine.lineDeg r ρ) := by
  intro K _ _ r ρ
  classical
  choose u hu using fun la : HeightOneSpectrum (𝓞 K) => la.valuation_exists_uniformizer K
  refine ⟨fun p κ => ⟨placeOf κ, u _, lies_placeOf κ, hu _⟩,
    ⟨⟨fun σ => Real.log (r σ), fun p κ => ρ (placeOf κ) * Real.log ‖κ (u (placeOf κ))‖⟩, fun σ => rfl,
      fun p κ la π hl hπ => ?_⟩, fun N hinf hfin => ?_⟩
  · obtain rfl := Lies.eq_placeOf (la := la) hl
    show ρ (placeOf κ) * Real.log ‖κ (u (placeOf κ))‖ = _
    rw [Lies.norm_unif_eq hl (hu _) hπ]
  have hf : ∀ (p : Nat.Primes) (κ : K →+* ℂ_[p]), N.fin p κ = ρ (placeOf κ) * Real.log ‖κ (u (placeOf κ))‖ :=
    fun p κ => hfin p κ _ _ (lies_placeOf κ) (hu _)
  choose P hP using PositivityTheory.Xgf.NP.exists_prime_mem (k := K)
  have key : ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ la, ρ la ≠ 0 → la ∈ S) → ∀ p : Nat.Primes,
      N.finSum p = -∑ la ∈ S.filter (fun la => ((p : ℕ) : 𝓞 K) ∈ la.asIdeal),
        ρ la * Real.log (Ideal.absNorm la.asIdeal : ℝ) := by
    intro S hS p
    have e1 : ∀ κ : K →+* ℂ_[p], N.fin p κ = ∑ la ∈ S.filter (fun la => ((p : ℕ) : 𝓞 K) ∈ la.asIdeal),
        ρ la * (if placeOf κ = la then Real.log ‖κ (u la)‖ else 0) := by
      intro κ
      rw [hf]
      by_cases hm : placeOf κ ∈ S
      · rw [Finset.sum_eq_single (placeOf κ)]
        · simp
        · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
        · intro hn; exact absurd (Finset.mem_filter.2 ⟨hm, natCast_mem_placeOf κ⟩) hn
      · have h0 : ρ (placeOf κ) = 0 := by by_contra h0; exact hm (hS _ h0)
        rw [h0, zero_mul]
        refine (Finset.sum_eq_zero fun la hla => ?_).symm
        have : placeOf κ ≠ la := fun h => hm (h ▸ (Finset.mem_filter.1 hla).1)
        rw [if_neg this, mul_zero]
    unfold LogNorms.finSum
    simp_rw [e1]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun la hla => ?_
    rw [← Finset.mul_sum, sum_lies la (Finset.mem_filter.1 hla).2 (hu la)]
    ring
  have hsupp : N.IsAdelic ↔ (Function.support ρ).Finite := by
    constructor
    · intro hA
      refine (Set.Finite.biUnion hA fun p _ => PositivityTheory.Xgf.NP.finite_over (k := K) p).subset ?_
      intro la hla
      simp only [Set.mem_iUnion]
      refine ⟨P la, ?_, hP la⟩
      have hs := sum_lies la (hP la) (hu la)
      have h1 : 1 < Ideal.absNorm la.asIdeal := by
        have h0 : Ideal.absNorm la.asIdeal ≠ 0 := fun h => la.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
        have h1 : Ideal.absNorm la.asIdeal ≠ 1 := fun h => la.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
        omega
      have hne : ∑ κ : K →+* ℂ_[P la], (if placeOf κ = la then Real.log ‖κ (u la)‖ else 0) ≠ 0 := by
        rw [hs, neg_ne_zero]; exact (Real.log_pos (by exact_mod_cast h1)).ne'
      obtain ⟨κ, _, hκ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hpl : placeOf κ = la := by by_contra h; rw [if_neg h] at hκ; exact hκ rfl
      refine ⟨κ, ?_⟩
      rw [hf, hpl]
      exact mul_ne_zero hla (by rwa [if_pos hpl] at hκ)
    · intro hS
      refine (hS.image P).subset ?_
      rintro p ⟨κ, hκ⟩
      refine ⟨placeOf κ, fun h0 => hκ (by rw [hf, h0, zero_mul]), ?_⟩
      exact PositivityTheory.Xgf.NP.prime_unique _ (hP _) (natCast_mem_placeOf κ)
  refine ⟨hsupp, fun hA => ?_⟩
  have hS := hsupp.1 hA
  have hSm : ∀ la, ρ la ≠ 0 → la ∈ hS.toFinset := fun la h => hS.mem_toFinset.2 h
  have hsum : ∑ᶠ p, N.finSum p = -∑ la ∈ hS.toFinset, ρ la * Real.log (Ideal.absNorm la.asIdeal : ℝ) := by
    rw [finsum_eq_sum_of_support_subset (s := hS.toFinset.image P)]
    · simp_rw [key _ hSm]
      rw [Finset.sum_neg_distrib]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (g := P) (t := hS.toFinset.image P)
        (fun la h => Finset.mem_image_of_mem P h)]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext la
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, PositivityTheory.Xgf.NP.prime_unique la (hP la) h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 ▸ hP la⟩⟩
    · intro p hp
      rw [Function.mem_support, key _ hSm] at hp
      obtain ⟨la, hla, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (neg_ne_zero.1 hp)
      obtain ⟨hlaS, hpla⟩ := Finset.mem_filter.1 hla
      rw [Finset.coe_image]
      exact ⟨la, hlaS, PositivityTheory.Xgf.NP.prime_unique _ (hP la) hpla⟩
  have hl : ∑ᶠ la, ρ la * Formalism.BasicNotions.lw K la =
      (∑ la ∈ hS.toFinset, ρ la * Real.log (Ideal.absNorm la.asIdeal : ℝ)) / Module.finrank ℚ K := by
    rw [finsum_eq_sum_of_support_subset (s := hS.toFinset)]
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun la _ => ?_
      simp only [Formalism.BasicNotions.lw]
      ring
    · intro la hla
      rw [Function.mem_support] at hla
      exact hSm la (left_ne_zero_of_mul hla)
  rw [LogNorms.deg, GlobalTheory.FlatLine.lineDeg, hl, hsum]
  simp only [hinf]
  ring
end GlobalTheory.CompanionTheory.Ar.Br.Dd
