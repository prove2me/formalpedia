-- Prove2me | solution 1 for GlobalTheory.ChoiceOfModulus.exists_prime_good_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:07.648699+00:00
-- url     : https://prove2.me/submissions/14b514e0-f530-418d-a667-1542ec8858cd

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_84.hex_90.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__Jutila_fbdb89691f60b7b2
import Definitions.hex_20.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BadCharsCountOfDensity
import Definitions.hex_5d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GChiApproximationSumStatement
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_88.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicativeWeightPrimeSumStatement
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_1c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeThreeModEightGood
import Theorems.hex_b5.hex_61.Thm_GlobalTheory_ChoiceOfModulus_level_mem_bad
import Theorems.hex_04.hex_27.Thm_GlobalTheory_ChoiceOfModulus_card_le_of_levels
import Theorems.hex_62.hex_a7.Thm_GlobalTheory_ChoiceOfModulus_exists_avoid
import Theorems.hex_34.hex_c2.Thm_GlobalTheory_ChoiceOfModulus_eventually_sizes
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_36.hex_93.Thm_GlobalTheory_FewBadChars_badChars_count_of_density
import Theorems.hex_c4.hex_a4.Thm_GlobalTheory_Mem_An_JacobiMean_eventually_sizes
import Theorems.hex_22.hex_36.Thm_GlobalTheory_Mem_An_card_primes_residue_ge_rpow
import Theorems.hex_d1.hex_2e.Thm_GlobalTheory_QuadPrim_main
import Theorems.hex_79.hex_26.Thm_GlobalTheory_T_g_chi_approximation_sum
import Theorems.hex_dc.hex_0d.Thm_GlobalTheory_T_multiplicative_weight_prime_sum
import Theorems.hex_9c.hex_29.Thm_GlobalTheory_kronSym_neg_eq_jacobiSym_and_two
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
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.ChoiceOfModulus
namespace GlobalTheory.ChoiceOfModulus
theorem _root_.solution : GlobalTheory.Mem.An.ExplZeta → GlobalTheory.Mem.An.ExplChi → GlobalTheory.Mem.An.LogDerOne → GlobalTheory.Mem.An.ZeroCount → Formalism.ZeroFreeDirichlet.ZFRDirichlet → GlobalTheory.Mem.An.TZRat → GlobalTheory.Mem.An.PageThm → GlobalTheory.Mem.An.Jutila → ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x₀ C : ℝ, 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → ∃ q : ℕ, q.Prime ∧ q % 8 = 3 ∧ Real.sqrt (GlobalTheoryTheory.X1 x eps) < q ∧ (q : ℝ) ≤ GlobalTheoryTheory.X1 x eps ∧ ∀ d : ℕ, d.Prime → d % 4 = 3 → q ≠ d → GoodAllFor (8 * GlobalTheoryTheory.X1 x eps) (GlobalTheoryTheory.psDir q) (8 * q * d) ∧ GoodAllFor (8 * GlobalTheoryTheory.X1 x eps) (fun a => GlobalTheoryTheory.chi8 a * GlobalTheoryTheory.psDir q a) (8 * q * d) ∧ BoundsAtX x eps C (GlobalTheoryTheory.psDir q) (8 * q * d) := by
  classical
  intro hEZ hEC hLD hZC hZF hTZ hPg hJu eps he he'
  obtain ⟨C₁, hC₁, hbad⟩ := GlobalTheory.FewBadChars.badChars_count_of_density hJu
  obtain ⟨x₁, C, hC, hG⟩ := GlobalTheory.T.g_chi_approximation_sum hEZ hEC hLD hZC hZF eps he he'
  obtain ⟨x₂, hcard⟩ := GlobalTheory.Mem.An.card_primes_residue_ge_rpow hTZ eps he he'
  obtain ⟨x₃, C₃, hmean⟩ := GlobalTheory.T.multiplicative_weight_prime_sum hTZ hPg hZF eps he he'
  obtain ⟨x₄, hsz⟩ := Filter.eventually_atTop.mp (eventually_sizes he C₁ C₃)
  refine ⟨max (max x₁ x₂) (max x₃ x₄), C, hC, fun x hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨hx₁, hx₂⟩, hx₃, hx₄⟩ := hx
  obtain ⟨h4, h2, hlog, hQ4, hBP, hCx⟩ := hsz x hx₄
  have hx0 : 0 < x := by linarith
  have hXdef : GlobalTheoryTheory.X1 x eps = Real.exp (x ^ (eps / 5)) := rfl
  rw [← hXdef] at hBP
  set X := GlobalTheoryTheory.X1 x eps with hX
  have hX1 : 1 ≤ X := by rw [hXdef]; exact Real.one_le_exp (by linarith)
  have hX0 : 0 < X := by linarith
  have hlX : Real.log X = x ^ (eps / 5) := by rw [hXdef, Real.log_exp]
  have h65 : x ^ (eps / 6) ≤ x ^ (eps / 5) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hH1 : (1 / 4) * Real.log x ^ 2 * Real.log ((8 : ℕ) : ℝ) ≤ Real.log X := by
    rw [hlX]; exact_mod_cast hlog
  have hH2 : x ^ (eps / 6) ≤ Real.log X := hlX ▸ h65
  have hPc := hcard x hx₂ 8 3 (by norm_num) (by norm_num) X hX0 hH1 hH2
  have hm := hmean x hx₃ 8 3 dvd_rfl (by norm_num) (by norm_num) (by norm_num)
    (fun p hp hd => Or.inl (by
      have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hd)
      have : (p : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd two_pos this
      linarith)) X hX0 hH1 hH2 (fun _ => 1) rfl (fun _ _ => (mul_one _).symm) (fun _ => by simp)
  set P := Formalism.HermitianLattices.GL2PrimeSums.PP 8 3 X with hP
  have hmem : ∀ q ∈ P, q.Prime ∧ q % 8 = 3 ∧ Real.sqrt X < q ∧ (q : ℝ) ≤ X := by
    intro q hq
    simp only [hP, Formalism.HermitianLattices.GL2PrimeSums.PP, Finset.mem_filter, Finset.mem_Ioc] at hq
    obtain ⟨⟨ha, hb⟩, hp, hm⟩ := hq
    exact ⟨hp, hm, (Nat.floor_lt (Real.sqrt_nonneg _)).mp ha, (Nat.le_floor_iff hX0.le).mp hb⟩
  have hB := hbad (8 * X) (by linarith)
  have hB0 : 0 ≤ C₁ * (8 * X) ^ ((1 : ℝ) / 4) := by positivity

  have fam1 : ∀ q d : ℕ, q.Prime → q % 8 = 3 → d.Prime → d % 4 = 3 → q ≠ d →
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        GlobalTheoryTheory.Induces χ (GlobalTheoryTheory.psDir q) (8 * q * d) → N = q ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧
          GlobalTheoryTheory.IsRealChar χ ∧ ∀ a : ℕ, 0 < a → χ (a : ZMod N) = GlobalTheoryTheory.psDir q a := by
    intro q d hq hq8 hd hd4 hqd N _ χ hχ
    have := GlobalTheory.QuadPrim.main q d hq hd (by omega) hd4 hqd 1 0 0 (by simp) N χ (by simpa using hχ)
    simpa using this
  have fam2 : ∀ q d : ℕ, q.Prime → q % 8 = 3 → d.Prime → d % 4 = 3 → q ≠ d →
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        GlobalTheoryTheory.Induces χ (fun a => GlobalTheoryTheory.chi8 a * GlobalTheoryTheory.psDir q a) (8 * q * d) →
          N = 8 * q ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧ GlobalTheoryTheory.IsRealChar χ := by
    intro q d hq hq8 hd hd4 hqd N _ χ hχ
    obtain ⟨a, b, c, e, -⟩ :=
      GlobalTheory.QuadPrim.main q d hq hd (by omega) hd4 hqd 1 0 1 (by simp) N χ (by simpa using hχ)
    exact ⟨by simpa using a, b, c, e⟩
  have hs0 : 0 < x ^ (1 / 2 + eps) := Real.rpow_pos_of_pos hx0 _
  obtain ⟨q, hqP, hqS, hq1, hq2⟩ := exists_avoid P
    (fun p => ‖Formalism.HermitianLattices.GL2PrimeSums.sqSum x (fun _ => 1) p‖ ^ 2) (fun _ => by positivity)
    (fun q => ∃ d : ℕ, d.Prime ∧ d % 4 = 3 ∧ q ≠ d ∧
      ¬ GoodAllFor (8 * X) (GlobalTheoryTheory.psDir q) (8 * q * d))
    (fun q => ∃ d : ℕ, d.Prime ∧ d % 4 = 3 ∧ q ≠ d ∧
      ¬ GoodAllFor (8 * X) (fun a => GlobalTheoryTheory.chi8 a * GlobalTheoryTheory.psDir q a) (8 * q * d))
    (t := (x ^ (1 / 2 + eps) / 2) ^ 2)
    (lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) hPc) (by positivity) hm
    (by
      have : (x ^ (1 / 2 + eps)) ^ 2 = x * x ^ (2 * eps) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_one_add' hx0.le (by positivity)]
        congr 1; push_cast; ring
      rw [div_pow, this]
      nlinarith)
    (by
      refine le_trans ?_ (hBP.trans hPc)
      refine mul_le_mul_of_nonneg_left (card_le_of_levels hB0 hB _ id Function.injective_id ?_)
        (by norm_num)
      intro q hq
      obtain ⟨hqP, d, hd, hd4, hqd, hn⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp, h8, -, hle⟩ := hmem q hqP
      by_contra hc
      refine hn fun N _ χ hχ => ?_
      obtain ⟨a, b, c, e, -⟩ := fam1 q d hp h8 hd hd4 hqd N χ hχ
      by_contra hb
      subst a
      exact hc (level_mem_bad (N := N) χ (by linarith) hχ.1 b e c hb))
    (by
      refine le_trans ?_ (hBP.trans hPc)
      refine mul_le_mul_of_nonneg_left (card_le_of_levels hB0 hB _ (fun q => 8 * q)
        (mul_right_injective₀ (by norm_num)) ?_) (by norm_num)
      intro q hq
      obtain ⟨hqP, d, hd, hd4, hqd, hn⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp, h8, -, hle⟩ := hmem q hqP
      by_contra hc
      refine hn fun N _ χ hχ => ?_
      obtain ⟨a, b, c, e⟩ := fam2 q d hp h8 hd hd4 hqd N χ hχ
      by_contra hb
      subst a
      exact hc (level_mem_bad χ (by push_cast; linarith) hχ.1 b e c hb))
  obtain ⟨hp, h8, hlo, hle⟩ := hmem q hqP
  refine ⟨q, hp, h8, hlo, hle, fun d hd hd4 hqd => ?_⟩
  have g1 : GoodAllFor (8 * X) (GlobalTheoryTheory.psDir q) (8 * q * d) := by
    by_contra h; exact hq1 ⟨d, hd, hd4, hqd, h⟩
  have g2 : GoodAllFor (8 * X) (fun a => GlobalTheoryTheory.chi8 a * GlobalTheoryTheory.psDir q a) (8 * q * d) := by
    by_contra h; exact hq2 ⟨d, hd, hd4, hqd, h⟩
  refine ⟨g1, g2, fun N _ χ hχ => ?_⟩
  obtain ⟨-, -, hne, -, hval⟩ := fam1 q d hp h8 hd hd4 hqd N χ hχ
  have hlQ : Real.log (8 * X) = Real.log 8 + x ^ (eps / 5) := by
    rw [Real.log_mul (by norm_num) hX0.ne', hlX]
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  obtain ⟨k1, k2⟩ := hG x hx₁ (8 * X) N χ (by positivity) (by rw [hlQ]; linarith)
    (by rw [hlQ]; exact hQ4) hne (g1 N χ hχ)
  refine ⟨?_, k2⟩
  have hS : ∑ n ∈ Icc 1 ⌊x ^ (400 : ℝ)⌋₊, (GlobalTheoryTheory.cn x n : ℂ) * χ (n : ZMod N) =
      Formalism.HermitianLattices.GL2PrimeSums.sqSum x (fun _ => 1) q := by
    unfold Formalism.HermitianLattices.GL2PrimeSums.sqSum
    refine Finset.sum_congr (by first | rfl | simp) fun n hn => ?_
    have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
    rw [hval n hn0, GlobalTheoryTheory.psDir, GlobalTheoryTheory.kron,
      GlobalTheory.kronSym_neg_eq_jacobiSym_and_two.1 q n (by omega) hn0, mul_one]
    rfl
  rw [hS] at k1
  have k3 : ‖Formalism.HermitianLattices.GL2PrimeSums.sqSum x (fun _ => 1) q‖ ≤ x ^ (1 / 2 + eps) / 2 :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hqS
  have k4 : x ^ eps ≤ x ^ (1 / 2 + eps) / 2 := by
    have : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
    have h0 : 0 < x ^ eps := Real.rpow_pos_of_pos hx0 _
    rw [Real.rpow_add hx0]; nlinarith
  have k5 := norm_sub_le (GlobalTheoryTheory.gChi χ x + Formalism.HermitianLattices.GL2PrimeSums.sqSum x (fun _ => 1) q)
    (Formalism.HermitianLattices.GL2PrimeSums.sqSum x (fun _ => 1) q)
  rw [add_sub_cancel_right] at k5
  linarith
end GlobalTheory.ChoiceOfModulus
