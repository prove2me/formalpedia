-- Prove2me | solution 1 for GlobalTheory.DefFree.definiteGoodShare
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:21:43.300014+00:00
-- url     : https://prove2.me/submissions/03561ab4-8ec7-44d8-b60b-1c57f6244704

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_be.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPartStatement
import Definitions.hex_25.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPointActsLinearlyOnMultiplicityValuesPosDefStatement
import Definitions.hex_8f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoefficientSpaceDualDiscreteSeriesModelPosStatement
import Definitions.hex_78.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplicityMapPrescribedValueDefiniteStatement
import Definitions.hex_3b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankEqCardMulAndTraceEqZeroOfFreeValuesStatement
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfFiniteOrderUnipotentReductionLargePrimeStatement
import Definitions.hex_1d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOfFinOrderOfConjMemSelfDualLatticeStabilizerStatement
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDefiniteSelfDualOfBaseFramePosDefStatement
import Definitions.hex_39.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FreeMonoidAlgebraOfCharacterVanishesOffOneStatement
import Definitions.hex_15.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardMulFinrankSubgroupEigenspaceOfTraceVanishesStatement
import Definitions.hex_db.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGenericSeriesSquarefreeLabelsStatement
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodProjectorCoeffEqProdAtTwoTypePrimesStatement
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelsReadOnProductPrimeFieldGLStatement
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeLevelIdempotentProductAndCentralProductStatement
import Definitions.hex_6a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePrimeLargeAndOneModSixteenQDStatement
import Definitions.hex_43.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfLevelOnObjects
import Definitions.hex_76.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperLeftBlockEqSubmatrixOfRankEq
import Definitions.hex_c7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodTupleProjectorIsProjCentral
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_28.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamPSizesRecord
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ea.hex_2a.Def_Development_AutomorphicArithmetic_ExponentialBounds_BadShareWin
import Definitions.hex_7c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsNilpotentSubOneOfFullBlockUnipotent
import Theorems.hex_a2.hex_44.Thm_Formalism_BasicNotions_Scale_ez_le
import Theorems.hex_98.hex_d9.Thm_GlobalTheory_BadShare_Basic_countAt_of_trace_eq_zero
import Theorems.hex_62.hex_14.Thm_GlobalTheory_BadShare_Basic_isProj_tens2
import Theorems.hex_eb.hex_a1.Thm_GlobalTheory_BadShare_eGood_isProj_central
import Theorems.hex_75.hex_4c.Thm_GlobalTheory_DefFree_central_tens2
import Theorems.hex_fb.hex_ca.Thm_GlobalTheory_DefFree_d0_eq
import Theorems.hex_14.hex_eb.Thm_GlobalTheory_DefFree_dGood_eq
import Theorems.hex_1f.hex_f0.Thm_GlobalTheory_DefFree_free_last
import Theorems.hex_25.hex_a1.Thm_GlobalTheory_DefFree_principal_last
import Theorems.hex_2f.hex_9c.Thm_GlobalTheory_DefFree_sign_at_base_place_eq_embedding
import Theorems.hex_c5.hex_83.Thm_GlobalTheory_Published_GreenCuspidal_green
import Theorems.hex_26.hex_b9.Thm_GlobalTheory_T_coeff_e0_eq_eGood_mul_eGood
import Theorems.hex_fd.hex_5c.Thm_GlobalTheory_T_exists_genericSeries_squarefreeLabels
import Theorems.hex_1f.hex_bc.Thm_GlobalTheory_T_levels_read_on_product_primeFieldGL
import Theorems.hex_b1.hex_7d.Thm_GlobalTheory_T_range_levelIdempotentProduct_and_centralProduct
import Theorems.hex_8b.hex_ca.Thm_GlobalTheory_T_typePrime_large_and_one_mod_sixteen_q_d
import Theorems.hex_52.hex_37.Thm_GlobalTheory_sizes_record_at
import Theorems.hex_ee.hex_26.Thm_UpperTheory_Win_badShare_win
import Theorems.hex_5d.hex_01.Thm_UpperTheory_Win_fm_div_min_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefLift GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.DefFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Classical GlobalTheory.BadShare
theorem solution (hG : GlobalTheory.Published.GreenCuspidal) : DefiniteGoodShare := by
  intro eps heps
  by_cases h1 : eps ≤ 1
  swap
  · exact ⟨0, fun D L _ he => absurd (by have := L.sc.eps_lt; linarith) h1⟩
  obtain ⟨x₀, hx₀⟩ := UpperTheory.Win.badShare_win eps 5 heps h1
  refine ⟨max (max x₀ (Real.exp 209)) 16, fun D L hP he hx hS hE G _ _ Pl0 T A Ks _ _ _ R F h i hi b => ?_⟩
  subst he
  have hnum := GlobalTheory.T.typePrime_large_and_one_mod_sixteen_q_d D L hP
  have hbig := fun k => (hnum k).1
  obtain ⟨hPC, hdim, htr⟩ := principal_last h hbig hi
  have hd0 := (free_last h hbig hi b).2.2.2
  have hsz := GlobalTheory.sizes_record_at L hS 5 le_rfl ((le_max_right _ _).trans hx)
  have hr : 0 < D.R.r := by have := (hsz 0).2.2.2.2.1; omega
  have hτ : ∀ k : Fin 2, ∃ τ : (ZMod (D.host.g k))[X] → GG (D.host.g k) D.R.r → ℂ, IsSeries τ ∧
      ∀ f ∈ sqSet (D.host.g k) D.R.r, ∀ x, (D.ntypes.eSer k f).coeff x = zc (τ f) x := by
    intro k
    obtain ⟨Lb, -, hLb⟩ := hE k
    obtain ⟨τ, h1, h2⟩ := GlobalTheory.T.exists_genericSeries_squarefreeLabels hG.green (D.host.g k) Lb D.R.r
      (le_trans (by norm_num) (hnum k).2.2.2.2.2.2.2.2) hr
    exact ⟨τ, h1, fun f hf x => by rw [hLb]; convert h2 f hf x⟩
  choose τ hτ1 hτ2 using hτ
  obtain ⟨Φ, L₁, L₂, l1, l2, l3, l4⟩ := GlobalTheory.T.levels_read_on_product_primeFieldGL D G Pl0 T A Ks R F h.grp b
  have hez := GlobalTheory.T.coeff_e0_eq_eGood_mul_eGood D τ (fun k f hf x => by convert hτ2 k f hf x)
  set c : GProd D → ℂ := tens2 (eGood (fun _ => τ 0) (D.nd.chiT 0)) (eGood (fun _ => τ 1) (D.nd.chiT 1)) with hc
  have hcΦ : ∀ g, c (Φ g) = RealDat.eC (A := A) (sg0 D A) g := by
    intro g
    let γ : G0g D.nd := fun kv => match kv with
      | ⟨0, v⟩ => (Φ g).1 v
      | ⟨1, v⟩ => (Φ g).2 v
    rw [RealDat.eC, sign_at_base_place_eq_embedding R, l4 g γ (fun _ => rfl) (fun _ => rfl), hez γ]
    rfl
  have p0 := eGood_isProj_central _ _ _ _ (fun _ : D.nd.PlG 0 => τ 0) (D.nd.chiT 0) fun _ => hτ1 0
  have p1 := eGood_isProj_central _ _ _ _ (fun _ : D.nd.PlG 1 => τ 1) (D.nd.chiT 1) fun _ => hτ1 1
  have hcc : conv c c = c := (Basic.isProj_tens2 p0.1 p1.1).1
  have hcz : ∀ a, conv c a = conv a c := central_tens2 p0.2 p1.2
  obtain ⟨r1, r2⟩ := GlobalTheory.T.range_levelIdempotentProduct_and_centralProduct _ _ _ _ _ G _ Φ L₁ L₂ (F.lvl b).P (fun g => ((chiB F b g : ℂˣ) : ℂ)) (R.gW i (sg0 D A)) c l1
    (fun g => by rw [← l2 g, ← sign_at_base_place_eq_embedding R]; rfl) hcc hcz
  haveI : Nontrivial (R.HW i (sg0 D A)).H := Module.finrank_pos_iff.1 (by rw [hdim]; exact hPC.2.2.2.2.2.2.2)
  have hcount : CountAt (M := (R.HW i (sg0 D A)).H) ((R.gW i (sg0 D A)).comp Φ.symm.toMonoidHom) 0 := by
    refine Basic.countAt_of_trace_eq_zero _ fun γ hγ hu => ?_
    obtain ⟨g, rfl⟩ := Φ.surjective γ
    have := htr g (fun e => hγ (by rw [e, map_one])) (l3 g hu)
    simpa using this
  have hx1 := L.sc.one_lt_alt
  have hre : L.sc.x ^ L.sc.eps ≤ (D.R.r : ℝ) := by
    have a1 : L.sc.x ^ L.sc.eps ≤ L.sc.x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    have a2 := (hsz 0).2.1
    have a3 : D.R.f ≤ D.R.r := by
      have b1 : D.R.f ≤ D.R.k := D.R.f_le_k
      have := D.R.two_le_m
      unfold Ranks.r; omega
    have a4 : (D.R.f : ℝ) ≤ D.R.r := by exact_mod_cast a3
    rw [Real.rpow_two] at a1
    linarith
  obtain ⟨del, -, hdel, hsh⟩ := hx₀ L.sc.x (((le_max_left _ _).trans (le_max_left _ _)).trans hx) L.sc.ez
    L.sc.ez_le _ _ D.R.r D.R.m D.host.q D.host.d D.R.f
    (D.nd.PlG 0) (D.nd.PlG 1) (D.nd.card_PlG 0) (D.nd.card_PlG 1) (hnum 0).2 (hnum 1).2 (hsz 0).1 (hsz 1).1
    (by rw [Real.rpow_two]; exact (hsz 0).2.1) (hsz 0).2.2.1 (hsz 0).2.2.2.1 hre (hsz 0).2.2.2.2.2.1
    (UpperTheory.Win.fm_div_min_le L hP hS (((le_max_right _ _).trans (le_max_left _ _)).trans hx))
    L₁ L₂ (fun _ => τ 0) (fun _ => τ 1) (fun _ => hτ1 0) (fun _ => hτ1 1) (D.nd.chiT 0) (D.nd.chiT 1) _ _ hcount
  have hsum : ∑ g : G, c (Φ g) • R.gW i (sg0 D A) g = ∑ g : G, RealDat.eC (A := A) (sg0 D A) g • R.gW i (sg0 D A) g :=
    Finset.sum_congr rfl fun g _ => by rw [hcΦ g]
  rw [hsum] at r2
  rw [rk, rk, r1, r2, ← d0_eq h, ← dGood_eq h] at hsh
  have hd0' : (1 : ℝ) ≤ d0 R F b i := by exact_mod_cast hd0
  have hlt : Real.exp (-(L.sc.x ^ (L.sc.ez / 7))) < 1 :=
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (Real.rpow_pos_of_pos (by linarith) _))
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hsh, mul_pos (by linarith) (by linarith)⟩
