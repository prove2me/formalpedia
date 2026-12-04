-- Prove2me | solution 1 for GlobalTheory.NL.ExtLattice.mem_N_of_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:51:32.716481+00:00
-- url     : https://prove2.me/submissions/d0272c6e-bf4d-428e-94b6-319b926b5e6c

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_2e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrob
import Definitions.hex_24.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleComparisonOfWachBasis
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_6f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachModuleOfXPowSmulFrobeniusGamma
import Theorems.hex_3c.hex_f4.Thm_P2M_GlobalTheory_NL_ExtLattice___smul_9a4aa3ebf147
import Theorems.hex_af.hex_d6.Thm_P2M_GlobalTheory_NL_ExtLattice___smul_8128f1f70f8a
import Theorems.hex_89.hex_2d.Thm_GlobalTheory_NL_ExtLattice_Q_def
import Theorems.hex_bd.hex_d0.Thm_GlobalTheory_NL_ExtLattice_sum_smul_sum
import Theorems.hex_d3.hex_9c.Thm_GlobalTheory_NL_ExtLattice_X_smul_injective
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.ExtLattice
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace GlobalTheory.NL.ExtLattice
theorem _root_.solution {r : ℕ} (b : Fin r → W.DD T) (hbN : ∀ j, b j ∈ W.N T)
    (hspan : ∀ x ∈ W.N T, ∃ u : Fin r → LetA O n, x = ∑ i, u i • b i)
    (hli : ∀ u u' : Fin r → LetA O n, ∑ i, u i • b i = ∑ i, u' i • b i → u = u')
    (a : ℕ)
    (hdiv : ∀ (mm mm' : ℕ) (B G G₁ Pm P₁ P₁' : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) (LetA O n)),
      (∀ i j, (G - 1) i j ∈ Ideal.span {(letπ : LetA O n)}) →
      (∀ i j, (G₁ - 1) i j ∈ Ideal.span {(letπ : LetA O n)}) →
      (W.X ^ a) • (G * B.map (W.γA W.gam)) = (W.γA W.gam W.X ^ a) • (B * G₁) →
      P₁ * P₁' = (W.Q ^ mm') • (1 : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) (LetA O n)) →
      Pm * B.map W.φA = (W.Q ^ mm) • (B * P₁) → ∀ i j, W.X ^ a ∣ B i j)
    (M : ℕ) (m : W.DD T) (hφ : W.Q ^ M • (W.φD T m - m) ∈ W.N T)
    (hγ : ∃ y ∈ W.N T, W.γD T W.gam m - m = (letπ : LetA O n) • y)
    (hX : W.X ^ a • m ∈ W.N T) : m ∈ W.N T := by

  have hΓ : ∀ j, ∃ u : Fin r → LetA O n, W.γD T W.gam (b j) = ∑ i, u i • b i ∧
      ∀ i, u i - (if i = j then 1 else 0) ∈ Ideal.span {(letπ : LetA O n)} := by
    intro j
    obtain ⟨y, hy, hyeq⟩ := W.N_π T W.gam (b j) (hbN j)
    obtain ⟨w, rfl⟩ := hspan y hy
    refine ⟨fun i => (if i = j then 1 else 0) + letπ * w i, ?_, fun i => ?_⟩
    · rw [sub_eq_iff_eq_add'.1 hyeq]
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.smul_sum, smul_smul]
    · rw [add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  choose Γc hΓeq hΓmem using hΓ
  have hcomm : ∀ (e : LetA O n) (x : LetA O n) (z : W.DD T), e • (x • z) = x • (e • z) :=
    fun e x z => smul_comm _ _ _

  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ j, W.Q ^ K • W.φD T (b j) ∈ W.N T := by
    choose k hk using fun j => W.N_φ T (b j) (hbN j)
    refine ⟨∑ j, k j, fun j => ?_⟩
    have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ j)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul]
    exact (W.N T).smul_mem _ (by rw [← Q_def]; exact hk j)
  choose Φc hΦc using fun j => hspan _ (hK j)

  have hspanφ : Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T))) ≤
      Submodule.span (LetA O n) (Set.range fun i => W.φD T (b i)) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, rfl⟩ := hspan x hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [φ_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, ∀ j, W.Q ^ k' • b j ∈
      Submodule.span (LetA O n) (Set.range fun i => W.φD T (b i)) := by
    choose k hk using fun j => W.N_φinv T (b j) (hbN j)
    refine ⟨∑ j, k j, fun j => ?_⟩
    have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ j)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul]
    exact Submodule.smul_mem _ _ (hspanφ (by rw [← Q_def]; exact hk j))
  choose Ψc hΨc using fun j => (Submodule.mem_span_range_iff_exists_fun _).1 (hk' j)

  obtain ⟨c, hc⟩ := hspan _ hX
  obtain ⟨υ, hυ⟩ := hspan _ hφ
  obtain ⟨y, hy, hym⟩ := hγ
  obtain ⟨ω, rfl⟩ := hspan y hy

  have E1 : ∀ i, W.X ^ a * ∑ k, Γc k i * W.γA W.gam (c k) =
      W.γA W.gam W.X ^ a * (c i + letπ * W.X ^ a * ω i) := by
    have h1 : W.X ^ a • W.γD T W.gam (W.X ^ a • m) =
        ∑ i, (W.X ^ a * ∑ k, Γc k i * W.γA W.gam (c k)) • b i := by
      rw [hc, map_sum]
      simp_rw [γ_smul, hΓeq]
      rw [sum_smul_sum W T b _ (fun i k => Γc k i), Finset.smul_sum]
      simp_rw [smul_smul]
    have h2 : W.X ^ a • W.γD T W.gam (W.X ^ a • m) =
        ∑ i, (W.γA W.gam W.X ^ a * (c i + letπ * W.X ^ a * ω i)) • b i := by
      calc W.X ^ a • W.γD T W.gam (W.X ^ a • m)
          = W.γA W.gam W.X ^ a • (W.X ^ a • m) + (W.γA W.gam W.X ^ a * letπ * W.X ^ a) •
              ∑ i, ω i • b i := by
            rw [γ_smul, map_pow, sub_eq_iff_eq_add'.1 hym]
            have hA : W.X ^ a * W.γA W.gam W.X ^ a = W.γA W.gam W.X ^ a * W.X ^ a := mul_comm _ _
            have hB : W.X ^ a * (W.γA W.gam W.X ^ a * letπ) = W.γA W.gam W.X ^ a * letπ * W.X ^ a := by ring
            simp only [smul_add, smul_smul, hA, hB]
        _ = _ := by
            rw [hc, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
    exact congrFun (hli _ _ (h1.symm.trans h2))
  have E2 : ∀ i, W.Q ^ M * ∑ k, Φc k i * W.φA (c k) =
      W.Q ^ K * W.Q ^ a * W.Q ^ M * c i + W.Q ^ K * W.X ^ a * W.Q ^ a * υ i := by
    have h1 : W.Q ^ M • W.Q ^ K • W.φD T (W.X ^ a • m) =
        ∑ i, (W.Q ^ M * ∑ k, Φc k i * W.φA (c k)) • b i := by
      rw [hc, map_sum, Finset.smul_sum]
      simp_rw [φ_smul, hcomm (W.Q ^ K), hΦc]
      rw [sum_smul_sum W T b _ (fun i k => Φc k i), Finset.smul_sum]
      simp_rw [smul_smul]
    have h2 : W.Q ^ M • W.Q ^ K • W.φD T (W.X ^ a • m) =
        ∑ i, (W.Q ^ K * W.Q ^ a * W.Q ^ M * c i + W.Q ^ K * W.X ^ a * W.Q ^ a * υ i) • b i := by
      calc W.Q ^ M • W.Q ^ K • W.φD T (W.X ^ a • m)
          = (W.Q ^ K * W.Q ^ a * W.Q ^ M) • (W.X ^ a • m) + (W.Q ^ K * W.X ^ a * W.Q ^ a) •
              (W.Q ^ M • (W.φD T m - m)) := by
            rw [φ_smul, map_pow, W.φA_X, mul_pow]
            have hA : W.Q ^ K * W.Q ^ a * W.Q ^ M * W.X ^ a = W.Q ^ K * W.X ^ a * W.Q ^ a * W.Q ^ M := by ring
            have hB : W.Q ^ M * (W.Q ^ K * (W.X ^ a * W.Q ^ a)) = W.Q ^ K * W.X ^ a * W.Q ^ a * W.Q ^ M := by ring
            simp only [smul_sub, smul_smul, hA, hB]
            abel
        _ = _ := by
            rw [hc, hυ, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, smul_smul, ← add_smul]
    exact congrFun (hli _ _ (h1.symm.trans h2))
  have E3 : ∀ j l, ∑ i, Φc i l * Ψc j i = if l = j then W.Q ^ K * W.Q ^ k' else 0 := by
    intro j
    have h1 : W.Q ^ K • W.Q ^ k' • b j = ∑ l, (∑ i, Φc i l * Ψc j i) • b l := by
      rw [← hΨc j, Finset.smul_sum]
      simp_rw [hcomm (W.Q ^ K), hΦc]
      exact sum_smul_sum W T b _ (fun l i => Φc i l)
    have h2 : W.Q ^ K • W.Q ^ k' • b j = ∑ l, (if l = j then W.Q ^ K * W.Q ^ k' else 0) • b l := by
      simp [ite_smul, smul_smul]
    exact congrFun (hli _ _ (h1.symm.trans h2))

  have key := hdiv (M + a) (K + k')
    (Matrix.fromBlocks (W.X ^ a • (1 : Matrix (Fin r) (Fin r) (LetA O n))) (Matrix.of fun i _ => -c i) 0
      (W.X ^ a • (1 : Matrix Unit Unit (LetA O n))))
    (Matrix.fromBlocks (Matrix.of fun i j => Γc j i) (Matrix.of fun i _ => letπ * ω i) 0 1)
    (Matrix.fromBlocks (Matrix.of fun i j => Γc j i) 0 0 1)
    (Matrix.fromBlocks (W.Q ^ M • Matrix.of fun i j => Φc j i) (Matrix.of fun i _ => W.Q ^ K * υ i) 0
      (W.Q ^ (K + M) • (1 : Matrix Unit Unit (LetA O n))))
    (Matrix.fromBlocks (Matrix.of fun i j => Φc j i) 0 0 (W.Q ^ K • (1 : Matrix Unit Unit (LetA O n))))
    (Matrix.fromBlocks (Matrix.of fun i j => Ψc j i) 0 0 (W.Q ^ k' • (1 : Matrix Unit Unit (LetA O n))))
    ?_ ?_ ?_ ?_ ?_
  · have hd : ∀ i, ∃ d, c i = W.X ^ a * d := fun i => by
      have := key (Sum.inl i) (Sum.inr ())
      exact (by simpa [dvd_neg] using this : W.X ^ a ∣ c i)
    choose d hd using hd
    have e : W.X ^ a • m = W.X ^ a • ∑ i, d i • b i := by
      rw [hc, Finset.smul_sum]
      simp_rw [hd, smul_smul]
    rw [X_smul_injective W T a e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbN i)
  · rintro (i | i) (j | j)
    · simpa [Matrix.one_apply] using hΓmem j i
    · simpa using Ideal.mul_mem_right (ω i) (Ideal.span {(letπ : LetA O n)}) (Ideal.mem_span_singleton_self _)
    · simp
    · simp
  · rintro (i | i) (j | j)
    · simpa [Matrix.one_apply] using hΓmem j i
    · simp
    · simp
    · simp
  · refine Matrix.ext fun p q => ?_
    rcases p with i | i <;> rcases q with j | j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite (W.γA W.gam)]
      ring
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite (W.γA W.gam)]
      linear_combination (-1 : LetA O n) * E1 i
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite (W.γA W.gam)]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite (W.γA W.gam)]
      ring
  · refine Matrix.ext fun p q => ?_
    rcases p with i | i <;> rcases q with j | j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      rw [E3 j i, pow_add]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      ring
  · refine Matrix.ext fun p q => ?_
    rcases p with i | i <;> rcases q with j | j
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite W.φA]
      rw [W.φA_X]; ring
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite W.φA]
      rw [W.φA_X]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum]
      linear_combination (-1 : LetA O n) * E2 i
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite W.φA]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, apply_ite W.φA]
      rw [W.φA_X]; ring
end GlobalTheory.NL.ExtLattice
