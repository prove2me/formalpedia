-- Prove2me | solution 1 for GlobalTheory.Cyc.Decomp.exists_decompletion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:58.578064+00:00
-- url     : https://prove2.me/submissions/c1fbabd0-d92f-4808-bfab-68d13444ee33

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeAlgebraMapOC
import Definitions.hex_b9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAlmostOntoOfLevels
import Definitions.hex_4e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OcTensorCoeffActionMatrixMultiplicativeStatement
import Definitions.hex_c5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompletionFrameOfMatrixFormStatement
import Definitions.hex_fe.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaFrobeniusInverseShiftStatement
import Definitions.hex_9d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KapIdemMemInCStatement
import Definitions.hex_e3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OcTensorCoeffBasisCoordsMemCyclotomicLevelOfPoweStatement
import Definitions.hex_f5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtRho1OfMemIdealPowerStatement
import Definitions.hex_26.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IoEquivariantStatement
import Definitions.hex_27.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankCountStatement
import Definitions.hex_12.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroupsStatement
import Definitions.hex_13.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimeEqMulPrimitiveRootSubOnePowStatement
import Definitions.hex_70.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAinfTensorLatticeSpecialisationStatement
import Definitions.hex_56.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearIteratePrimePowSubMemFiltrationStatement
import Definitions.hex_9f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionSubMemSpanPowSuccStatement
import Definitions.hex_7b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegralStatement
import Definitions.hex_a5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeSandwichAinfStatement
import Definitions.hex_5b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorPropertiesStatement
import Definitions.hex_4b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplexStatement
import Definitions.hex_38.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompletionFrameOfLattice
import Theorems.hex_91.hex_92.Thm_GlobalTheory_Cyc_Decomp_exists_lift
import Theorems.hex_10.hex_b8.Thm_P2M_GlobalTheory_Cyc_Decomp__D_pow_sub_d4223791bb0d
import Theorems.hex_79.hex_34.Thm_GlobalTheory_Cyc_Decomp_one_add_X
import Theorems.hex_31.hex_19.Thm_P2M_GlobalTheory_Cyc_Decomp__A_letE_887bcc400919
import Theorems.hex_33.hex_22.Thm_GlobalTheory_Cyc_Decomp_assemble
import Theorems.hex_4d.hex_f5.Thm_GlobalTheory_Cyc_Decomp_zeta_pow
import Theorems.hex_f0.hex_c7.Thm_GlobalTheory_Cyc_Decomp_zeta_prim
import Theorems.hex_98.hex_47.Thm_GlobalTheory_Cyc_Decomp_act_zeta
import Theorems.hex_b4.hex_22.Thm_GlobalTheory_Cyc_Decomp_zeta_sub_one_mem
import Theorems.hex_48.hex_29.Thm_GlobalTheory_Cyc_Decomp_norm_zeta_sub_one_lt
import Theorems.hex_d9.hex_60.Thm_GlobalTheory_Cyc_Decomp_tmul_one_pow
import Theorems.hex_7e.hex_98.Thm_GlobalTheory_Cyc_Decomp_one_add_pow_sub
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0f.hex_f3.Thm_GlobalTheory_Cyc_AlmostTrace_Hinf_le_Gj
import Theorems.hex_e7.hex_8a.Thm_GlobalTheory_Cyc_AlmostTrace_Ks_mono
import Theorems.hex_23.hex_f2.Thm_GlobalTheory_Cyc_Decomp_act_zC
import Theorems.hex_04.hex_73.Thm_GlobalTheory_Cyc_Decomp_inclR_gRA
import Theorems.hex_ca.hex_ac.Thm_GlobalTheory_Cyc_Decomp_inclR_injective
import Theorems.hex_08.hex_03.Thm_GlobalTheory_Cyc_Decomp_kap_thR_gRA
import Theorems.hex_05.hex_fb.Thm_GlobalTheory_Cyc_Decomp_thR_tmul
import Theorems.hex_8b.hex_7a.Thm_GlobalTheory_T_cyclotomicLevelSubgroup_mem_wachSubgroups
import Theorems.hex_af.hex_48.Thm_GlobalTheory_T_exists_ainf_tensor_lattice_specialisation
import Theorems.hex_48.hex_75.Thm_GlobalTheory_T_exists_basis_and_equiv_fin_prod_of_basis
import Theorems.hex_b1.hex_c6.Thm_GlobalTheory_T_exists_continuous_galoisLatticeMatrix_integral
import Theorems.hex_0f.hex_fa.Thm_GlobalTheory_T_exists_cyclotomicTowerLevelGenerator_properties
import Theorems.hex_48.hex_d1.Thm_GlobalTheory_T_exists_fontaineTheta_frobeniusInverse_shift
import Theorems.hex_39.hex_ee.Thm_GlobalTheory_T_gammaAction_sub_mem_span_pow_succ
import Theorems.hex_0a.hex_6b.Thm_GlobalTheory_T_io_equivariant_alt
import Theorems.hex_ac.hex_7a.Thm_GlobalTheory_T_kap_mem_inC_of_invariant
import Theorems.hex_54.hex_29.Thm_GlobalTheory_T_norm_lt_rho1_of_mem_ideal_power
import Theorems.hex_0a.hex_5a.Thm_GlobalTheory_T_ocTensorCoeffActionMatrix_multiplicative
import Theorems.hex_b2.hex_82.Thm_GlobalTheory_T_ocTensorCoeffBasisCoords_mem_cyclotomicLevel_of_powerSeries
import Theorems.hex_d9.hex_3c.Thm_GlobalTheory_T_wach_lattice_sandwich_Ainf
import Theorems.hex_33.hex_77.Thm_GlobalTheory_TateDecomp_Ks_mono
import Theorems.hex_6f.hex_8a.Thm_P2M_GlobalTheory_T_exists_prime_eq_mul_primitiveRoot_sub_one_pow__74094141c1d8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Decomp
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace GlobalTheory.Cyc.Decomp
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; ∀ (T : LocLat S.G S.Qp S.LL S.O) (M0 h0 : ℕ), HypW S E T M0 h0 → ∀ (d : ℕ) (M : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l)) (A : ↥(OL LL) → Matrix (Fin d) (Fin d) (PadicComplex l)), IsMat K LL T M A → ∃ (Dm : Matrix (Fin d) (Fin d) (PadicComplex l)) (U : GQ l → Matrix (Fin d) (Fin d) (PadicComplex l)) (g : GQ l), IsDec (D.locA l).actC (D.loc l).χQ K (mN l s (M0 + h0)) M Dm U g ∧ ∀ a i j, (Dm⁻¹ * A a * Dm) i j ∈ intC (Ks K (mN l s (M0 + h0))) := by
  intro D HW F l _ K s LL h S E T M0 h0 hW d M A hM
  obtain ⟨-, -, N, hN⟩ := hW
  obtain ⟨hsw1, hsw2⟩ := GlobalTheory.T.wach_lattice_sandwich_Ainf D HW F l K s LL h T M0 h0 N hN
  obtain ⟨⟨ι, _, b, hli, hsp⟩, -, -, hW2, hW3, -⟩ := hN
  obtain ⟨f, o, ⟨e⟩⟩ := GlobalTheory.T.exists_basis_and_equiv_fin_prod_of_basis l K LL T d M A ι _ hM hli hsp
  generalize hn : n0 l (M0 + h0) = n
  have hm : mN l s (M0 + h0) = s + (s + n + 1) := by rw [mN, hn]; ring
  generalize mN l s (M0 + h0) = m at hm ⊢
  have hs1 : 1 ≤ s := h.1
  let AI := D.locA l
  have hact : IsActC AI.actC := ⟨AI.actC_ext, AI.actC_norm⟩
  have hcyc : IsCyc (D.loc l).χQ := (D.loc l).χQ_cyc
  obtain ⟨θ, hθ⟩ := GlobalTheory.T.exists_fontaineTheta_frobeniusInverse_shift l (D.loc l) AI n
  obtain ⟨Φ, hΦ1, hΦ2, hΦ3, hΦ4⟩ := GlobalTheory.T.exists_ainf_tensor_lattice_specialisation l (D.loc l) AI K LL T d f n M A o θ hM hθ
  obtain ⟨hl1, hA1, -, -⟩ := GlobalTheory.T.ocTensorCoeffActionMatrix_multiplicative l K LL T d f M A o hM
  obtain ⟨hM1, hM2, -, -⟩ := (GlobalTheory.T.exists_continuous_galoisLatticeMatrix_integral l K LL T).2 d M A hM
  obtain ⟨z, hz1, hz2, hz3⟩ := exists_lift S E T N (E.io S.W.X) M0 h0 (inclR_injective LL) hsw1 hsw2
  have hgrp := GlobalTheory.T.cyclotomicLevelSubgroup_mem_wachSubgroups l (D.loc l) AI K s LL h ((HW l).W K s LL h) ((HW l).W_s K s LL h)
  have hGs : Gj K s ≤ GK K := IntermediateField.fixingSubgroup_antitone h.2.2.1
  have hms : Gj K m ≤ Gj K s :=
    IntermediateField.fixingSubgroup_antitone (AlmostTrace.Ks_mono K (by omega))
  obtain ⟨⟨g₀, hg₀⟩, hgen⟩ := GlobalTheory.T.exists_cyclotomicTowerLevelGenerator_properties l AI.actC (D.loc l).χQ hact hcyc K s ⟨h.1, h.2.1⟩
  have hg := (hgen g₀ hg₀).1 (s + n + 1)
  rw [← hm] at hg
  let φ : LetA S.O S.n →+* OCO LL := (thR LL θ).comp E.io.toRingHom
  have hφ : ∀ a, φ a = thR LL θ (E.io a) := fun a => rfl
  have hφa : ∀ a : ↥(OL LL), φ (algebraMap S.O (LetA S.O S.n) a) = (1 : OC l) ⊗ₜ[ℤ_[l]] a := by
    intro a
    exact (congrArg (thR LL θ) (E.io.commutes a)).trans ((thR_tmul LL θ a 1).trans (by rw [map_one]))
  have hφπ : φ letπ = (AI.ζ (s + n) - 1) ⊗ₜ[ℤ_[l]] (1 : ↥(OL LL)) := by
    rw [hφ, E.io_π]
    exact (thR_tmul LL θ 1 _).trans (by rw [map_sub, map_one, hθ.2])
  let w : Ainf l := WittVector.teichmuller l (AI.εroot s) ^ l ^ (s - 1) - 1
  have hx : E.io S.W.X = ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] w : RA LL) := by
    have h1 := congrArg E.io (one_add_X S)
    have h2 : S.PD.p = l := (D.loc l).PD_p K
    have h3 : S.W.s = s := (HW l).W_s K s LL h
    rw [map_add, map_one, map_pow, map_add, map_one, E.io_π, h2, h3] at h1
    exact add_left_cancel (h1.trans (one_add_pow_sub LL _ _))
  have hθw : θ w = AI.ζ (1 + n) - 1 := by
    rw [map_sub, map_one, map_pow, hθ.2, show s + n = (1 + n) + (s - 1) by omega, zeta_pow]
  let c : PadicComplex l := ((AI.ζ (1 + n) : OC l) : PadicComplex l) - 1
  have hprim := zeta_prim AI (1 + n) (by omega)
  obtain ⟨u, hu, hlu⟩ := GlobalTheory.T.exists_prime_eq_mul_primitiveRoot_sub_one_pow' l (M0 + h0) _ (by rw [hn]; exact hprim)
  have hc0 : c ≠ 0 := sub_ne_zero.2 (hprim.ne_one
    (Nat.one_lt_pow (by omega) (Fact.out : l.Prime).one_lt))
  have hsc : ∀ (r : RA LL) (k : ℕ) (v : TW (RA LL) (show LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL) from T)),
      thR LL θ r = (AI.ζ (1 + n) - 1) ⊗ₜ[ℤ_[l]] (1 : ↥(OL LL)) → Φ (r ^ k • v) = c ^ k • Φ v := by
    intro r k v hr
    rw [hΦ1, map_pow, hr, tmul_one_pow, hl1, hA1, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  let x : RA LL := E.io S.W.X
  have hx' : x = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] w := hx
  have hx1 : thR LL θ x = (AI.ζ (1 + n) - 1) ⊗ₜ[ℤ_[l]] (1 : ↥(OL LL)) := by
    rw [hx', thR_tmul, hθw]
  have hx2 : ∀ σ ∈ Gj K m, thR LL θ (gRA AI LL σ x) =
      (AI.ζ (1 + n) - 1) ⊗ₜ[ℤ_[l]] (1 : ↥(OL LL)) := by
    intro σ hσ
    have h1 : θ (AI.actWHom σ w) = AI.ζ (1 + n) - 1 := by
      apply Subtype.ext
      rw [hθ.1, hθw]
      change AI.actC σ (((AI.ζ (1 + n) : OC l) : PadicComplex l) - 1) =
        ((AI.ζ (1 + n) : OC l) : PadicComplex l) - 1
      rw [map_sub, map_one, act_zeta AI K (by omega) σ hσ]
    rw [hx', ← h1]
    rfl
  let Ψ : ↥N →+ (Fin d → PadicComplex l) := Φ.comp z
  have hΨ : ∀ y, Ψ y = Φ (z y) := fun y => rfl
  have hmain : ∀ (σ : ↥(GK K)), (σ : GQ l) ∈ Gj K m → ∀ y y' : ↥N,
      (y' : S.W.DD T) = S.W.γD T (S.W.resΓ σ) y →
      Ψ y' = (M σ).mulVec (fun i => AI.actC σ (Ψ y i)) := by
    intro σ hσ y y' hy
    have h1 := congrArg Φ (hz2 σ (gRA AI LL σ) (inclR_gRA AI LL σ) y y' hy)
    have h2 := (hsc _ M0 _ hx1).symm.trans (h1.trans (hsc _ M0 _ (hx2 σ hσ)))
    have h3 := smul_right_injective (Fin d → PadicComplex l) (pow_ne_zero M0 hc0) h2
    exact h3.symm.trans (hΦ3 σ (z y))
  haveI : FiniteDimensional ℚ_[l] ↥(K0 K) :=
    haveI := K.2
    FiniteDimensional.of_injective
      (IntermediateField.inclusion (inf_le_left : K0 K ≤ K.1)).toLinearMap
      (IntermediateField.inclusion_injective (inf_le_left : K0 K ≤ K.1))
  haveI : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  have hidem : ∀ i k, kap o (φ (letE i)) k ∈ inC (Ks K m) := by
    intro i k
    have h1 : IsIdempotentElem (letE i : LetA S.O S.n) := by
      change letE i * letE i = letE i
      rw [letE, ← Pi.single_mul, mul_one]
    have h2 := GlobalTheory.T.kap_mem_inC_of_invariant l AI.actC K LL f o (φ (letE i)) hact (h1.map φ) (fun σ hσ k => by
      have h3 := GlobalTheory.T.io_equivariant_alt l (D.loc l) AI K s LL h _ ((F l).E K s LL h) ⟨σ, hσ⟩ (letE i)
      let r : RA LL := E.io (letE i)
      have h4 : gRA AI LL σ r = r := by
        apply inclR_injective LL
        rw [inclR_gRA]
        exact h3.symm.trans (congrArg (fun a => inclR LL (E.io a)) (γA_letE S _ i))
      exact (kap_thR_gRA AI o hθ σ _ k).symm.trans
        (congrArg (fun r => kap o (thR LL θ r) k) h4)) k
    exact Set.image_mono (h.2.2.1.trans (AlmostTrace.Ks_mono K (show s ≤ m by omega))) h2
  refine assemble AI.actC (D.loc l).χQ K LL m d f M A o (LetA S.O S.n) ↥N ι b e
    (algebraMap S.O (LetA S.O S.n)) φ Ψ
    (Ideal.span {((l : ℕ) : LetA S.O S.n) ^ 2} ⊔
      (Ideal.span {((l : ℕ) : LetA S.O S.n), letπ}) ^ (l ^ (s + n))) (g₀ ^ l ^ (s + n + 1)) hact hg
    (fun i j => (hM1 i j).mono fun σ hσ => hGs (hms hσ))
    (fun σ hσ τ hτ => hM2 σ (hGs (hms hσ)) τ (hGs (hms hτ))) (fun σ _ τ hτ => ?_)
    (fun a y => ?_) (fun a => ?_)
    (GlobalTheory.T.ocTensorCoeffBasisCoords_mem_cyclotomicLevel_of_powerSeries l K LL m (Module.finrank ℚ_[l] ↥(K0 K)) f o φ _ hφa hφπ (norm_zeta_sub_one_lt AI _ (by omega))
      (zeta_sub_one_mem AI K (by omega)) hidem)
    (GlobalTheory.T.norm_lt_rho1_of_mem_ideal_power l LL (s + n) _ f o φ _ (by omega) (zeta_prim AI _ (by omega)) hφπ)
    (fun y i => hΦ2 _ i) (fun σ hσ y => ?_) (fun σ hσ y => ?_) (fun y => ?_)
    (c ^ (M0 + h0)) u hu hlu (fun j => ?_)
  · obtain ⟨b', hb', -⟩ := hM
    ext i j
    have := hb' ⟨τ, hGs (hms hτ)⟩ i j
    rw [Matrix.map_apply]
    exact (congrArg _ this).trans ((act_zC hact σ _).trans this.symm)
  · exact (congrArg Φ (hz1 a y)).trans (hΦ1 _ _)
  · rw [hφa, hl1]
    exact one_smul _ _
  · exact ⟨⟨_, hW2 ⟨σ, hGs (hms hσ)⟩ ((hgrp _).1 (hms hσ)) y y.2⟩, hmain ⟨σ, hGs (hms hσ)⟩ hσ y _ rfl⟩
  · have hσ' := AlmostTrace.Hinf_le_Gj K m hσ
    refine hmain ⟨σ, hGs (hms hσ')⟩ hσ' y y ?_
    have h1 : S.W.resΓ ⟨σ, hGs (hms hσ')⟩ = 1 := (hgrp _).2 hσ
    rw [h1, S.W.γD_one]
  · have h1 : (⟨g₀, hGs hg₀.1⟩ : ↥(GK K)) ∈ S.W.GKs := (hgrp _).1 hg₀.1
    obtain ⟨y', hy', hy''⟩ := γD_pow_sub S T N l (S.W.resΓ ⟨g₀, hGs hg₀.1⟩) (hW2 _ h1) (hW3 _ h1)
      (GlobalTheory.T.gammaAction_sub_mem_span_pow_succ D HW l K s LL h _ h1) (s + n) y
    refine ⟨y', hy'', hmain ((⟨g₀, hGs hg₀.1⟩ : ↥(GK K)) ^ l ^ (s + n + 1)) hg.1 y y' ?_⟩
    exact hy'.trans (congrArg (fun γ => S.W.γD T γ y) (S.W.resΓ.map_pow _ _).symm)
  · obtain ⟨t, ht⟩ := hΦ4 j
    rw [← ht, ← hsc _ _ _ hx1]
    have h1 : ∀ v ∈ AddSubgroup.closure {w : TW S.RA T | ∃ (r : S.RA) (y : ↥N), w = r • z y},
        Φ v ∈ AddSubgroup.closure
          {v | ∃ (x : OCO LL) (y : ↥N), v = (lam o A x).mulVec (Ψ y)} := by
      intro v hv
      induction hv using AddSubgroup.closure_induction with
      | mem v hv =>
        obtain ⟨r, y, rfl⟩ := hv
        exact AddSubgroup.subset_closure ⟨thR LL θ r, y, hΦ1 r (z y)⟩
      | zero => exact (Φ.map_zero).symm ▸ zero_mem _
      | add v v' _ _ ih ih' => exact (Φ.map_add v v').symm ▸ add_mem ih ih'
      | neg v _ ih => exact (Φ.map_neg v).symm ▸ neg_mem ih
    exact h1 _ (hz3 t)
end GlobalTheory.Cyc.Decomp
