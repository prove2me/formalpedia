-- Prove2me | solution 1 for GlobalTheory.FlagUnfold.unfoldBound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:05:35.903695+00:00
-- url     : https://prove2.me/submissions/a2bd41cd-2947-4b62-9439-5f13d25aa235

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
import Definitions.hex_30.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SecondCountableFiniteAdelicUnitaryPoints
import Definitions.hex_95.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalPointsCountableDiscreteSubgroupAdelic
import Definitions.hex_0f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsSatFlag
import Definitions.hex_38.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedBasisSaturatedIsotropicFlagStatement
import Definitions.hex_43.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedBasisChangeModelsStatement
import Definitions.hex_f6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagsConjugateOfSameAdaptedModelsStatement
import Definitions.hex_06.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolProdLeTsumSlices
import Definitions.hex_0d.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagClassMeasureBoundLatticeStabiliserStatement
import Definitions.hex_a1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeEqMeasureInterFundamentalDom
import Definitions.hex_ac.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicInstanceExistsFundamentalDomain
import Definitions.hex_22.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnfoldingBound
import Theorems.hex_a5.hex_9b.Thm_GlobalTheory_CongTop_secondCountable_finiteAdelicPoints
import Theorems.hex_eb.hex_9d.Thm_GlobalTheory_FlagMeas_covol_prod_le_tsum_slices
import Theorems.hex_32.hex_8e.Thm_GlobalTheory_FlagSat_exists_isSatFlag
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_FlagUnfold_countable_dc
import Theorems.hex_e8.hex_e8.Thm_GlobalTheory_FlagUnfold_countable_lattices
import Theorems.hex_1f.hex_c9.Thm_GlobalTheory_FlagUnfold_dcRel_equiv
import Theorems.hex_a0.hex_42.Thm_GlobalTheory_FlagUnfold_exists_kSub
import Theorems.hex_1f.hex_60.Thm_GlobalTheory_FlagUnfold_latRel_equiv
import Theorems.hex_0c.hex_57.Thm_GlobalTheory_FlagUnfold_rel_out
import Theorems.hex_8a.hex_1b.Thm_GlobalTheory_FlagUnfold_sum_latGroup_le
import Theorems.hex_9a.hex_78.Thm_GlobalTheory_FlagUnfold_tsum_pi_prod_le
import Theorems.hex_90.hex_85.Thm_GlobalTheory_RatDiscrete_subgroup_countable_discrete
import Theorems.hex_9e.hex_6f.Thm_GlobalTheory_T_exists_adaptedBasis_saturatedIsotropicFlag
import Theorems.hex_e8.hex_a4.Thm_GlobalTheory_T_exists_adapted_basis_change_models
import Theorems.hex_b8.hex_9f.Thm_GlobalTheory_T_flagClass_measure_bound_lattice_stabiliser
import Theorems.hex_e2.hex_98.Thm_GlobalTheory_T_flags_conjugate_of_same_adapted_models
import Theorems.hex_27.hex_8a.Thm_GlobalTheory_adelicStab_isCompact_isOpen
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.FlagUnfold
theorem solution : UnfoldBound := by
  intro I I₀ p q a j _ hj hq hp hsame hsig hsig₀ c μf _ _ c₀ μ₀ _ _ hc hc₀ B hB hBs
  obtain ⟨e, he⟩ := hsame
  obtain ⟨Γ, hΓ⟩ := (GlobalTheory.RatDiscrete.subgroup_countable_discrete I).1
  obtain ⟨Γ₀, hΓ₀⟩ := (GlobalTheory.RatDiscrete.subgroup_countable_discrete I₀).1
  obtain ⟨K, hK⟩ := exists_kSub I
  obtain ⟨K₀, hK₀⟩ := exists_kSub I₀
  obtain ⟨hcK, hoK, -, -⟩ := GlobalTheory.adelicStab_isCompact_isOpen I
  have := GlobalTheory.CongTop.secondCountable_finiteAdelicPoints I
  have := GlobalTheory.CongTop.secondCountable_finiteAdelicPoints I₀
  have := countable_dc Γ₀ K₀ (hK₀ ▸ (GlobalTheory.adelicStab_isCompact_isOpen I₀).2.1)
  have := fun i => countable_lattices I.E (j i)
  have h0 : μf I.Kset ≠ 0 := (hoK.measure_pos μf ⟨1, hK ▸ K.one_mem⟩).ne'
  have ht : μf I.Kset ≠ ⊤ := hcK.measure_lt_top.ne
  let P : (∀ i, Quot (latRel I.E (j i))) × Quot (dcRel Γ₀ K₀) → Prop := fun t =>
    ∃ xf S T T' T₀, IsAdapted I I₀ e xf j S (fun i => (Quot.out (t.1 i)).1) (Quot.out t.2) T T' T₀
  have hP : ∀ t : {t // P t}, ∃ xf S T T' T₀,
    IsAdapted I I₀ e xf j S (fun i => (Quot.out (t.1.1 i)).1) (Quot.out t.1.2) T T' T₀ := fun t => t.2
  choose x S T T' T₀ had using hP
  have key := GlobalTheory.FlagMeas.covol_prod_le_tsum_slices I.Ginf I.Gf (Measure.pi fun v => Formalism.REAL.muG (I.ε v)) μf Γ K (typeSet I j B)
    {t // P t} x (fun t => flagGroup I (x t) (S t)) (fun t => {g | sizesAt I (x t) (S t) g ∈ B})
    (hK ▸ hoK.measurableSet)
    (fun t g hg => by
      obtain ⟨γ, h1, h2, h3⟩ := hg.1
      exact ⟨γ, by rwa [← SetLike.mem_coe, hΓ], h2, by rwa [← SetLike.mem_coe, hK]⟩)
    (fun y hy => by
      obtain ⟨R, hR, hRB⟩ := GlobalTheory.FlagSat.exists_isSatFlag I a j B y hy
      obtain ⟨Λ, x₀, U, U', U₀, hU⟩ := GlobalTheory.T.exists_adaptedBasis_saturatedIsotropicFlag I I₀ e p q a j he hsig hp hq hsig₀ y.2 R hR
      let t : (∀ i, Quot (latRel I.E (j i))) × Quot (dcRel Γ₀ K₀) :=
        (fun i => Quot.mk _ ⟨Λ i, hU.2.2.1 i⟩, Quot.mk _ x₀)
      obtain ⟨V, V', V₀, hV⟩ := GlobalTheory.T.exists_adapted_basis_change_models I I₀ e y.2 a j R Λ x₀ U U' U₀ hj hU
        (fun i => (Quot.out (t.1 i)).1) (Quot.out t.2)
        (fun i => rel_out (latRel_equiv I.E (j i)) ⟨Λ i, hU.2.2.1 i⟩)
        (by
          obtain ⟨γ, h1, k, h2, h3⟩ := rel_out (dcRel_equiv Γ₀ K₀) x₀
          exact ⟨γ, hΓ₀ ▸ h1, k, hK₀ ▸ h2, h3⟩)
      let t' : {t // P t} := ⟨t, y.2, R, V, V', V₀, hV⟩
      obtain ⟨γ, h1, k, h2, h3, h4⟩ := GlobalTheory.T.flags_conjugate_of_same_adapted_models I I₀ e y.2 a j R _ _ V V' V₀ hj hV (x t') (S t') (T t') (T' t')
        (T₀ t') (had t')
      refine ⟨t', γ, by rwa [← SetLike.mem_coe, hΓ], k, by rwa [← SetLike.mem_coe, hK], h3, ?_⟩
      show sizesAt I (x t') (S t') (γ.1 * y.1) ∈ B
      rwa [h4])
    (hK ▸ ht)
  rw [hΓ, hK] at key
  have loc := fun t : {t // P t} => GlobalTheory.T.flagClass_measure_bound_lattice_stabiliser I I₀ e (x t) a j (S t) _ _ (T t) (T' t) (T₀ t) hj (had t)
    p q hsig c c₀ hc hc₀ B hB hBs
  set C := ENNReal.ofReal (cIw p q j ^ I.f * (2 * Formalism.HermitianLatticesTheory.vInv I.E) ^ ((I.f : ℝ) * dimN I.n j / 2)) with hC
  set Z := ∫⁻ τ in B, ENNReal.ofReal (dens I.n I.f j τ) with hZ
  let f : ∀ i, Quot (latRel I.E (j i)) → ENNReal := fun i d =>
    ENNReal.ofReal (2 ^ (I.f * j i ^ 2)) * slabVol I.E (j i) (Quot.out d).1
  let g : Quot (dcRel Γ₀ K₀) → ENNReal := fun d => ENNReal.ofReal (∏ v, c₀ v) *
      covol (latGroup I₀ (Quot.out d)) (Measure.pi fun v => Formalism.REAL.muG (I₀.ε v)) Set.univ
  have hg : ∑' d, g d ≤ gaugeVol I₀ c₀ μ₀ := sum_latGroup_le I₀ Γ₀ hΓ₀ K₀ hK₀ c₀ μ₀
  have hf : ∑' t : ∀ i, Quot (latRel I.E (j i)), ∏ i, f i (t i) ≤
      ∏ i, ENNReal.ofReal (2 ^ (I.f * j i ^ 2)) * glVol I.E (j i) := by
    refine (tsum_pi_prod_le f).trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
    rw [ENNReal.tsum_mul_left]; rfl
  have hsum : ∑' t : {t // P t}, C * (∏ i, f i (t.1.1 i)) * g t.1.2 * Z ≤
      C * (∏ i, ENNReal.ofReal (2 ^ (I.f * j i ^ 2)) * glVol I.E (j i)) * gaugeVol I₀ c₀ μ₀ * Z := by
    refine (ENNReal.tsum_comp_le_tsum_of_injective (f := Subtype.val) Subtype.val_injective
      (fun t : (∀ i, Quot (latRel I.E (j i))) × Quot (dcRel Γ₀ K₀) =>
        C * (∏ i, f i (t.1 i)) * g t.2 * Z)).trans ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_prod']
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    gcongr
  refine le_trans ?_ hsum
  refine le_trans ?_ (ENNReal.tsum_le_tsum loc)
  rw [ENNReal.tsum_mul_left, mul_div_assoc]
  gcongr
  rw [ENNReal.div_le_iff h0 ht, mul_comm]
  exact key
