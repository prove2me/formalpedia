-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagSlope.flag_slope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:43:34.617769+00:00
-- url     : https://prove2.me/submissions/88f5e042-a4c1-482b-922a-ea15fd19652a

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_e9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IntegralFlagEmbeddingCriterion
import Theorems.hex_8b.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_FlagSlope_val_det_le_one
import Theorems.hex_87.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_FlagSlope_one_le_prod_norm
import Theorems.hex_39.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_FlagSlope_norm_det_le
import Theorems.hex_03.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_FlagSlope_common_denominator
import Theorems.hex_b8.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_FlagSlope_rows_independent
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_cb.hex_64.Thm_GroundTheory_PAdicHodge_exists_maxMinor_ne_zero_of_linearIndependent
import Theorems.hex_42.hex_40.Thm_GroundTheory_PAdicHodge_linearIndependent_col_iff_mulVec_eq_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagSlope
open Matrix InnerProductSpace
namespace GlobalTheory.CompanionTheory.Ar.FlagSlope
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (r n' : ℕ) (J : ℕ → Fin r → K) (A : ℕ → (K →+* ℂ) → ℝ), (∀ i σ, 0 < A i σ) → (∀ (i : ℕ) (c : Fin r → 𝓞 K), (∀ k < i, ∑ j, (c j : K) * J k j = 0) → IsIntegral ℤ (∑ j, (c j : K) * J i j)) → (∀ i ≤ n', ∃ (σ : K →+* ℂ) (c : Fin r → ℂ), (∀ k < i, ∑ j, c j * σ (J k j) = 0) ∧ ∑ j, c j * σ (J i j) ≠ 0) → (∀ i ≤ n', ∀ (σ : K →+* ℂ) (c : Fin r → ℂ), (∀ k < i, ∑ j, c j * σ (J k j) = 0) → ‖∑ j, c j * σ (J i j)‖ ≤ A i σ * √(∑ j, ‖c j‖ ^ 2)) → 0 ≤ ∑ i ∈ Finset.range (n' + 1), ∑ σ : K →+* ℂ, Real.log (A i σ) := by
  intro K _ _ r n' J A hA hint hjump hbound
  classical
  let B : Matrix (Fin r) (Fin (n' + 1)) K := fun j i => J i j
  have hli : LinearIndependent K B.col := by
    rw [GroundTheory.PAdicHodge.linearIndependent_col_iff_mulVec_eq_zero]
    intro w hw
    refine rows_independent r (n' + 1) (fun i => J i) (fun i => ?_) w (fun j => ?_)
    · obtain ⟨σ, c, h1, h2⟩ := hjump i (by omega)
      exact ⟨σ, c, fun k hk => h1 k hk, h2⟩
    · exact congrFun hw j
  obtain ⟨s, hs⟩ := GroundTheory.PAdicHodge.exists_maxMinor_ne_zero_of_linearIndependent B hli
  let e : Fin (n' + 1) → Fin r := s.emb
  have he : Function.Injective e := s.emb.injective
  let D : Matrix (Fin (n' + 1)) (Fin (n' + 1)) K := fun i l => J i (e l)
  have hD0 : D.det ≠ 0 := by
    have : GroundTheory.PAdicHodge.maxMinor B s = D.det := by
      rw [← Matrix.det_transpose D]; rfl
    rwa [← this]
  have hDint : IsIntegral ℤ D.det := by
    obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := 𝓞 K) K D.det (fun v => by
        apply val_det_le_one (v.valuation K)
        intro i c hc hk
        obtain ⟨t, ht, y, hy⟩ := common_denominator v c hc
        let C : Fin r → 𝓞 K := Function.extend e y 0
        have hC : ∀ X : Fin r → K, ∑ j, (C j : K) * X j = (t : K) * ∑ l, c l * X (e l) := by
          intro X
          rw [Finset.mul_sum]
          symm
          apply Fintype.sum_of_injective e he
          · intro j hj
            simp [C, Function.extend_apply' _ _ _ (by simpa using hj)]
          · intro l
            simp only [C, he.extend_apply, hy]
            ring
        have hI := hint i C (fun k hk' => by
          rw [hC]
          have hk2 : k < n' + 1 := lt_trans hk' i.2
          have := hk ⟨k, hk2⟩ (Fin.lt_def.mpr hk')
          rw [show (∑ l, c l * J k (e l)) = ∑ j, c j * D ⟨k, hk2⟩ j from rfl, this, mul_zero])
        rw [hC] at hI
        let z : 𝓞 K := ⟨_, hI⟩
        have hz' : v.valuation K ((t : K) * ∑ l, c l * J i (e l)) ≤ 1 :=
          v.valuation_le_one (K := K) z
        rw [map_mul, ht, one_mul] at hz'
        exact hz')
    rw [← hy]
    exact y.isIntegral_coe
  have hDarch : ∀ σ : K →+* ℂ, ‖σ D.det‖ ≤ ∏ i : Fin (n' + 1), A i σ := by
    intro σ
    have hmap : σ D.det = (D.map σ).det := by rw [RingHom.map_det]; rfl
    rw [hmap]
    apply norm_det_le (D.map σ) (fun i => A i σ) (fun i => hA _ _)
    intro i c hk
    let C : Fin r → ℂ := Function.extend e c 0
    have hC : ∀ X : Fin r → ℂ, ∑ j, C j * X j = ∑ l, c l * X (e l) := by
      intro X
      symm
      apply Fintype.sum_of_injective e he
      · intro j hj
        simp [C, Function.extend_apply' _ _ _ (by simpa using hj)]
      · intro l
        simp only [C, he.extend_apply]
    have hCn : ∑ j, ‖C j‖ ^ 2 = ∑ l, ‖c l‖ ^ 2 := by
      symm
      apply Fintype.sum_of_injective e he
      · intro j hj
        simp [C, Function.extend_apply' _ _ _ (by simpa using hj)]
      · intro l
        simp only [C, he.extend_apply]
    have := hbound i (by omega) σ C (fun k hk' => by
      have hk2 : k < n' + 1 := lt_trans hk' i.2
      rw [hC (fun j => σ (J k j))]
      exact hk ⟨k, hk2⟩ (Fin.lt_def.mpr hk'))
    rw [hC (fun j => σ (J i j)), hCn] at this
    exact this
  have h1 := one_le_prod_norm _ hDint hD0
  have hne : ∀ σ : K →+* ℂ, ‖σ D.det‖ ≠ 0 := fun σ => by
    simpa using hD0
  have hlog : 0 ≤ ∑ σ : K →+* ℂ, Real.log ‖σ D.det‖ := by
    rw [← Real.log_prod (fun σ _ => hne σ)]
    exact Real.log_nonneg h1
  have hle : ∀ σ : K →+* ℂ, Real.log ‖σ D.det‖ ≤ ∑ i ∈ Finset.range (n' + 1), Real.log (A i σ) := by
    intro σ
    rw [Finset.sum_range, ← Real.log_prod (fun i _ => (hA _ _).ne')]
    exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (hne σ).symm) (hDarch σ)
  rw [Finset.sum_comm]
  exact hlog.trans (Finset.sum_le_sum (fun σ _ => hle σ))
end GlobalTheory.CompanionTheory.Ar.FlagSlope
