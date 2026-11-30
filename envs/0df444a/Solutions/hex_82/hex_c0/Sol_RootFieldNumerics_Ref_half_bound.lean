-- Prove2me | solution 1 for RootFieldNumerics.Ref.half_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:40:34.267921+00:00
-- url     : https://prove2.me/submissions/b3f88d70-f54d-480b-932e-77b720231e6c

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_bf.hex_82.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioDivisorSupportEq
import Definitions.hex_67.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeNormMembership
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_d5.hex_a8.Def_Development_WeilBound_CoreStatements_FlagImmersions_DivCycleEqZeroOfNotMemZ
import Theorems.hex_1b.hex_09.Thm_RootFieldNumerics_Ref_divCycle_applyZ
import Theorems.hex_c6.hex_79.Thm_RootFieldNumerics_Ref_divCycle_eq_zero_of_not_memZ
import Theorems.hex_f2.hex_a7.Thm_RootFieldNumerics_Ref_divCycle_mulZ
import Theorems.hex_3d.hex_7e.Thm_RootFieldNumerics_Ref_pow_not_memZ
import Theorems.hex_46.hex_53.Thm_RootFieldNumerics_Ref_divCycle_powZ
import Theorems.hex_6a.hex_5c.Thm_RootFieldNumerics_Ref_homog_mono
import Theorems.hex_4a.hex_60.Thm_RootFieldNumerics_Ref_mono_not_mem
import Theorems.hex_21.hex_d5.Thm_RootFieldNumerics_Ref_div_le_of_integral
import Theorems.hex_21.hex_06.Thm_RootFieldNumerics_Ref_X_mem_iff
import Theorems.hex_ba.hex_32.Thm_RootFieldNumerics_Ref_C_not_mem
import Theorems.hex_08.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_ChartVal_isIntegral_of_forall_valuationSubring
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_2e.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_C_89f97e6cbb39
import Theorems.hex_0b.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_mul_3515ad386550
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_01.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_isMultiHomog_pow__916e4bca2469
import Theorems.hex_48.hex_75.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isMultiHomog_C_8aa21e557757
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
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
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
set_option linter.unusedSectionVars false
open ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
namespace RootFieldNumerics.Ref
theorem _root_.solution (y : (Σ k, ι k) → Ω) (hP : (mCoordIdeal y).IsPrime) (hH : IsHorizontal (mCoordIdeal y))
    {q m : ℕ} (hm : 0 < m) {f g : MRing ι} {df dg : K → ℕ} (hf : IsMultiHomog f df) (hg : IsMultiHomog g dg)
    (hfP : f ∉ mCoordIdeal y) (hgP : g ∉ mCoordIdeal y) {u : Ω} (hu : aeval y f = u * aeval y g)
    (hval : ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → ∀ W : ValuationSubring Ω, (∀ p, y p / y ⟨p.1, c p.1⟩ ∈ W) →
      (m : Ω) * (u * ∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k))) ^ q ∈ W) (W : Ideal (MRing ι)) :
    q * divCycle (mCoordIdeal y) g W ≤
      divCycle (mCoordIdeal y) (C (m : ℤ)) W + q * divCycle (mCoordIdeal y) f W := by
  classical
  by_cases h : W ∈ divSupp (mCoordIdeal y) g
  swap
  · rw [divCycle_applyZ _ _ g, if_neg h]
    simp
  have hWp := h.1.1.1
  have hVW : mCoordIdeal y ≤ W := le_sup_left.trans h.1.1.2
  choose c hcW using h.2
  have hcP : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ mCoordIdeal y := fun k hk => hcW k (hVW hk)
  have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k hk => hcP k ((X_mem_iff y _).2 hk)
  have hmP : (C (m : ℤ) : MRing ι) ∉ mCoordIdeal y := C_not_mem hH (by exact_mod_cast hm.ne')
  have hint : IsIntegral (chartRingZ y c) ((m : Ω) * (u * ∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k))) ^ q) := by
    refine GlobalTheory.CompanionTheory.Ar.ChartVal.isIntegral_of_forall_valuationSubring Subtype.val_injective _
      fun V hV => hval c hc V fun p => ?_
    exact hV ⟨_, Algebra.subset_adjoin ⟨p, rfl⟩⟩
  have m1 := mono_not_mem hP c hcP dg
  have m2 := mono_not_mem hP c hcP df
  have n1 : f * ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ dg k ∉ mCoordIdeal y := fun h => (hP.mem_or_mem h).elim hfP m1
  have n2 : g * ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ df k ∉ mCoordIdeal y := fun h => (hP.mem_or_mem h).elim hgP m2
  have n3 := pow_not_memZ hP n1 q
  have n4 := pow_not_memZ hP n2 q
  have n5 : C (m : ℤ) * (f * ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ dg k) ^ q ∉ mCoordIdeal y :=
    fun h => (hP.mem_or_mem h).elim hmP n3
  have key := div_le_of_integral y hP hWp c hcW hc (d := q • (df + dg))
    (a := C (m : ℤ) * (f * ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ dg k) ^ q)
    (b := (g * ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ df k) ^ q)
    (by
      have := LowerBoundFree.isMultiHomog_mul (LocalRep.isMultiHomog_C (ι := ι) (m : ℤ))
        (SectionOrderAtPoint.isMultiHomog_pow' (LowerBoundFree.isMultiHomog_mul hf (homog_mono c dg)) q)
      simpa using this)
    (by
      have := SectionOrderAtPoint.isMultiHomog_pow' (LowerBoundFree.isMultiHomog_mul hg (homog_mono c df)) q
      rwa [add_comm dg df] at this)
    n5 n4 (by
      have e : (∏ k, y ⟨k, c k⟩ ^ dg k) =
          (∏ k, y ⟨k, c k⟩ ^ (-((df k : ℤ) - dg k))) * ∏ k, y ⟨k, c k⟩ ^ df k := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hc k)]
        congr 1
        ring
      simp only [map_mul, map_pow, map_prod, aeval_X, hu, e, map_natCast]
      ring) hint
  rw [divCycle_mulZ hP hmP n3, divCycle_powZ hP n1, divCycle_powZ hP n2, divCycle_mulZ hP hfP m1,
    divCycle_mulZ hP hgP m2, divCycle_eq_zero_of_not_memZ (mono_not_mem hWp c hcW dg),
    divCycle_eq_zero_of_not_memZ (mono_not_mem hWp c hcW df)] at key
  simpa using key
end RootFieldNumerics.Ref
