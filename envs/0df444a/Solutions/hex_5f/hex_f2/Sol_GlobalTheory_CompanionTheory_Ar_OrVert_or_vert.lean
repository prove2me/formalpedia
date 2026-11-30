-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.OrVert.or_vert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:15:19.512244+00:00
-- url     : https://prove2.me/submissions/f1ad597c-5d64-4f6e-98f2-928b10c4de4d

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_c9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DomBy
import Definitions.hex_aa.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationRingCentreInChartStatement
import Definitions.hex_ea.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareGenericStatement
import Definitions.hex_c7.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareFlagStatement
import Definitions.hex_67.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeEigenProjectorExistsStatement
import Definitions.hex_fa.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagCoefficientRatioIntegralStatement
import Definitions.hex_65.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSpanProjectionBoundStatement
import Definitions.hex_19.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesFlagDegreeStatement
import Definitions.hex_a6.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeNormMembershipStatement
import Definitions.hex_4a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogDenominatorBoundPrimesStatement
import Definitions.hex_e0.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapComp
import Theorems.hex_3c.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_OrVert_core
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_3d.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_core
import Theorems.hex_ab.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_charZero_of_hodgeCpt
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_7c.hex_fb.Thm_GlobalTheory_T_chart_lattice_norm_membership
import Theorems.hex_b2.hex_79.Thm_GlobalTheory_T_log_denominator_bound_primes
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_5b.hex_90.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_prod_neg__6e7b87155bed
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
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
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert
open Top HodgeCpt
namespace GlobalTheory.CompanionTheory.Ar.OrVert
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))) (Fx : FixedData Y Sys) (R : Top.RootModel (CMType H) (D.p + D.q)) (o₀ : RootOrigin Y ∅ R Fx), ∃ C₀ : ℝ, ∀ (S : Finset ℕ) (M : Top.RootModel (CMType H) (D.p + D.q)) (o : RootOrigin Y S M Fx) (i : R.Ω →+* M.Ω), i.comp o₀.g = o.g → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr E → p ∈ S) → (∀ p ∈ S, ∃ κ, HT.IsCp p κ ∧ HT.Sandwich o.𝔐 p κ) → ∀ r, Ht.VertBound (Ht.joinOf M R i) (Ht.joinDeg M R (some r)) (i (o₀.e r) / o.e r) (C₀ + ∑ p ∈ S, ((if p = 2 then 2 else 1 / ((p : ℝ) - 1)) + 2 * padicValInt p (discr E)) * Real.log p) := by
  intro E _ _ _ H D l Xo c Y Sys Fx R o₀
  obtain ⟨m₀, hm₀, hcore⟩ := core E H D l Xo c Y Sys Fx R o₀
  refine ⟨Real.log m₀, ?_⟩
  intro S M o i hi _ hS r
  have hprime : ∀ p ∈ S, p.Prime := o.𝔐.S_prime
  haveI : CharZero M.Ω := Sandwich.charZero_of_hodgeCpt o.𝔐
  have he₀ : o₀.e r ≠ 0 := (o₀.lines r).1
  have he : o.e r ≠ 0 := (o.lines r).1
  have hu : i (o₀.e r) / o.e r ≠ 0 := div_ne_zero ((map_ne_zero i).2 he₀) he
  obtain ⟨q, m, hq, hm, hlog, hnum⟩ := GlobalTheory.T.log_denominator_bound_primes S m₀ hprime hm₀
  have hP : ∀ cc : (k : M.K ⊕ R.K) → Cmp.joinIdx M.ι R.ι k,
      ∏ k, Ht.joinOf M R i ⟨k, cc k⟩ ^ (Ht.joinDeg M R (some r) k) =
        (∏ k, M.y ⟨k, cc (Sum.inl k)⟩ ^ M.xdeg r k) * (i (∏ k, R.y ⟨k, cc (Sum.inr k)⟩ ^ R.xdeg r k))⁻¹ := by
    intro cc
    rw [Fintype.prod_sum_type, map_prod, ← Finset.prod_inv_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      show M.y ⟨k, cc (Sum.inl k)⟩ ^ ((M.x 1 r).a k) = _
      rw [M.x_deg]
    · refine Finset.prod_congr rfl fun k _ => ?_
      show i (R.y ⟨k, cc (Sum.inr k)⟩) ^ (-((R.x 1 r).a k)) = _
      rw [R.x_deg, map_zpow₀, zpow_neg]
  have prod_neg' : ∀ cc : (k : M.K ⊕ R.K) → Cmp.joinIdx M.ι R.ι k,
      ∏ k, Ht.joinOf M R i ⟨k, cc k⟩ ^ (-(Ht.joinDeg M R (some r) k)) =
        (∏ k, Ht.joinOf M R i ⟨k, cc k⟩ ^ (Ht.joinDeg M R (some r) k))⁻¹ := by
    intro cc
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun k _ => zpow_neg _ _
  have prod_neg'' : ∀ cc : (k : M.K ⊕ R.K) → Cmp.joinIdx M.ι R.ι k,
      ∏ k, Ht.joinOf M R i ⟨k, cc k⟩ ^ (-((-Ht.joinDeg M R (some r)) k)) =
        ∏ k, Ht.joinOf M R i ⟨k, cc k⟩ ^ (Ht.joinDeg M R (some r) k) := by
    intro cc
    exact Finset.prod_congr rfl fun k _ => by simp
  have hchart : ∀ (cc : (k : M.K ⊕ R.K) → Cmp.joinIdx M.ι R.ι k), (∀ k, Ht.joinOf M R i ⟨k, cc k⟩ ≠ 0) →
      ∀ W : ValuationSubring M.Ω, (∀ p, Ht.joinOf M R i p / Ht.joinOf M R i ⟨p.1, cc p.1⟩ ∈ W) →
      ∃ κ : M.Ω, (κ = 1 ∨ ∃ p ∈ S, HT.IsCp p κ) ∧
        ((m₀ : M.Ω) * κ) * ((i (o₀.e r) / o.e r) * ∏ k, Ht.joinOf M R i ⟨k, cc k⟩ ^ (-(Ht.joinDeg M R (some r) k))) ∈ W ∧
        ((m₀ : M.Ω) * κ) * ((i (o₀.e r) / o.e r)⁻¹ * ∏ k, Ht.joinOf M R i ⟨k, cc k⟩ ^ (-((-Ht.joinDeg M R (some r)) k))) ∈ W := by
    intro cc hne W hW
    have h1 : ∀ k, M.y ⟨k, cc (Sum.inl k)⟩ ≠ 0 := fun k => hne (Sum.inl k)
    have h2 : ∀ k, R.y ⟨k, cc (Sum.inr k)⟩ ≠ 0 := fun k => (map_ne_zero i).1 (hne (Sum.inr k))
    have h3 : ∀ k j, M.y ⟨k, j⟩ / M.y ⟨k, cc (Sum.inl k)⟩ ∈ W := fun k j => hW ⟨Sum.inl k, j⟩
    have h4 : ∀ k j, i (R.y ⟨k, j⟩ / R.y ⟨k, cc (Sum.inr k)⟩) ∈ W := fun k j => by
      rw [map_div₀]
      exact hW ⟨Sum.inr k, j⟩
    obtain ⟨κ, hκ, a1, a2⟩ := hcore S M o i hi hS r (fun k => cc (Sum.inl k)) (fun k => cc (Sum.inr k)) W h1 h2 h3 h4
    refine ⟨κ, hκ, ?_, ?_⟩
    · rw [prod_neg', hP cc]
      convert a1 using 2
      rw [map_mul]
      have n1 : (∏ k, M.y ⟨k, cc (Sum.inl k)⟩ ^ M.xdeg r k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (h1 k)
      have n2 : i (∏ k, R.y ⟨k, cc (Sum.inr k)⟩ ^ R.xdeg r k) ≠ 0 :=
        (map_ne_zero i).2 (Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (h2 k))
      have n3 : i (o₀.e r) ≠ 0 := (map_ne_zero i).2 he₀
      field_simp
    · rw [prod_neg'', hP cc]
      convert a2 using 2
      rw [map_mul]
      have n1 : (∏ k, M.y ⟨k, cc (Sum.inl k)⟩ ^ M.xdeg r k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (h1 k)
      have n2 : i (∏ k, R.y ⟨k, cc (Sum.inr k)⟩ ^ R.xdeg r k) ≠ 0 :=
        (map_ne_zero i).2 (Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (h2 k))
      have n3 : i (o₀.e r) ≠ 0 := (map_ne_zero i).2 he₀
      field_simp
  refine ⟨hu, q, m, hq, hm, hlog.trans ?_, ?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
    refine add_le_add_right (Finset.sum_le_sum fun p hp => ?_) _
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hv : (0 : ℝ) ≤ 2 * padicValInt p (discr E) := by positivity
    nlinarith [mul_nonneg hv hl]
  · refine GlobalTheory.T.chart_lattice_norm_membership _ _ _ _ _ _ _ _ fun cc hne W hW => ?_
    obtain ⟨κ, hκ, a1, -⟩ := hchart cc hne W hW
    exact hnum M.Ω W κ hκ _ a1
  · refine GlobalTheory.T.chart_lattice_norm_membership _ _ _ _ _ _ _ _ fun cc hne W hW => ?_
    obtain ⟨κ, hκ, -, a2⟩ := hchart cc hne W hW
    exact hnum M.Ω W κ hκ _ a2
end GlobalTheory.CompanionTheory.Ar.OrVert
