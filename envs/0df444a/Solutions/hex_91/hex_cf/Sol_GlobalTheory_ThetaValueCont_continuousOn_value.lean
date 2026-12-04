-- Prove2me | solution 1 for GlobalTheory.ThetaValueCont.continuousOn_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:06:34.622807+00:00
-- url     : https://prove2.me/submissions/bdff59e7-c059-4004-b39b-051e7794bf1f

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Definitions.hex_66.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalOfWeil
import Definitions.hex_7b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRelativeExpOfParts
import Definitions.hex_42.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LatContMapContinuous
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Theorems.hex_48.hex_f4.Thm_GlobalTheory_ThetaValueCont_isHolTo_spMap
import Theorems.hex_ae.hex_10.Thm_GlobalTheory_ThetaValueCont_differentiableAt_tangent
import Theorems.hex_cc.hex_2d.Thm_GlobalTheory_ThetaValueCont_exists_exp_fibre
import Theorems.hex_ac.hex_2f.Thm_GlobalTheory_ThetaValueCont_continuousAt_frame_constant
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_aa.hex_69.Thm_GlobalTheory_HolTorsion_isHolTo_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_5a.hex_f8.Thm_GlobalTheory_LocLift_exists_periods
import Theorems.hex_ff.hex_2e.Thm_GlobalTheory_LocLift_hom_nsmul
import Theorems.hex_b9.hex_6e.Thm_GlobalTheory_LocLift_hom_zero
import Theorems.hex_ce.hex_6f.Thm_GlobalTheory_LocLift_isHolTo_comp
import Theorems.hex_1e.hex_08.Thm_GlobalTheory_LocLift_isHolTo_mono
import Theorems.hex_af.hex_4c.Thm_GlobalTheory_LocLift_isUnit_natCast_of_over
import Theorems.hex_74.hex_ba.Thm_GlobalTheory_LocLift_one_left
import Theorems.hex_9f.hex_ab.Thm_GlobalTheory_NormalUnique_thetaFrame_value_unique
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_9e.hex_ec.Thm_GlobalTheory_PointUnif_isHolTo_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_a3.hex_ca.Thm_GlobalTheory_RelExp_exists_relative_exp
import Theorems.hex_eb.hex_4c.Thm_GlobalTheory_RelExp_isHolTo_mono
import Theorems.hex_46.hex_ed.Thm_GlobalTheory_RiemannRel_differentiableOn_left_inverse
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2f.hex_df.Thm_GlobalTheory_ThetaFamily_differentiableOn_left_inverse
import Theorems.hex_1e.hex_10.Thm_GlobalTheory_ThetaValueCont_exists_normal_fibre
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_1d.hex_62.Thm_GlobalTheory_latContinuation
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_c9.hex_23.Thm_GlobalTheory_torsion_eq_and_weilIs_of_isHolTo
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.ThetaValueCont
open GlobalTheory.LocLift GlobalTheory.TangentOrigin
namespace GlobalTheory.ThetaValueCont
theorem _root_.solution : Out.Laws → ThetaUnifAV → Key.Chi.InversionStatement → ∀ (S : Type) [CommRing S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] (y : KeyIn S) (m : ℕ) (B : Set (Fin m → ℂ)) (s : (Fin m → ℂ) → (S →ₐ[ℂ] ℂ)) (t : (Fin m → ℂ) → ℂ), IsOpen B → (∀ a : S, DifferentiableOn ℂ (fun p => s p a) B) → (∀ p ∈ B, ∃ x : KeyIn ℂ, KeyPB x y (s p).toRingHom ∧ (∃ (τ M : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (a b : Fin x.P.g → ℂ) (c : ℂ), charHalf _ a b ∧ c ≠ 0 ∧ NormalAt x τ M a b c ∧ t p = M.det ^ 4 / c ^ 8)) → ContinuousOn t B := by
  intro hL hT hI S _ _ _ y m B s t hB hs ht b₀ hb₀
  choose x hx hv using ht
  let ev : (Fin m → ℂ) → (S →+* ℂ) := fun b => (s b).toRingHom
  let pt : (Fin m → ℂ) → (Sp ℂ ⟶ Sp S) := fun b => spMap (ev b)
  have hy : IsHolTo B pt := isHolTo_spMap hB ev hs
  obtain ⟨e₀, Λ, EF, bs, he₀, hbs, hfull, k₀, w₀⟩ := exists_exp_fibre hT y _ _ (hx b₀ hb₀)
  have hft : LocallyOfFiniteType (spMap (algebraMap ℂ S)) :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℂ S
  have := y.P.isAb.proper
  obtain ⟨B₁, e, r, hB₁, hb₁, hB₁B, rfl, hr, hol, he, hl⟩ := RelExp.exists_relative_exp ℂ (RingHom.id ℂ) (Sp S)
    (spMap (algebraMap ℂ S)) y.P.A y.P.g m B pt b₀ e₀ hft y.P.isAb y.P.smoothDim hB hb₀ (fun b _ => by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext fun a => (s b).commutes a) hy he₀
  change HasLifts B₁ pt e at hl
  change ∀ b ∈ B₁, IsExp (pt b) (e b) ∧ _ at he
  have := Module.Free.of_basis bs
  have := Module.Finite.of_basis bs
  obtain ⟨P, hP₀, hP⟩ := exists_periods latContinuation hB₁ hb₁ (isHolTo_mono hy hB₁ hB₁B) hr hol he hl
    Λ.subtype.toAddMonoidHom Subtype.val_injective
    (by rw [← hfull]; congr 1; exact Subtype.range_val) (fun z => (k₀ z).trans
      ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨l, h⟩ => h ▸ l.2⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hP.and (hB₁.mem_nhds hb₁))
  set C := Metric.ball b₀ ε
  have hCo : IsOpen C := Metric.isOpen_ball
  have hCc : IsPreconnected C := (convex_ball b₀ ε).isPreconnected
  have hC₀ : b₀ ∈ C := Metric.mem_ball_self hε
  have hCn := hCo.mem_nhds hC₀
  have hC₁ : C ⊆ B₁ := fun b hb => (hball b hb).2
  have hCB : C ⊆ B := hC₁.trans hB₁B
  have hPd : ∀ x, DifferentiableOn ℂ (fun b => P b x) C := fun x b hb => ((hball b hb).1.1 x).differentiableWithinAt
  have hk1 : ∀ b ∈ C, ∀ x, e b (P b x) = 1 := fun b hb x => ((hball b hb).1.2.1 _).2 ⟨x, rfl⟩
  have htor : ∀ (k : ℕ) x, IsHolTo C (fun b => (e b ((k : ℂ)⁻¹ • P b x)).left) := fun k x =>
    isHolTo_comp (β := fun b => (b, (k : ℂ)⁻¹ • P b x)) hol hCo
      (differentiableOn_id.prodMk ((hPd x).fun_const_smul _)) fun b hb => ⟨hC₁ hb, trivial⟩
  have hpow : ∀ (k : ℕ), 0 < k → ∀ x, ∀ b ∈ C, e b ((k : ℂ)⁻¹ • P b x) ^ k = 1 := fun k hk x b hb => by
    rw [← hom_nsmul (he b (hC₁ hb)).1.1, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hk.ne'),
      hk1 b hb]
  have hwe : ∀ b ∈ C, ∀ (k : ℕ) (a a₂ : Λ) (c : ℂˣ), 0 < k →
      (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (EF a a₂ : ℂ) / k) →
      Out.WeilIs y.P.A y.P.L k (e b ((k : ℂ)⁻¹ • P b a)) (e b ((k : ℂ)⁻¹ • P b a₂)) (unitOn c) :=
    fun b hb k a a₂ c hk hc => (torsion_eq_and_weilIs_of_isHolTo hL (Sp S) y.P m k C pt
      (fun b => e b ((k : ℂ)⁻¹ • P b a)) (fun b => e b ((k : ℂ)⁻¹ • P b a₂)) c b₀ hk
      (isUnit_natCast_of_over (spMap (algebraMap ℂ S)) hk) hCo hCc hC₀ (htor k a) (htor k a₂)
      fun b hb => ⟨hpow k hk a b hb, hpow k hk a₂ b hb⟩).2 (by rw [hP₀]; exact w₀ k a a₂ c hk hc) b hb
  have fib := fun b (hb : b ∈ C) => exists_normal_fibre hT hL.mulN y (ev b) _ (hx b (hCB hb)) (e b)
    (he b (hC₁ hb)).1.1 (he b (hC₁ hb)).1.2.1 (he b (hC₁ hb)).1.2.2.1 EF bs hbs (P b) (hball b hb).1.2.1 (hwe b hb)
  choose! h τ κ c W f₁ f₂ f₃ f₄ f₅ f₆ f₇ using fib
  have ht : ∀ b ∈ C, t b = (Matrix.of fun i => (2 * Real.pi * Complex.I : ℂ) • h b *ᵥ W b i).det ^ 4 / c b ^ 8 :=
    fun b hb => _root_.GlobalTheory.NormalUnique.thetaFrame_value_unique hT hI _ _ _ (hv b (hCB hb)) (f₇ b hb)
  have hinv : ∀ b ∈ C, h b * Matrix.of (fun i k => P b (bs (.inl k)) i) = 1 := fun b hb => by
    ext i k
    have := congrFun ((f₂ b hb).2 k).1 i
    rw [Matrix.one_apply, ← Pi.single_apply k (1 : ℂ) i, ← this]
    rfl
  have dh : ∀ i j, DifferentiableOn ℂ (fun b => h b i j) C :=
    ThetaFamily.differentiableOn_left_inverse (fun i k => differentiableOn_pi.1 (hPd _) i) hinv
  have holC := isHolTo_mono hol (hCo.prod isOpen_univ) (Set.prod_mono hC₁ le_rfl)
  have cc : ContinuousAt c b₀ := continuousAt_frame_constant y.P.isLB y.rig y.th hCo hC₀ (isHolTo_mono hy hCo hCB)
    (e := fun b z => (e b z).left) ((congrArg (·.left) (hom_zero (he b₀ hb₁).1.1)).trans (one_left _)) holC
    (p := fun k b => P b (bs (.inl k))) (q := fun k b => P b (bs (.inr k))) (fun k => hPd _) (fun k => hPd _)
    (f₁ b₀ hC₀) f₂ f₃ f₅
  have cW : ∀ i, ContinuousAt (fun b => W b i) b₀ := fun i =>
    (differentiableAt_tangent hCn ev (fun a => (hs a).differentiableAt (hB.mem_nhds hb₀)) holC (he b₀ hb₁).1
      (y.v i).left fun b hb => f₆ b hb i).continuousAt
  have cM : ContinuousAt (fun b => Matrix.of fun i => (2 * Real.pi * Complex.I : ℂ) • h b *ᵥ W b i) b₀ := by
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact continuousAt_const.mul (tendsto_finset_sum _ fun l _ =>
      ((dh j l).differentiableAt hCn).continuousAt.mul (continuousAt_pi.1 (cW i) l))
  refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem hCn ht).symm)
  exact ((continuous_id.matrix_det.continuousAt.comp cM).pow 4).div (cc.pow 8) (pow_ne_zero _ (f₄ b₀ hC₀))
end GlobalTheory.ThetaValueCont
