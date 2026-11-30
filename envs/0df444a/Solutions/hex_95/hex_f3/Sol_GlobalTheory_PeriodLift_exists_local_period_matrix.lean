-- Prove2me | solution 1 for GlobalTheory.PeriodLift.exists_local_period_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:19:59.512626+00:00
-- url     : https://prove2.me/submissions/9e6c6932-805b-4cdf-a712-d082a305ca3b

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_0b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelForm
import Definitions.hex_3c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolUnifReparam
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Definitions.hex_b2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLocalPeriodMatrix
import Theorems.hex_bd.hex_30.Thm_GlobalTheory_PeriodLift_eq_zero_of_per_eq_zero
import Theorems.hex_41.hex_8b.Thm_GlobalTheory_PeriodLift_perLev_of_periods
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_aa.hex_69.Thm_GlobalTheory_HolTorsion_isHolTo_comp
import Theorems.hex_f2.hex_f1.Thm_GlobalTheory_HolTorsion_isHolTo_congr
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_0c.hex_31.Thm_GlobalTheory_KeyFam_per_add
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_52.hex_b2.Thm_GlobalTheory_LocLift_exists_linearEquiv_lift
import Theorems.hex_5a.hex_f8.Thm_GlobalTheory_LocLift_exists_periods
import Theorems.hex_ff.hex_2e.Thm_GlobalTheory_LocLift_hom_nsmul
import Theorems.hex_ce.hex_6f.Thm_GlobalTheory_LocLift_isHolTo_comp
import Theorems.hex_1a.hex_51.Thm_GlobalTheory_LocLift_isHolTo_comp_hom
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_LocLift_isHolTo_congr
import Theorems.hex_1e.hex_08.Thm_GlobalTheory_LocLift_isHolTo_mono
import Theorems.hex_af.hex_4c.Thm_GlobalTheory_LocLift_isUnit_natCast_of_over
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_21.hex_4c.Thm_GlobalTheory_PointUnif_IsExp_comp_equiv
import Theorems.hex_d6.hex_da.Thm_GlobalTheory_PointUnif_isExp_push
import Theorems.hex_9e.hex_ec.Thm_GlobalTheory_PointUnif_isHolTo_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_a3.hex_ca.Thm_GlobalTheory_RelExp_exists_relative_exp
import Theorems.hex_eb.hex_4c.Thm_GlobalTheory_RelExp_isHolTo_mono
import Theorems.hex_46.hex_ed.Thm_GlobalTheory_RiemannRel_differentiableOn_left_inverse
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2f.hex_df.Thm_GlobalTheory_ThetaFamily_differentiableOn_left_inverse
import Theorems.hex_95.hex_e3.Thm_GlobalTheory_ThetaPoint_exists_linearEquiv_lift
import Theorems.hex_25.hex_07.Thm_GlobalTheory_ThetaPoint_isHolTo_fibre
import Theorems.hex_59.hex_02.Thm_GlobalTheory_ThetaValueCont_exists_push_iff
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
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
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.PeriodLift
open GlobalTheory.LocLift GlobalTheory.ThetaValueCont Filter Topology
namespace GlobalTheory.PeriodLift
theorem _root_.solution : Out.Laws → ThetaUnifAV → ∀ (K : Type) [Field K] (σ : K →+* ℂ) (X : Scheme.{0}) (s : X ⟶ Sp K) (Q : Out.PolAV X) (g k m : ℕ) (l : (Fin g ⊕ Fin g → ℤ) → (𝟙_ (Over X) ⟶ Q.A)) (B : Set (Fin m → ℂ)) (y : (Fin m → ℂ) → (Sp ℂ ⟶ X)) (b₀ : Fin m → ℂ) (P₀ : Out.PolAV (Sp ℂ)) (φ₀ : P₀.A.left ⟶ Q.A.left) (τ₀ : Matrix (Fin g) (Fin g) ℂ) (lev₀ : (Fin g ⊕ Fin g → ℤ) → (𝟙_ (Over (Sp ℂ)) ⟶ P₀.A)), LocallyOfFiniteType s → 0 < k → (∀ a, l a ^ k = 1) → IsOpen B → b₀ ∈ B → (∀ b ∈ B, y b ≫ s = spMap σ) → IsHolTo B y → PolPB P₀ Q (y b₀) φ₀ → PerLev P₀ τ₀ k lev₀ → (∀ a, (lev₀ a).left ≫ φ₀ = y b₀ ≫ (l a).left) → ∃ (B' : Set (Fin m → ℂ)) (τ : (Fin m → ℂ) → Matrix (Fin g) (Fin g) ℂ), IsOpen B' ∧ b₀ ∈ B' ∧ B' ⊆ B ∧ τ b₀ = τ₀ ∧ (∀ i j, DifferentiableOn ℂ (fun b => τ b i j) B') ∧ ∀ b ∈ B', ∃ (P : Out.PolAV (Sp ℂ)) (φ : P.A.left ⟶ Q.A.left) (lev : (Fin g ⊕ Fin g → ℤ) → (𝟙_ (Over (Sp ℂ)) ⟶ P.A)), PolPB P Q (y b) φ ∧ PerLev P (τ b) k lev ∧ ∀ a, (lev a).left ≫ φ = y b ≫ (l a).left := by
  intro hL hT K _ σ X s Q g k m l B y b₀ P₀ φ₀ τ₀ lev₀ hft hk hl0 hB hb₀ hyσ hy ⟨hφ₀, hg₀, hL₀⟩
    ⟨hg, _, hp₀, u, hΛ, w₀, hlev₀⟩ hlev
  subst hg
  haveI : CharZero K := σ.charZero
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  haveI := Q.isAb.proper
  obtain ⟨Φ₀, hΦ₀, hΦW₀⟩ := exists_push_iff Q P₀ hφ₀ hL₀
  have he₀ : IsExp (y b₀) fun z => Φ₀ (u.ex z) := by
    obtain ⟨rig, hrig⟩ := P₀.rigid
    obtain ⟨u₀, -, -, -, -, -, h₁, h₂, -⟩ := hT P₀ rig hrig
    obtain ⟨F, hF⟩ := ThetaPoint.exists_linearEquiv_lift hL.mulN P₀ u₀ u.ex u.ex_add u.ex_onto
      (fun U f => by simpa using u.hol U f) ((Set.countable_range (per τ₀)).mono fun z hz => by
        obtain ⟨a, ha⟩ := (hΛ z).1 ((u.ker z).1 hz)
        exact ⟨a, ha.symm⟩)
    have := (PointUnif.isExp_push hφ₀ u₀ h₁ h₂ Φ₀ hΦ₀).comp_equiv F
    simp only [hF] at this
    exact this
  obtain ⟨B₁, e, r, hB₁, hb₁, hB₁B, he0, hr, hol, he, hl⟩ := RelExp.exists_relative_exp K σ X s Q.A P₀.g m B y b₀
    (fun z => Φ₀ (u.ex z)) hft Q.isAb (hg₀ ▸ Q.smoothDim) hB hb₀ hyσ hy he₀
  change HasLifts B₁ y e at hl
  change ∀ b ∈ B₁, IsExp (y b) (e b) ∧ _ at he
  have hy₁ := isHolTo_mono hy hB₁ hB₁B
  let p₀ : (Fin P₀.g ⊕ Fin P₀.g → ℤ) →+ (Fin P₀.g → ℂ) := AddMonoidHom.mk' (per τ₀) (per_add τ₀)
  have hrange : Set.range p₀ = u.Λ := Set.ext fun z => by
    rw [SetLike.mem_coe, hΛ]
    exact exists_congr fun a => eq_comm
  obtain ⟨P, hP₀, hP⟩ := exists_periods latContinuation hB₁ hb₁ hy₁ hr hol he hl p₀
    ((injective_iff_map_eq_zero p₀).2 fun a ha => eq_zero_of_per_eq_zero hp₀ ha) (hrange ▸ u.full) (fun z => by
      rw [he0]
      exact (map_eq_one_iff Φ₀ Φ₀.injective).trans ((u.ker z).trans (Set.ext_iff.1 hrange z).symm))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hP.and (hB₁.mem_nhds hb₁))
  set C := Metric.ball b₀ ε
  have hCo : IsOpen C := Metric.isOpen_ball
  have hCc : IsPreconnected C := (convex_ball b₀ ε).isPreconnected
  have hC₀ : b₀ ∈ C := Metric.mem_ball_self hε
  have hC₁ : C ⊆ B₁ := fun b hb => (hball b hb).2
  have hPd : ∀ x, DifferentiableOn ℂ (fun b => P b x) C := fun x b hb => ((hball b hb).1.1 x).differentiableWithinAt
  have hk1 : ∀ b ∈ C, ∀ x, e b (P b x) = 1 := fun b hb x => ((hball b hb).1.2.1 _).2 ⟨x, rfl⟩
  have htor : ∀ (k : ℕ) x, IsHolTo C (fun b => (e b ((k : ℂ)⁻¹ • P b x)).left) := fun k x =>
    isHolTo_comp (β := fun b => (b, (k : ℂ)⁻¹ • P b x)) hol hCo
      (differentiableOn_id.prodMk ((hPd x).fun_const_smul _)) fun b hb => ⟨hC₁ hb, trivial⟩
  have hpow : ∀ (k : ℕ), 0 < k → ∀ x, ∀ b ∈ C, e b ((k : ℂ)⁻¹ • P b x) ^ k = 1 := fun k hk x b hb => by
    rw [← hom_nsmul (he b (hC₁ hb)).1.1, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hk.ne'),
      hk1 b hb]
  have hwe : ∀ b ∈ C, ∀ (k : ℕ) (a a₂ : Fin P₀.g ⊕ Fin P₀.g → ℤ) (c : ℂˣ), 0 < k →
      (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (omegaStd a a₂ : ℂ) / k) →
      Out.WeilIs Q.A Q.L k (e b ((k : ℂ)⁻¹ • P b a)) (e b ((k : ℂ)⁻¹ • P b a₂)) (unitOn c) :=
    fun b hb k a a₂ c hk hc => (torsion_eq_and_weilIs_of_isHolTo hL X Q m k C y
      (fun b => e b ((k : ℂ)⁻¹ • P b a)) (fun b => e b ((k : ℂ)⁻¹ • P b a₂)) c b₀ hk
      (isUnit_natCast_of_over s hk) hCo hCc hC₀ (htor k a) (htor k a₂)
      fun b hb => ⟨hpow k hk a b hb, hpow k hk a₂ b hb⟩).2
        (by rw [hP₀, he0]; exact (hΦW₀ _ _ _ _).1 (w₀ k a a₂ c hk hc)) b hb
  have hleft : ∀ a b, (toUnit (Over.mk (y b)) ≫ l a).left = y b ≫ (l a).left := fun a b => by
    rw [Over.comp_left, Over.toUnit_left]; rfl
  have hsec : ∀ a, ∀ b ∈ C, toUnit _ ≫ l a = e b ((k : ℂ)⁻¹ • P b a) :=
    fun a => (torsion_eq_and_weilIs_of_isHolTo hL X Q m k C y (fun b => toUnit _ ≫ l a)
      (fun b => e b ((k : ℂ)⁻¹ • P b a)) 1 b₀ hk (isUnit_natCast_of_over s hk) hCo hCc hC₀
      (isHolTo_congr (isHolTo_comp_hom (isHolTo_mono hy₁ hCo hC₁) (l a).left) fun b _ => hleft a b) (htor k a)
      fun b hb => ⟨by rw [← MonObj.comp_pow, hl0, MonObj.comp_one], hpow k hk a b hb⟩).1 (by
        rw [hP₀, he0]
        refine Over.OverMorphism.ext ?_
        rw [hleft, ← hlev, hlev₀]
        exact (hΦ₀ _).symm)
  have fib : ∀ b ∈ C, IsUnit (Matrix.of fun i j => P b (Pi.single (.inr j) 1) i).det ∧
      ∃ (A : Out.PolAV (Sp ℂ)) (φ : A.A.left ⟶ Q.A.left)
        (lev : (Fin P₀.g ⊕ Fin P₀.g → ℤ) → (𝟙_ (Over (Sp ℂ)) ⟶ A.A)), PolPB A Q (y b) φ ∧
        PerLev A ((Matrix.of fun i j => P b (Pi.single (.inr j) 1) i)⁻¹ *
          Matrix.of fun i j => P b (Pi.single (.inl j) 1) i) k lev ∧
        ∀ a, (lev a).left ≫ φ = y b ≫ (l a).left := fun b hb => by
    obtain ⟨A, φ, hφ, hgA, hm, t, ht⟩ := hL.polBaseChange _ _ (y b) Q
    have hgp : IsGrpPullback A.A Q.A (y b) φ := ⟨hφ, fun T x y x₀ y₀ hx hy => by
      rw [(Over.OverMorphism.ext hx : x₀ = Out.toBase hφ.w x), (Over.OverMorphism.ext hy : y₀ = Out.toBase hφ.w y), ← hm]
      rfl⟩
    have hLA : LBIso A.L (Q.L.pull φ) := LBIso.symm ⟨t, ht⟩
    obtain ⟨Φ, hΦ, hΦW⟩ := exists_push_iff Q A hgp hLA
    have h₁ : ∀ z, (Φ.symm (e b z)).left ≫ φ = (e b z).left := fun z => by rw [← hΦ, Φ.apply_symm_apply]
    have hex := (he b (hC₁ hb)).1
    obtain ⟨q1, q2⟩ := perLev_of_periods hT hL.mulN A (hgA.trans hg₀.symm) k (fun z => Φ.symm (e b z))
      (fun z w => by rw [hex.1, map_mul]) (Φ.symm.surjective.comp hex.2.1)
      (ThetaPoint.isHolTo_fibre hφ _ (fun z => Over.w (Φ.symm (e b z))) (by simpa only [h₁] using hex.2.2.1)) (P b)
      (fun z => (map_eq_one_iff _ Φ.symm.injective).trans ((hball b hb).1.2.1 z)) (hball b hb).1.2.2.1
      (hball b hb).1.2.2.2.1 (hball b hb).1.2.2.2.2 fun n a a₂ c hn hc => by
        rw [hΦW, Φ.apply_symm_apply, Φ.apply_symm_apply]
        exact hwe b hb n a a₂ c hn hc
    exact ⟨q1, A, φ, _, ⟨hgp, hgA, hLA⟩, q2, fun a => by rw [h₁, ← hsec a b hb, hleft]⟩
  refine ⟨C, fun b => (Matrix.of fun i j => P b (Pi.single (.inr j) 1) i)⁻¹ *
    Matrix.of fun i j => P b (Pi.single (.inl j) 1) i, hCo, hC₀, hC₁.trans hB₁B, ?_, fun i j => ?_,
    fun b hb => (fib b hb).2⟩
  · have e1 : (Matrix.of fun i j => P b₀ (Pi.single (.inr j) 1) i) = 1 := by
      ext i j
      simp [hP₀, p₀, per, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply]
    beta_reduce
    rw [e1, inv_one, Matrix.one_mul]
    ext i j
    simp [hP₀, p₀, per, Matrix.mulVec, dotProduct, Pi.single_apply]
  · have dh : ∀ i j, DifferentiableOn ℂ (fun b => (Matrix.of fun i j => P b (Pi.single (.inr j) 1) i)⁻¹ i j) C :=
      ThetaFamily.differentiableOn_left_inverse (fun i k => differentiableOn_pi.1 (hPd _) i)
        fun b hb => Matrix.nonsing_inv_mul _ (fib b hb).1
    simp only [Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun l _ => (dh i l).fun_mul (differentiableOn_pi.1 (hPd _) l)
end GlobalTheory.PeriodLift
