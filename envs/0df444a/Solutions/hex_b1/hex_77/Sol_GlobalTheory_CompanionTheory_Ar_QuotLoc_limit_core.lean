-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.QuotLoc.limit_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:36:16.004369+00:00
-- url     : https://prove2.me/submissions/4b96bc45-bfa9-483d-9e4c-cda0c8415caa

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_2e.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodSetClosedStatement
import Definitions.hex_15.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodHolomorphicContinuationStatement
import Definitions.hex_0c.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionSectionEqOfConnectedStatement
import Definitions.hex_e5.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeDiscreteFreeStatement
import Definitions.hex_38.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExpLogCoverBound
import Theorems.hex_ab.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_QuotLoc_ex_inv_smul_pow
import Theorems.hex_06.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_QuotLoc_hol_ex_comp
import Theorems.hex_03.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_QuotLoc_period_of_tendsto
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_b5.hex_06.Thm_GlobalTheory_T_period_holomorphic_continuation
import Theorems.hex_48.hex_88.Thm_GlobalTheory_T_torsion_section_eq_of_connected
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d1.hex_c1.Thm_GlobalTheory_UU_existsUnique_cubWeil
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotLoc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.Flat Metric
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.QuotLoc
theorem _root_.solution {R : Type} [CommRing R] (t : SAB H (Sp R)) {g n : ℕ} {M : LieModel t.G (𝟙 (Sp R)) (Fin g → R)}
    {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)} (e : FamExp t.G M B ψ) (hhol : IsHolPts B ψ)
    {b₀ : Fin n → ℂ} (hb₀ : b₀ ∈ B) {bs : ℕ → Fin n → ℂ} (hbs : Tendsto bs atTop (𝓝 b₀))
    {Λ : Type} [AddCommGroup Λ] (Ef : Λ → Λ → ℤ) (P : ℕ → Λ →+ (Fin g → ℂ))
    (hlink : ∀ m, (∀ p, p ∈ e.per (bs m) ↔ ∃ x, P m x = p) ∧ ∀ (N : ℕ) (ζ : ℂˣ) (x x' : Λ), 0 < N →
      GlobalTheory.UU.CubWeil t.cub N (e.ex (bs m) ((N : ℂ)⁻¹ • P m x)) (e.ex (bs m) ((N : ℂ)⁻¹ • P m x')) (unitOn ζ) →
      (ζ : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * ((Ef x x' : ℤ) : ℂ) / N))
    (W : Submodule ℤ Λ) (per : W →+ (Fin g → ℂ))
    (hper : ∀ x : W, Tendsto (fun m => P m x) atTop (𝓝 (per x)))
    (h4 : ∀ (x : ℕ → Λ) (p : Fin g → ℂ), Tendsto (fun m => P m (x m)) atTop (𝓝 p) →
      ∃ x₀ : W, p = per x₀ ∧ ∀ᶠ m in atTop, x m = x₀) :
    (∀ x : W, per x ∈ e.per b₀) ∧ (∀ p ∈ e.per b₀, ∃ x : W, per x = p) ∧
      ∀ (N : ℕ) (ζ : ℂˣ) (x x' : W), 0 < N →
        (ζ : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * ((Ef x x' : ℤ) : ℂ) / N) →
        GlobalTheory.UU.CubWeil t.cub N (e.ex b₀ ((N : ℂ)⁻¹ • per x)) (e.ex b₀ ((N : ℂ)⁻¹ • per x')) (unitOn ζ) := by
  have hsep : IsSeparated t.G.hom := t.semi.separated
  have hP : ∀ m x, P m x ∈ e.per (bs m) := fun m x => ((hlink m).1 _).2 ⟨x, rfl⟩
  have spread : ∀ p ∈ e.per b₀, ∃ (ε : ℝ) (s : (Fin n → ℂ) → (Fin g → ℂ)) (y : ℕ → Λ), 0 < ε ∧ ball b₀ ε ⊆ B ∧
      DifferentiableOn ℂ s (ball b₀ ε) ∧ s b₀ = p ∧ (∀ b ∈ ball b₀ ε, s b ∈ e.per b) ∧
      (∀ m, bs m ∈ ball b₀ ε → P m (y m) = s (bs m)) ∧ Tendsto (fun m => P m (y m)) atTop (𝓝 p) := by
    intro p hp
    obtain ⟨ε, s, hε, hsub, hsd, hs₀, hsper⟩ := GlobalTheory.T.period_holomorphic_continuation R t.G g n M B ψ e hhol.1 b₀ hb₀ p hp
    have hy : ∀ m, ∃ y : Λ, bs m ∈ ball b₀ ε → P m y = s (bs m) := by
      intro m
      by_cases hm : bs m ∈ ball b₀ ε
      · obtain ⟨y, hy⟩ := ((hlink m).1 _).1 (hsper _ hm)
        exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun h => absurd h hm⟩
    choose y hy using hy
    refine ⟨ε, s, y, hε, hsub, hsd, hs₀, hsper, hy, ?_⟩
    have hc : ContinuousAt s b₀ := hsd.continuousOn.continuousAt (ball_mem_nhds b₀ hε)
    have ht : Tendsto (fun m => s (bs m)) atTop (𝓝 p) := by
      have := hc.tendsto.comp hbs
      rwa [hs₀] at this
    refine ht.congr' ?_
    filter_upwards [hbs (ball_mem_nhds b₀ hε)] with m hm
    exact (hy m hm).symm
  have hinj : ∀ x : W, per x = 0 → x = 0 := by
    intro x hx
    classical
    let y : ℕ → Λ := fun m => if Even m then (x : Λ) else 0
    have hy : Tendsto (fun m => P m (y m)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m => P m x) atTop (𝓝 0) := by
        have := hper x
        rwa [hx] at this
      refine squeeze_zero_norm (fun m => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h0)
      by_cases hm : Even m
      · simp [y, hm]
      · simp [y, hm]
    obtain ⟨x₀, -, hev⟩ := h4 y 0 hy
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    have h1 : (x : Λ) = x₀ := by
      have := hK (2 * K) (by omega)
      simpa [y] using this
    have h2 : (0 : Λ) = x₀ := by
      have := hK (2 * K + 1) (by omega)
      have hodd : ¬ Even (2 * K + 1) := by
        rw [Nat.not_even_iff_odd]
        exact ⟨K, rfl⟩
      simpa [y, hodd] using this
    exact Subtype.ext (h1.trans h2.symm)
  have hval : ∀ (x : W) (y : ℕ → Λ), Tendsto (fun m => P m (y m)) atTop (𝓝 (per x)) →
      ∀ᶠ m in atTop, y m = x := by
    intro x y hy
    obtain ⟨x₀, hp, hev⟩ := h4 y (per x) hy
    have h0 : x - x₀ = 0 := hinj _ (by rw [map_sub, hp, sub_self])
    have hxx : x = x₀ := sub_eq_zero.mp h0
    filter_upwards [hev] with m hm
    rw [hm, hxx]
  refine ⟨fun x => period_of_tendsto e hsep hhol hb₀ hbs (hper x) (fun m => hP m x), ?_, ?_⟩
  · intro p hp
    obtain ⟨ε, s, y, -, -, -, -, -, -, ht⟩ := spread p hp
    obtain ⟨x₀, h, -⟩ := h4 y p ht
    exact ⟨x₀, h.symm⟩
  · intro N ζ x x' hN hζ
    have hpx := period_of_tendsto e hsep hhol hb₀ hbs (hper x) (fun m => hP m x)
    have hpx' := period_of_tendsto e hsep hhol hb₀ hbs (hper x') (fun m => hP m x')
    obtain ⟨ε, s, y, hε, hsub, hsd, hs₀, hsper, hy, ht⟩ := spread _ hpx
    obtain ⟨ε', s', y', hε', hsub', hsd', hs₀', hsper', hy', ht'⟩ := spread _ hpx'
    have hδ : 0 < min ε ε' := lt_min hε hε'
    have hl : ball b₀ (min ε ε') ⊆ ball b₀ ε := ball_subset_ball (min_le_left _ _)
    have hr : ball b₀ (min ε ε') ⊆ ball b₀ ε' := ball_subset_ball (min_le_right _ _)
    let X : ∀ b, Over.mk (spMap (ψ b)) ⟶ t.G := fun b => e.ex b ((N : ℂ)⁻¹ • s b)
    let X' : ∀ b, Over.mk (spMap (ψ b)) ⟶ t.G := fun b => e.ex b ((N : ℂ)⁻¹ • s' b)
    have hX : IsHolTo (ball b₀ (min ε ε')) (fun b => (X b).left) :=
      hol_ex_comp e isOpen_ball (hl.trans hsub) (s := fun b => (N : ℂ)⁻¹ • s b) ((hsd.mono hl).const_smul ((N : ℂ)⁻¹))
    have hX' : IsHolTo (ball b₀ (min ε ε')) (fun b => (X' b).left) :=
      hol_ex_comp e isOpen_ball (hl.trans hsub) (s := fun b => (N : ℂ)⁻¹ • s' b) ((hsd'.mono hr).const_smul ((N : ℂ)⁻¹))
    have htors : ∀ b ∈ ball b₀ (min ε ε'), X b ^ N = 1 ∧ X' b ^ N = 1 ∧
        (X b).left ≫ t.G.hom = (X' b).left ≫ t.G.hom := fun b hb =>
      ⟨ex_inv_smul_pow e (hsub (hl hb)) (hsper b (hl hb)) hN,
        ex_inv_smul_pow e (hsub (hl hb)) (hsper' b (hr hb)) hN, (Over.w (X b)).trans (Over.w (X' b)).symm⟩
    have hb₀' : b₀ ∈ ball b₀ (min ε ε') := mem_ball_self hδ
    obtain ⟨u, hu, -⟩ := GlobalTheory.UU.existsUnique_cubWeil t.cub (htors b₀ hb₀').1 (htors b₀ hb₀').2.1
    obtain ⟨ζ₁, rfl⟩ : ∃ z : ℂˣ, unitOn z = u :=
      ⟨Units.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.toMonoidHom u, Units.ext (by simp [unitOn])⟩
    have hconst := GlobalTheory.T.torsion_section_eq_of_connected (Sp R) t.G t.PP t.cub n N (ball b₀ (min ε ε')) (fun b => spMap (ψ b)) X X' ζ₁ b₀ hN
      isOpen_ball (convex_ball _ _).isPreconnected hb₀' hX hX' htors hu
    have hbm : ∀ᶠ m in atTop, bs m ∈ ball b₀ (min ε ε') := hbs (ball_mem_nhds b₀ hδ)
    obtain ⟨m, hm, hym, hym'⟩ := (hbm.and ((hval x y ht).and (hval x' y' ht'))).exists
    have hm1 := hconst (bs m) hm
    have e1 : s (bs m) = P m x := by rw [← hy m (hl hm), hym]
    have e2 : s' (bs m) = P m x' := by rw [← hy' m (hr hm), hym']
    have hc : GlobalTheory.UU.CubWeil t.cub N (e.ex (bs m) ((N : ℂ)⁻¹ • P m x)) (e.ex (bs m) ((N : ℂ)⁻¹ • P m x'))
        (unitOn ζ₁) := by
      rw [← e1, ← e2]
      exact hm1
    have hζ₁ : ζ₁ = ζ := Units.ext (((hlink m).2 N ζ₁ x x' hN hc).trans hζ.symm)
    rw [← hζ₁, ← hs₀, ← hs₀']
    exact hu
end GlobalTheory.CompanionTheory.Ar.QuotLoc
