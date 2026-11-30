-- Prove2me | solution 1 for GlobalTheory.SmallJets.small_characters_span_jets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:32:49.292927+00:00
-- url     : https://prove2.me/submissions/a5b37029-fade-4ed1-887b-506bb7b591cb

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_82.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_UnivChartLoc
import Definitions.hex_b6.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCombinationStrictMinMod
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFamilyOfStrictMin
import Definitions.hex_de.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MemBasicOpenOfIsUnit
import Definitions.hex_17.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KerJetAugEqSpanTorusUnionQuotient
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallCharactersSpanJets
import Theorems.hex_15.hex_64.Thm_GlobalTheory_SmallJets_isLocalRing_of_aug
import Theorems.hex_3f.hex_ea.Thm_GlobalTheory_SmallJets_finite_jet
import Theorems.hex_39.hex_51.Thm_GlobalTheory_SmallJets_eq_top_of_jetCoeff
import Theorems.hex_ca.hex_97.Thm_GlobalTheory_SmallJets_sval_pull_of_ratio
import Theorems.hex_da.hex_07.Thm_GlobalTheory_SmallJets_exists_val_local
import Theorems.hex_1c.hex_e8.Thm_GlobalTheory_SmallJets_bijective_germOf
import Theorems.hex_24.hex_20.Thm_GlobalTheory_SmallJets_cst_spMap
import Theorems.hex_ce.hex_4d.Thm_GlobalTheory_SmallJets_torus_jets
import Theorems.hex_35.hex_98.Thm_GlobalTheory_SmallJets_expansion_single
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_IntegralJets_exists_ratio
import Theorems.hex_94.hex_0f.Thm_GlobalTheory_IntegralJets_integral_jets
import Theorems.hex_c1.hex_3d.Thm_GlobalTheory_NotLeSqSup_main
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_c5.hex_73.Thm_GlobalTheory_integralFamily_of_strictMin
import Theorems.hex_b1.hex_d2.Thm_GlobalTheory_small_combination_strict_min_mod
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_e3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_univChartLoc
import Theorems.hex_17.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_pos
import Theorems.hex_cd.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_two_Q_eq
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SmallJets
open Chart ChartBaseChange
namespace GlobalTheory.SmallJets
theorem _root_.solution : Laws → TwistBCSpanStatement → ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V), Irreducible ϖ → ∀ (D : DegData V (maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G] (U : Unif (maximalIdeal V) D A G) (Q : D.toPre.X → ℤ), QForm.IsQ D.toPre ϖ Q → ∀ (r : ℕ) (b : Module.Basis (Fin r) ℤ D.toPre.X) (Cc M₀ : ℝ), 0 ≤ Cc → 0 ≤ M₀ → (∀ j, (Q (b j) : ℝ) ≤ Cc) → (∀ j z, |(QForm.bOf D.toPre Q (b j) z : ℝ)| ≤ M₀ * Q z) → ∀ q n : ℕ, 4 * n + 4 ≤ q → (n : ℝ) * M₀ < q → ∀ (d : ℕ) (x : ∀ m : ℕ, Chart.sp (R₀ := V) (Chart.JetR V (Fin d) m) ⟶ G), Chart.IsUnivChart G d x → ∀ τ : LB.Gen (LB.LinComb U.LG.L (K := Fin 1) (fun _ => (x n).left ≫ 𝟙 G.left) (fun _ => (q : ℤ))), τ.IsGen → ∃ (l : ℕ) (σ : Fin l → H0 U.LG.L q) (f : Fin l → ∀ α, D.toPre.SecB q α) (χ : Fin l → D.toPre.X) (a : Fin l → Chart.JetR V (Fin d) n), (∀ i e, U.ExpandsAt e q (σ i) (f i)) ∧ (∀ i, ∃ Φ : Fam D.toPre (FractionRing V) q, (∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing V) α) (DegPre.famε q) (Φ.s α) (D.toPre.famφB α) (DegPre.famε q) (f i α) (DegPre.prB D.toPre (FractionRing V)).left 1)) ∧ (∀ i, (Q (χ i) : ℝ) ≤ (n : ℝ) ^ 2 * Cc) ∧ (∀ i α, (∀ z, α ≠ χ i + q • z) → ∀ j, (f i α).f j = 0) ∧ (∀ i, (∀ (z : (Chart.sp (R₀ := V) (Chart.JetR V (Fin d) n)).left) (J), Good U.LG.L z J → sval (σ i) (x n).left z J = gs (𝟙 _) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of (Chart.JetR V (Fin d) n))).inv.hom (a i)) * (val τ (𝟙 _) z J).val)) ∧ Submodule.span V (Set.range a) = ⊤ := by
  intro hL hTW V _ _ _ ϖ hϖ D A G _ _ U Q hQ r b Cc M₀ hC hM hb hB q n hq hn d x hx τ hτ
  classical
  let admitted : JetR V (Fin d) n → Prop := fun a => ∃ (σ : H0 U.LG.L q) (f : ∀ α, D.toPre.SecB q α) (χ : D.toPre.X),
    (∀ e, U.ExpandsAt e q σ f) ∧ (∃ Φ : Fam D.toPre (FractionRing V) q, ∀ α, GeneratorPullback.SecScal D.toPre.P.L
      (DegPre.famφ D.toPre (FractionRing V) α) (DegPre.famε q) (Φ.s α) (D.toPre.famφB α) (DegPre.famε q) (f α)
      (DegPre.prB D.toPre (FractionRing V)).left 1) ∧ (Q χ : ℝ) ≤ (n : ℝ) ^ 2 * Cc ∧
    (∀ α, (∀ z, α ≠ χ + q • z) → ∀ j, (f α).f j = 0) ∧
    ∀ (z : (sp (R₀ := V) (JetR V (Fin d) n)).left) (J), Good U.LG.L z J → sval σ (x n).left z J =
      gs (𝟙 _) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of (JetR V (Fin d) n))).inv.hom a) * (val τ (𝟙 _) z J).val
  suffices h : Submodule.span V {a | admitted a} = ⊤ by
    have := finite_jet V d n
    obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (h ▸ Module.Finite.fg_top)
    choose σ f χ h1 h2 h3 h4 h5 using fun i : Fin s.card => hs (s.equivFin.symm i).2
    refine ⟨s.card, σ, f, χ, fun i => (s.equivFin.symm i).1, h1, h2, h3, h4, h5, ?_⟩
    rw [← h, e]
    congr 1
    ext a
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (s.equivFin.symm i).2, fun ha => ⟨s.equivFin ⟨a, ha⟩, by simp⟩⟩
  have hk : IsField (V ⧸ maximalIdeal V ^ (0 + 1)) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 (by rw [zero_add, pow_one]; infer_instance)
  have hloc : IsLocalRing (V ⧸ maximalIdeal V ^ (0 + 1)) := by letI := hk.toField; infer_instance
  have := D.toPre.P.isAb.smooth
  obtain ⟨g, xB, hxB⟩ := univChartLoc D.toPre.P.A
  have hl1 : IsLocalRing (JetR (V ⧸ maximalIdeal V ^ (0 + 1)) (Fin d) n) := isLocalRing_of_aug _ (ker_jetAug_pow _ _)
  have hl2 : IsLocalRing (JetR V (Fin g) n) := isLocalRing_of_aug _ (ker_jetAug_pow _ _)
  choose c hc using fun y : D.toPre.P.A.left => Geo.Tor.exists_chart D.toPre.P.isLB y
  obtain ⟨p, f, v, hp1, hp2, hfc, hv, hN⟩ := torus_jets U.toUnifPre 0 hk c hc n x hx xB hxB b
  let ρ := jetCoeff V (V ⧸ maximalIdeal V ^ (0 + 1)) (Fin d) n
  let z₀ : Sp (JetR (V ⧸ maximalIdeal V ^ (0 + 1)) (Fin d) n) := closedPoint _
  have hJ : Good D.toPre.P.L z₀ (fun ψ => c (ψ z₀)) := fun ψ => hc _
  obtain ⟨J', hJ'⟩ := TorusCoord.exists_good' U.LG.isLB z₀
  let jL := J' ((Geo.Tor.spMap ρ.toRingHom ≫ (x n).left) ≫ 𝟙 _)
  have hjL : fGl (maximalIdeal V) G 0 (p z₀) ∈ U.LG.L.U jL :=
    (congrArg (fun m => m z₀ ∈ U.LG.L.U jL) (hp1.trans (Category.comp_id _).symm)).mpr (hJ' _)
  obtain ⟨w, hw⟩ := (bijective_germOf _).2 (wv U.toUnifPre 0 p z₀ (c ((p ≫ pGl U.toUnifPre 0) z₀)) jL ^ q *
    val τ (Geo.Tor.spMap ρ.toRingHom) z₀ J').val
  have hwu : IsUnit w := by
    have : IsLocalHom (IntegralJets.germOf z₀) := IsLocalHom.of_surjective _ (bijective_germOf _).2
    exact this.1 w ((congrArg IsUnit hw).mpr (Units.isUnit _))
  have key : ∀ a : Fin r → ℕ, ∑ j, a j ≤ n → ∀ s, ∃ y, admitted y ∧ w * ρ y = f s * v (∑ j, a j • b j) := by
    intro a ha s
    obtain ⟨hQ1, hQ2⟩ := small_combination_strict_min_mod _ (QForm.bHom hϖ D hQ) Q (QForm.bOf_comm D)
      (QForm.two_Q_eq hϖ D hQ) (fun _ => QForm.Q_pos hϖ D hQ) r n q b Cc M₀ hC hM hb hB hn a ha
    generalize ∑ j, a j • b j = χ at hQ1 hQ2
    obtain ⟨t, ht⟩ := exists_gen_of_local (V := JetR V (Fin g) n) D.toPre.P.L D.toPre.P.isLB
      (fun i => (xB n).left ≫ D.toPre.famφB χ i) (DegPre.famε q)
    obtain ⟨u, hu⟩ := exists_val_local c hc (𝟙 _) t
    have hu1 := (congrArg (fun m => (val t m z₀ _).val) (Category.comp_id _).symm).trans
      ((hu _ (Geo.Tor.spMap f) z₀ hfc).trans (cst_spMap f _ _))
    obtain ⟨β, hβ⟩ := IntegralJets.integral_jets hL hTW V D.toPre q n hq χ g xB hxB t ht (s * u⁻¹.val)
    obtain ⟨Φ, F, hF1, hF2, hF3, hF4⟩ := integralFamily_of_strictMin hL V ϖ hϖ D Q hQ q (by omega) χ β hQ2
    obtain ⟨σ, hσ⟩ := IntegralExpansion.main hL V D A G U q (by omega) Φ F hF1
    obtain ⟨y, hy⟩ := IntegralJets.exists_ratio U.LG.isLB σ (x n).left τ hτ
    let y' : JetR V (Fin d) n := (Scheme.ΓSpecIso (CommRingCat.of (JetR V (Fin d) n))).hom.hom y
    have hy' : (Scheme.ΓSpecIso (CommRingCat.of (JetR V (Fin d) n))).inv.hom y' = y := Iso.hom_inv_id_apply _ _
    refine ⟨y', ⟨σ, F, χ, hσ, ⟨Φ, hF1⟩, hQ1, hF3, fun z J h => hy'.symm ▸ hy z J h⟩, (bijective_germOf _).1 ?_⟩
    have e1 := expansion_single U.toUnifPre 0 q σ F (hσ 0)
      (Ideal.pow_mem_pow ((mem_maximalIdeal _).2 hϖ.not_isUnit) (0 + 1)) χ (fun α hα => by
        rw [zero_add, pow_one]; exact hF4 α hα) p z₀ hJ jL hjL
    have e2 : sv U.toUnifPre q σ (p ≫ fGl (maximalIdeal V) G 0) z₀ jL =
        IntegralJets.germOf z₀ (ρ y') * (val τ (Geo.Tor.spMap ρ.toRingHom) z₀ J').val :=
      (congrArg (fun m => sv U.toUnifPre q σ m z₀ jL) hp1).trans
        ((sval_pull_of_ratio U.LG.isLB σ (x n).left τ hτ y hy (Geo.Tor.spMap ρ.toRingHom) z₀ hJ').trans
          (congrArg (· * _) ((congrArg (gs _ z₀ ⊤) hy'.symm).trans (cst_spMap ρ.toRingHom z₀ y'))))
    have e3 : sval (F χ) (p ≫ pGl U.toUnifPre 0) z₀ (fun ψ => c (ψ z₀)) = IntegralJets.germOf z₀ (f s) :=
      (congrArg₂ (fun σ m => sval σ m z₀ _) hF2 hp2).trans
        ((sval_pull_of_ratio D.toPre.P.isLB β (xB n).left t ht _ hβ (Geo.Tor.spMap f) z₀ hJ).trans
          ((congrArg₂ (· * ·) (cst_spMap f z₀ _) hu1).trans (by
            rw [← map_mul, ← map_mul, Units.inv_mul_cancel_right])))
    have e4 := (congrArg (_ * ·) e2).symm.trans (e1.trans (congrArg₂ (· * ·) e3 (hv χ)))
    refine (map_mul _ _ _).trans (Eq.trans ?_ (e4.trans (map_mul _ _ _).symm))
    exact (congrArg (· * _) (hw.trans (Units.val_mul _ _))).trans
      ((mul_right_comm _ _ _).trans (_root_.mul_assoc _ _ _))
  refine eq_top_of_jetCoeff (maximalIdeal V ^ (0 + 1)) (Ideal.pow_le_self (by omega)) d n _ fun y => ?_
  have htop := hN ((Submodule.span V {a | admitted a}).toAddSubgroup.map
    ((AddMonoidHom.mulLeft w).comp ρ.toRingHom.toAddMonoidHom)) fun a ha s => by
      obtain ⟨y, h1, h2⟩ := key a ha s
      exact ⟨y, Submodule.subset_span h1, h2⟩
  obtain ⟨a, ha, e⟩ : w * y ∈ _ := htop.ge (AddSubgroup.mem_top _)
  exact ⟨a, ha, hwu.mul_left_cancel e⟩
end GlobalTheory.SmallJets
