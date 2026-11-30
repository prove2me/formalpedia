-- Prove2me | solution 1 for GlobalTheory.FormTies.LevelMove.integral_of_levR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:07:23.745855+00:00
-- url     : https://prove2.me/submissions/e4ae927d-0e86-48a3-a9c1-6186dac955d1

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralFramedPointOfLevelMove
import Theorems.hex_66.hex_cf.Thm_GlobalTheory_FormTies_LevelMove_gs_of_isoMaps
import Theorems.hex_89.hex_ec.Thm_Formalism_L2_Pj_thf_secUp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_6e.hex_35.Thm_GlobalTheory_FramedBaseChange_pulledGroup_hom_ext
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_73.hex_bb.Thm_GlobalTheory_Reg_ChartInhab_exists_comp_rig
import Theorems.hex_f2.hex_2c.Thm_GlobalTheory_Reg_ChartInhab_le_toGx
import Theorems.hex_2e.hex_05.Thm_GlobalTheory_Reg_ChartInhab_toGx_fst
import Theorems.hex_a2.hex_9e.Thm_GlobalTheory_Reg_ChartInhab_toGx_snd
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open GlobalTheory GlobalTheory.FormTies GlobalTheory.FormTies.LevelMove
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg.ChartInhab
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.FormTies.LevelMove
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (g : (Dw.La →ₗ[𝓞 E] Dw.La) × (Dw.La →ₗ[𝓞 E] Dw.La)) (T : CDVR) (io : c.F →+* T.Fr), letI := io.toAlgebra; ∀ y y' : FrPt Xo c T.Fr, levR (Xo := Xo) (c := c) g y y' → Integral T io y → Integral T io y' := by
  intro E _ _ _ H Dw l Xo c gl T io
  letI := io.toAlgebra
  rintro y y' ⟨ρ, ν, -, -, hx, hu, pm, w, p₁, p₂, hw, hs⟩
    ⟨G, t', m1, m2, ⟨ub, b₁, b₂, b₃, b₄⟩, θ, hθ, w1, w2, σ, s1, θ2, r₁, r₂, i₁, i₂, hp, hg⟩
  obtain ⟨n, hn, w', hw', tri⟩ := exists_comp_rig ν m1 y'.x hx ⟨hw.1, hw.2.1⟩ r₁
  have g' := (isGen_iff w').1 hw'.1
  obtain ⟨s', hs'⟩ := thf_secUp g' Xo.univ.t.PP.isLB t'.PP.isLB σ
  refine ⟨G, t', n, m2, ⟨ub, b₁, b₂, b₃, fun τ i => ?_⟩, θ, hθ, w', w2, σ, s', θ2, hw', r₂, ?_, i₂, hp, ?_⟩
  · obtain ⟨u', h₁, h₂⟩ := b₄ τ i
    exact ⟨u', by rw [hn, ← Category.assoc, h₁, hu], h₂⟩
  · exact fun (i : PUnit → Xo.univ.t.PP.L.ι) k => fn_ext fun p hp =>
      (gs_res _ p _ hp _).trans ((hs' _ (𝟙 _) p i k hp.1 hp.2).trans (Eq.symm ((gs_mul _ p _ hp _ _).trans
        (congrArg₂ (· * ·) (gs_unit (𝟙 _) p _ hp _) (gs_res _ p _ hp _)))))
  · intro q e₁ e₂ (J : PUnit → Xo.univ.t.PP.L.ι) hJ
    refine fn_ext fun p hp => ?_
    obtain ⟨k, hk⟩ := exists_chart t'.PP.isLB p
    obtain ⟨i, hi⟩ := exists_chart Xo.univ.t.PP.isLB (m1.φ p)
    have hp' : ν.φ (m1.φ p) ∈ Xo.univ.t.PP.L.U (J PUnit.unit) :=
      (congrArg (fun q => q p ∈ Xo.univ.t.PP.L.U (J PUnit.unit)) hn).mp (mem_pull.1 hp)
    have eg : 𝟙 _ ≫ q = (𝟙 _ ≫ toGx m1) ≫ pm := by
      rw [Category.id_comp, Category.id_comp]
      apply FramedBaseChange.pulledGroup_hom_ext
      · rw [Category.assoc, p₂, e₁, hn, ← Category.assoc, toGx_snd]
      · rw [Category.assoc, p₁, e₂, toGx_fst]
    let W : (Gx y.x).Opens := (snd (Over.mk y.x) Xo.univ.t.G).left ⁻¹ᵁ
      ((LB.div (Xo.univ.t.PP.L.pull ν.cm.F) Xo.univ.t.PP.L).U ((fun _ => J PUnit.unit), i))
    have h₁ : W ≤ pm ⁻¹ᵁ (PPx y'.x).U (fun _ => J PUnit.unit) := fun z hz => Set.mem_iInter.2 fun _ =>
      (congrArg (fun u => u z ∈ Xo.univ.t.PP.L.U (J PUnit.unit)) p₂).mpr (mem_pull.1 hz.1)
    have h₂ : W ≤ (PPx y.x).U (fun _ => i) := fun z hz => Set.mem_iInter.2 fun _ => hz.2
    have es : (𝟙 _ ≫ toGx m1) ≫ (snd (Over.mk y.x) Xo.univ.t.G).left = 𝟙 _ ≫ m1.φ := by
      rw [Category.assoc, toGx_snd]
    have hz₀ : (𝟙 _ ≫ m1.φ) p ∈ (LB.div (Xo.univ.t.PP.L.pull ν.cm.F) Xo.univ.t.PP.L).U ((fun _ => J PUnit.unit), i) :=
      ⟨mem_pull.2 hp', hi⟩
    have hz : (𝟙 _ ≫ toGx m1) p ∈ W :=
      (congrArg (fun u => u p ∈ (LB.div (Xo.univ.t.PP.L.pull ν.cm.F) Xo.univ.t.PP.L).U ((fun _ => J PUnit.unit), i))
        es).mpr hz₀
    have e := congrArg (gs (𝟙 _ ≫ toGx m1) p W) (hs (J PUnit.unit) i W rfl le_rfl h₁ h₂)
    rw [gs_appLE pm _ _ h₁ _ p hz, gs_mul _ p W hz, gs_appLE _ _ _ _ _ p hz, gs_res _ p h₂ hz, es,
      gs_unit _ p _ hz₀] at e
    have le : (Xo.univ.t.PP.L.pull m1.φ).U (fun _ => i) ≤ toGx m1 ⁻¹ᵁ (PPx y.x).U (fun _ => i) :=
      fun z hz => le_toGx m1 i (mem_pull.1 hz)
    have k₂ : gs (𝟙 _) p _ (s1.f (fun _ => i)) = gs (𝟙 _ ≫ toGx m1) p ((PPx y.x).U (fun _ => i)) (y.s.f (fun _ => i)) :=
      (congrArg (gs (𝟙 _) p _) (hg (toGx m1) (toGx_snd m1) (toGx_fst m1) (fun _ => i) le)).trans
        (gs_appLE (toGx m1) _ _ le (𝟙 _) p (mem_pull.2 hi) _)
    have k₃ := gs_of_isoMaps i₁ _ (𝟙 _) p i k hi hk
    rw [hs' _ (𝟙 _) p J k hp hk, gs_appLE q _ _ hJ (𝟙 _) p hp, eg, e, ← k₂, k₃,
      tri _ (𝟙 _) p _ i k hp' hi hk, Units.val_mul, _root_.mul_assoc]
    rfl
end GlobalTheory.FormTies.LevelMove
