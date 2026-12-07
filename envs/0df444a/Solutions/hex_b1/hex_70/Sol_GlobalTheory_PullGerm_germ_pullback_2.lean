-- Prove2me | solution 2 for GlobalTheory.PullGerm.germ_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:10:37.997726+00:00
-- url     : https://prove2.me/submissions/c0653a9b-8cee-4802-9d9d-88bfc5564c6b

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_65.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Jets_SurjectiveAppTopSqCube
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThreePointSeriesExponentialOfDefect
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StalkMapInjectiveOfFlat
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Theorems.hex_93.hex_88.Thm_GlobalTheory_PullGerm_exists_norm
import Theorems.hex_65.hex_1a.Thm_GlobalTheory_PullGerm_exists_generic
import Theorems.hex_e0.hex_fe.Thm_GlobalTheory_PullGerm_sval_of_generic
import Theorems.hex_72.hex_72.Thm_GlobalTheory_PullGerm_exists_evHom
import Theorems.hex_ca.hex_f6.Thm_GlobalTheory_PullGerm_isSer1_unique
import Theorems.hex_4e.hex_e2.Thm_GlobalTheory_PullGerm_series_pull
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_PullGerm_surjective_appTop
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_97.hex_c7.Thm_GlobalTheory_FamGerm_Pt1_exists_frameSer
import Theorems.hex_91.hex_4a.Thm_GlobalTheory_FamGerm_surjective_appTop_sq_cube
import Theorems.hex_80.hex_17.Thm_GlobalTheory_FrameGeo_frame_pullback_geo
import Theorems.hex_64.hex_1f.Thm_GlobalTheory_FramePull_constantCoeff_actK
import Theorems.hex_1c.hex_f8.Thm_GlobalTheory_FramePull_cz1
import Theorems.hex_9e.hex_73.Thm_GlobalTheory_FramePull_map_ev_eq
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal
import Theorems.hex_3f.hex_88.Thm_GlobalTheory_PullExpField_secLin_iff_comb
import Theorems.hex_e7.hex_a0.Thm_GlobalTheory_PullExpField_term
import Theorems.hex_f6.hex_1c.Thm_GlobalTheory_PullExpField_toF_ne_zero
import Theorems.hex_f5.hex_2e.Thm_GlobalTheory_PullLin_pullAl_smul
import Theorems.hex_a8.hex_e2.Thm_GlobalTheory_PullLin_pullAl_unique
import Theorems.hex_05.hex_a6.Thm_GlobalTheory_T_expansion_commutes_pullback_cmEndo_four_le
import Theorems.hex_04.hex_c5.Thm_GlobalTheory_T_pullAl_linear_combination
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PullGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB ev pt)
open GlobalTheory.FieldBaseChange (constVal gs_scal)
namespace GlobalTheory.PullGerm
theorem _root_.solution : Laws → Laws4 → TwistBCSpanStatement → JetSer.JetAlgSt → JetSer.RepSt → JetSer.SerSt →
    JetSer.SerExSt → JetSer.RosIdSt → FamGerm.GermExSt → PullGermSt := by
  intro hL _ _ hJet hRep hSer hEx hRos _ E _ _ _ H V _ _ _ F _ _ _ _ _ _ y a N k hN hk ha h hh
  let _ := H.starRing
  have := y.P.U.smooth
  have := y.t.act.hom a
  have hLB := y.P.U.LG.isLB
  obtain ⟨s₂, s₃⟩ := surjective_appTop_sq_cube y.P.U.toUnifPre
  obtain ⟨⟨mu₀, hmu₀⟩, hgeo⟩ := FrameGeo.frame_pullback_geo hJet hRep hSer hEx hRos V y.t.G (surjective_appTop s₂)
    s₂ s₃ y.P.U.LG y.P.U.cubG (𝓞 E) y.t.act y.u y.hu y.d y.x y.hx y.j y.hj y.B y.hB H.w0 y.ρ y.hρ a N ha
  obtain ⟨mu, hmu, hn⟩ := exists_norm y.P.U.LG (y.t.act.act a) hN mu₀ hmu₀
  obtain ⟨u, hu, hc, vu⟩ := exists_generic y.P.U.LG (y.t.act.act a) N k mu hmu hn
  obtain ⟨r, hr⟩ := y.exists_frameSer
  obtain ⟨M, hM⟩ : ∃ M, JetSer.IsSer1 y.x _ (mu.s (fun _ => y.j)).val M := by
    refine ((hEx V y.t.G y.d y.x y.hx).1 _ (fun z hz => Set.mem_iInter.2 fun i => ?_) _).exists
    have key : η[y.t.G].left ≫ (![𝟙 y.t.G.left, (y.t.act.act a).left] : Fin 2 → _) i = η[y.t.G].left := by
      fin_cases i
      · exact Category.comp_id _
      · show η[y.t.G].left ≫ (y.t.act.act a).left = _
        rw [← Over.comp_left, IsMonHom.one_hom]
    have : (η[y.t.G].left ≫ (![𝟙 y.t.G.left, (y.t.act.act a).left] : Fin 2 → _) i) z ∈ y.P.U.LG.L.U y.j := by
      rw [key]; exact y.hj hz
    exact this
  obtain ⟨w, κ, hw, hexp⟩ := hgeo mu hmu M r hM hr
  refine ⟨w, κ⁻¹ ^ k, hexp F h hh, ?_⟩
  rintro s s' _ hP ⟨l, c, σ, f, g, r', h₁, h₂, hr', h₃, rfl⟩
  obtain rfl := isSer1_unique hJet hRep y.hx hr hr'
  have hB := GlobalTheory.T.expansion_commutes_pullback_cmEndo_four_le hL V E H y.t y.P a N ha hN k hk
  have T := PullExpField.term hL y.P.U y.P.oD a (y.t.act.act a) k N (by omega) hB u hu hc F
  choose t τ f' θ θ' ht hτ hθ hθ' hPi hv using fun i => T (σ i) (f i) (h₁ i)
  have hs := (PullExpField.secLin_iff_comb c hθ s).1 h₂
  let c' : Fin l → F := fun i => c i * (PullExpField.toF V F (t i))⁻¹
  have hc' : ∀ i, c' i * PullExpField.toF V F (t i) = c i := fun i =>
    inv_mul_cancel_right₀ (PullExpField.toF_ne_zero F (ht i)) _
  have hs' : s' = ∑ i, c' i • θ' i := by
    refine PullLin.pullAl_unique hL.globalFns _ a k N hP ?_
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have := PullLin.pullAl_smul _ a k N (0 : F) hP
      rw [zero_smul, zero_smul] at this
      rw [hs, Fin.sum_univ_zero, Fin.sum_univ_zero]
      exact this
    · have := GlobalTheory.T.pullAl_linear_combination hL.globalFns V y.P.D F _ y.P.oD a k N l hl c' _ _ hPi
      simp only [smul_smul, hc'] at this
      rw [hs]
      exact this
  have cz := FramePull.cz1 (y.B.A.const a)
  obtain ⟨Ψ, hΨ, -⟩ := exists_evHom cz
  refine ⟨l, c', τ, f', fun i => MvPowerSeries.C (t i) *
    (MvPowerSeries.C ((κ⁻¹ ^ k : Vˣ) : V) * (ev (n := 1) ![y.B.A.act a] (g i) * w ^ k)), r, hτ,
    (PullExpField.secLin_iff_comb c' hθ' _).2 hs', hr, fun i => ?_, ?_⟩
  · obtain ⟨S, hS, e⟩ := h₃ i
    obtain ⟨S', hS'⟩ : ∃ S', JetSer.IsSer1 y.x _ ((τ i).f (fun _ => y.j)) S' :=
      ((hEx V y.t.G y.d y.x y.hx).1 (LB.wchart y.P.U.LG.L (fun _ : Fin 1 => 𝟙 y.t.G.left) (fun _ => y.j))
        (fun z hz => Set.mem_iInter.2 fun _ => y.hj hz) _).exists
    refine ⟨S', hS', ?_⟩
    rw [series_pull hJet hRep y.hx hLB y.j (y.hB.map a) mu (σ i) (τ i) (t i)
      (sval_of_generic hLB _ N k mu hmu _ _ _ fun Z q z J hJ => by rw [hv i Z q z J hJ, vu Z q z J hJ]) hM hS hS',
      ← e, hΨ (g i * r ^ k), map_mul, map_pow, ← hΨ, ← hΨ]
    have hκ : (MvPowerSeries.C ((κ⁻¹ ^ k : Vˣ) : V) : PS V 1 y.d) * MvPowerSeries.C (κ : V) ^ k = 1 := by
      rw [← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow,
        Units.val_one, map_one]
    have hwk := congrArg (· ^ k) hw
    simp only [mul_pow] at hwk
    rw [mul_comm k N, pow_mul]
    linear_combination (MvPowerSeries.C (t i) * MvPowerSeries.C ((κ⁻¹ ^ k : Vˣ) : V) *
      ev (n := 1) ![y.B.A.act a] (g i)) * hwk + (MvPowerSeries.C (t i) * ev (n := 1) ![y.B.A.act a] (g i) *
      M ^ k * ev (n := 1) ![y.B.A.act a] r ^ k) * hκ
  · have eV : TWO.algVF (V := V) (F := F) = algebraMap V F := (IsScalarTower.algebraMap_eq V _ F).symm
    have czK := FramePull.cz1 (FramePull.constantCoeff_actK (k := F) y.B a)
    obtain ⟨Θ, hΘ, hΘ'⟩ := exists_evHom czK
    rw [hΘ, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (fun j i => MvPowerSeries.map (algebraMap V F) ((![y.B.A.act a] : Fin 1 → Pt V 1 y.d) j i)) =
        ![y.B.actK F a] := by
      funext j; fin_cases j; rfl
    have e' : algebraMap V F (t i) = PullExpField.toF V F (t i) := IsScalarTower.algebraMap_apply V _ F _
    rw [eV, map_mul Θ, hΘ', ← hΘ, ← hc' i, map_mul _ (c' i), map_mul (MvPowerSeries.map _),
      map_mul (MvPowerSeries.map _), map_mul (MvPowerSeries.map _), map_pow (MvPowerSeries.map _),
      MvPowerSeries.map_C, MvPowerSeries.map_C, FramePull.map_ev_eq _ cz, e, e']
    ring
end GlobalTheory.PullGerm
