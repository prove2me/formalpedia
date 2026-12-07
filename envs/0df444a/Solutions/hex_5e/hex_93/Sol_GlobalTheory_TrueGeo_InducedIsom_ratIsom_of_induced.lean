-- Prove2me | solution 1 for GlobalTheory.TrueGeo.InducedIsom.ratIsom_of_induced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:15:53.133849+00:00
-- url     : https://prove2.me/submissions/de2853e3-37e9-4959-be0c-470a8f729a89

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_99.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsom
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_27.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelFunctionFieldCompatibilityStatement
import Definitions.hex_f2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointsLiftModelStatement
import Definitions.hex_b5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularOfValuationBoundedAtPointsStatement
import Definitions.hex_9c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatIsomOfInducedHermitianBundles
import Theorems.hex_4c.hex_3e.Thm_GlobalTheory_TrueGeo_InducedIsom_isRatSec_lift
import Theorems.hex_17.hex_6a.Thm_GlobalTheory_TrueGeo_InducedIsom_w_div_eq_one
import Theorems.hex_82.hex_8f.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_iff_generatesAt_inv
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_9b.hex_7e.Thm_GlobalTheory_Cartier_presents_divOfRatSec
import Theorems.hex_e5.hex_ca.Thm_GlobalTheory_Cartier_unitAt_iff
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_e1.hex_77.Thm_GlobalTheory_CxPts_ev_one
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3f.hex_4a.Thm_GlobalTheory_T_complex_points_lift_model
import Theorems.hex_58.hex_5c.Thm_GlobalTheory_T_model_function_field_compatibility
import Theorems.hex_1b.hex_5d.Thm_GlobalTheory_T_regular_of_valuation_bounded_at_points
import Theorems.hex_8b.hex_d4.Thm_GlobalTheory_TrueGeo_OfModel_le_chart
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.HermIsom Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.InducedIsom
open OfModel
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F}
namespace GlobalTheory.TrueGeo.InducedIsom
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (N : TrueGeo.Model Y), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme N.X → ∀ (L L' : HermLB N.p) (k : ℕ+) (cf : HeightOneSpectrum (𝓞 F) → ℝ), A.Induced N L k cf → A.Induced N L' k cf → (haveI := N.ar.isIntegral; RatIsom L L') := by
  intro F _ _ C Y A N hN L L' k cf ⟨_, r, hr, hc, hf⟩ ⟨_, r', hr', hc', hf'⟩
  haveI := N.ar.isIntegral
  obtain ⟨ρ, hρ, hj, -, hv, hx⟩ := GlobalTheory.T.model_function_field_compatibility F Y N
  have hR := isRatSec_lift N.j ρ hρ hj L.B hr.isRatSec
  have hR' := isRatSec_lift N.j ρ hρ hj L'.B hr'.isRatSec
  have hP := presents_divOfRatSec L.isLB hR
  have eρ (a b : Y.Fnˣ) : ρ ((Units.map ρ.symm.toMonoidHom b : N.X.functionField) /
      (Units.map ρ.symm.toMonoidHom a : N.X.functionField)) = (b : Y.Fn) / a := by
    rw [map_div₀]
    exact congrArg₂ (· / ·) (ρ.apply_symm_apply _) (ρ.apply_symm_apply _)
  refine ⟨_, _, _, hP, ⟨L'.isLB, hR', fun j x hxj => ?_⟩, fun τ y' i j hi hj' => ?_⟩
  · obtain ⟨i, hxi⟩ := exists_chart L.isLB x
    refine (hP.isEqn i x hxi).iff_unitAt.2
      ((unitAt_iff (div_ne_zero (Units.ne_zero _) (Units.ne_zero _))).2 ⟨?_, ?_⟩)
    · refine GlobalTheory.T.regular_of_valuation_bounded_at_points F Y N hN (L.B.U i ⊓ L'.B.U j) _ (fun v e y yt h hU => ?_) x ⟨hxi, hxj⟩
      have h₁ : ⊤ ≤ yt ⁻¹ᵁ L.B.U i := fun z hz => (hU hz).1
      have h₂ : ⊤ ≤ yt ⁻¹ᵁ L'.B.U j := fun z hz => (hU hz).2
      rw [hv, eρ]
      refine (w_div_eq_one e y
        (hr.isEqn _ _ (le_chart N L.B e y yt h (i := fun _ => i) h₁ trivial))
        (hr'.isEqn _ _ (le_chart N L'.B e y yt h (i := fun _ => j) h₂ trivial)) ?_).le
      linarith [hf v e y yt (fun _ => i) h h₁, hf' v e y yt (fun _ => j) h h₂]
    · rw [inv_div]
      refine GlobalTheory.T.regular_of_valuation_bounded_at_points F Y N hN (L.B.U i ⊓ L'.B.U j) _ (fun v e y yt h hU => ?_) x ⟨hxi, hxj⟩
      have h₁ : ⊤ ≤ yt ⁻¹ᵁ L.B.U i := fun z hz => (hU hz).1
      have h₂ : ⊤ ≤ yt ⁻¹ᵁ L'.B.U j := fun z hz => (hU hz).2
      rw [hv, eρ]
      refine (w_div_eq_one e y
        (hr'.isEqn _ _ (le_chart N L'.B e y yt h (i := fun _ => j) h₂ trivial))
        (hr.isEqn _ _ (le_chart N L.B e y yt h (i := fun _ => i) h₁ trivial)) ?_).le
      linarith [hf v e y yt (fun _ => i) h h₁, hf' v e y yt (fun _ => j) h h₂]
  · obtain ⟨σ, rfl, y, hy⟩ := GlobalTheory.T.complex_points_lift_model F Y N τ y'
    have hu : under y' = N.j (under y) := by
      change y'.1 _ = _
      rw [hy]
      rfl
    have h₁ : under y ∈ (L.B.pull N.j).U fun _ => i := Set.mem_iInter.2 fun _ => by
      change N.j (under y) ∈ L.B.U i
      rw [← hu]
      exact mem_ptsIn.1 hi
    have h₂ : under y ∈ (L'.B.pull N.j).U fun _ => j := Set.mem_iInter.2 fun _ => by
      change N.j (under y) ∈ L'.B.U j
      rw [← hu]
      exact mem_ptsIn.1 hj'
    have q₁ := hr.isEqn _ _ h₁
    have q₂ := hr'.isEqn _ _ h₂
    have hg := (CartierDiv.isEqn_iff_generatesAt_inv.1 q₁).regularAt
    have h₈ : ratVal (1 : Y.Fn) y = 1 := by
      have e := ratVal_fnOf (y := y) CxPts.mem_ptsIn_top trivial 1
      rwa [map_one, CxPts.ev_one CxPts.mem_ptsIn_top] at e
    have e := (hc σ y y' _ _ hy h₁ hg).symm.trans (hc' σ y y' _ _ hy h₂ hg)
    rw [inv_mul_cancel₀ (Units.ne_zero _), h₈, ← div_eq_inv_mul, norm_one, one_pow, one_mul] at e
    have h0 := ratVal_ne_zero (q₁.iff_unitAt.1 q₂)
    have e' := congrArg Real.log e
    rw [Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 h0)) (Real.exp_ne_zero _), Real.log_exp,
      Real.log_exp] at e'
    rw [Units.val_div_eq_div_val, hx σ y y' hy, eρ]
    linarith
end GlobalTheory.TrueGeo.InducedIsom
