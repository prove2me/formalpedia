-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OW.inFF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:32:12.219181+00:00
-- url     : https://prove2.me/submissions/be481adf-e245-433a-bbfd-6b5f71ac6dfe

import Definitions.hex_34.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfC
import Definitions.hex_09.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPf
import Theorems.hex_5a.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_satB_sat
import Theorems.hex_9a.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_mem_satB_self
import Theorems.hex_c1.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_rpow_ofReal_ne_top
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_5c.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_Gf_meas
import Theorems.hex_a0.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_diff
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_97.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_Gf_lact
import Theorems.hex_59.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_Gf_le_off
import Theorems.hex_da.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_Gf_meas
import Theorems.hex_79.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_Gf_rmul
import Theorems.hex_78.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OW_ball_finite
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OW
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter Metric
open scoped ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OW
theorem _root_.solution (hLU : LocalUnfoldBStatement (E := E)) {Xa : ArchInM X} (Fl : FlatM X Xa) (hPD : PropDisc X)
    (x0 : Frame X.Ψ r) (hx0 : IsOrth X x0) (FF : Set (V (nd X))) (hFF : IsFundSet X x0 FF)
    (g : Frame X.Ψ r → ℂ) (hg : g ∈ X.SS (Xa.Fp + Xa.T • Xa.L))
    (hint : ∫⁻ z in FF, ENNReal.ofReal (X.pnorm (Xa.Fp + Xa.T • Xa.L) g (cpt X x0 z) ^ 2 *
          (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(Xa.T : ℝ))) ∂muF X x0 < ⊤)
    (hv : VanS X Fl.xs Fl.s (Xa.T - nd X) g) : InFF X x0 (WSk X Xa Fl) FF g := by
  have hsec : X.IsSec (Xa.Fp + Xa.T • Xa.L) g := hg.1.1
  have hGm := Gf_meas Xa Fl hsec.1.continuousOn
  have key : ∀ j, ∃ ρ : ℝ, 0 < ρ ∧ IsOpen (SatB X (Fl.xs j) ρ) ∧
      ∫⁻ z in FF ∩ {z | ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r, ∃ z' ∈ ball (0 : V (nd X)) ρ,
        cpt X x0 z = lact γ (rmul (cpt X (Fl.xs j) z') b)}, Gf Xa Fl g (cpt X x0 z) ∂muF X x0 < ⊤ := by
    intro j
    obtain ⟨ρV, hρV, hV⟩ := hv j
    obtain ⟨ρ0, hρ0, hL⟩ := hLU r X x0 hx0 hPD FF hFF (Fl.xs j) (Fl.xs_mem j)
    have h0 : (0 : V (nd X)) ∈ OmF X (Fl.xs j) := by
      show cpt X (Fl.xs j) 0 ∈ X.dom
      rw [IW.cpt_zero]
      exact Fl.xs_mem j
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 (ExF.isOpen_OmF X (Fl.xs j)) 0 h0
    set ρ := min (min ρV ρ0) (ε / 2) with hρdef
    have hρ : 0 < ρ := lt_min (lt_min hρV hρ0) (by linarith)
    have hρV' : ρ ≤ ρV := (min_le_left _ _).trans (min_le_left _ _)
    have hρ0' : ρ ≤ ρ0 := (min_le_left _ _).trans (min_le_right _ _)
    have hcl : closedBall (0 : V (nd X)) ρ ⊆ OmF X (Fl.xs j) :=
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith))).trans hεsub
    obtain ⟨hop, K, hK, hb⟩ := hL ρ hρ hρ0'
    refine ⟨ρ, hρ, hop, ?_⟩
    calc _ ≤ K * ∫⁻ z in ball (0 : V (nd X)) ρ, Gf Xa Fl g (cpt X (Fl.xs j) z) :=
          hb _ hGm (fun x hx b hb => Gf_rmul Xa Fl hsec hx hb) (fun γ hγ x hx => Gf_lact Xa Fl hsec hγ hx)
      _ < ⊤ := ENNReal.mul_lt_top hK (ball_finite Fl g j hρ hρV' hV hcl)
  choose ρ hρ hop hfin using key
  set U := ⋃ j, SatB X (Fl.xs j) (ρ j) with hUdef
  have hU : IsOpen U := isOpen_iUnion hop
  have hxs : ∀ j, Fl.xs j ∈ U := fun j => Set.mem_iUnion.2 ⟨j, mem_satB_self _ (hρ j)⟩
  have hsat : ∀ x ∈ U, ∀ γ ∈ X.Γ, ∀ b ∈ Bor X.Ψ r, lact γ (rmul x b) ∈ U := by
    intro x hx γ hγ b hb
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨j, satB_sat _ _ hj hγ hb⟩
  obtain ⟨K, hK⟩ := Fl.family_le_coords U hU hxs hsat
  set P := {z : V (nd X) | cpt X x0 z ∈ U} with hPdef
  have hPm : MeasurableSet P := ((IW.cpt_diff X x0).continuous.isOpen_preimage _ hU).measurableSet
  set C := ENNReal.ofReal (1 / (max K 0 + 1)) ^ (-((Xa.T : ℝ) - 1 / 2)) with hCdef
  have hC : C ≠ ⊤ := rpow_ofReal_ne_top (by positivity) _
  have hoff : ∫⁻ z in FF \ P, Gf Xa Fl g (cpt X x0 z) ∂muF X x0 < ⊤ := by
    calc ∫⁻ z in FF \ P, Gf Xa Fl g (cpt X x0 z) ∂muF X x0
        ≤ ∫⁻ z in FF \ P, C * ENNReal.ofReal (X.pnorm (Xa.Fp + Xa.T • Xa.L) g (cpt X x0 z) ^ 2 *
          (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(Xa.T : ℝ))) ∂muF X x0 := by
          refine setLIntegral_mono' (hFF.1.diff hPm) fun z hz => ?_
          have hzd : cpt X x0 z ∈ X.dom := hFF.2.1 hz.1
          exact Gf_le_off Xa Fl g K hzd (hK _ hzd hz.2)
      _ ≤ ∫⁻ z in FF, C * ENNReal.ofReal (X.pnorm (Xa.Fp + Xa.T • Xa.L) g (cpt X x0 z) ^ 2 *
          (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(Xa.T : ℝ))) ∂muF X x0 :=
          lintegral_mono_set Set.diff_subset
      _ = C * ∫⁻ z in FF, ENNReal.ofReal (X.pnorm (Xa.Fp + Xa.T • Xa.L) g (cpt X x0 z) ^ 2 *
          (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(Xa.T : ℝ))) ∂muF X x0 :=
          lintegral_const_mul' _ _ hC
      _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hC) hint
  have hcover : FF ⊆ (FF \ P) ∪ ⋃ j, FF ∩ {z | ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r,
      ∃ z' ∈ ball (0 : V (nd X)) (ρ j), cpt X x0 z = lact γ (rmul (cpt X (Fl.xs j) z') b)} := by
    intro z hz
    by_cases hzP : z ∈ P
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hzP
      exact Or.inr (Set.mem_iUnion.2 ⟨j, hz, hj⟩)
    · exact Or.inl ⟨hz, hzP⟩
  show ∫⁻ z in FF, Gf Xa Fl g (cpt X x0 z) ∂muF X x0 < ⊤
  calc ∫⁻ z in FF, Gf Xa Fl g (cpt X x0 z) ∂muF X x0
      ≤ ∫⁻ z in (FF \ P) ∪ ⋃ j, FF ∩ {z | ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r,
          ∃ z' ∈ ball (0 : V (nd X)) (ρ j), cpt X x0 z = lact γ (rmul (cpt X (Fl.xs j) z') b)},
          Gf Xa Fl g (cpt X x0 z) ∂muF X x0 := lintegral_mono_set hcover
    _ ≤ ∫⁻ z in FF \ P, Gf Xa Fl g (cpt X x0 z) ∂muF X x0 + ∫⁻ z in ⋃ j, FF ∩ {z | ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r,
          ∃ z' ∈ ball (0 : V (nd X)) (ρ j), cpt X x0 z = lact γ (rmul (cpt X (Fl.xs j) z') b)},
          Gf Xa Fl g (cpt X x0 z) ∂muF X x0 := lintegral_union_le _ _ _
    _ ≤ ∫⁻ z in FF \ P, Gf Xa Fl g (cpt X x0 z) ∂muF X x0 + ∑' j, ∫⁻ z in FF ∩ {z | ∃ γ ∈ X.Γ, ∃ b ∈ Bor X.Ψ r,
          ∃ z' ∈ ball (0 : V (nd X)) (ρ j), cpt X x0 z = lact γ (rmul (cpt X (Fl.xs j) z') b)},
          Gf Xa Fl g (cpt X x0 z) ∂muF X x0 := add_le_add le_rfl (lintegral_iUnion_le _ _)
    _ < ⊤ := by
      rw [tsum_fintype]
      exact ENNReal.add_lt_top.2 ⟨hoff, ENNReal.sum_lt_top.2 fun j _ => hfin j⟩
end ReciprocityTheory.ChartRestriction.G.AR.Up.OW
