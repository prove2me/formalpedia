-- Prove2me | solution 1 for GlobalTheory.SNCCompBound.component_term_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:53:25.838806+00:00
-- url     : https://prove2.me/submissions/33848bf1-d104-4348-a3ca-b8948526f74c

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_e0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncAtlasRankDropPotential
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
import Definitions.hex_62.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveAtlasPositivePotentialStatement
import Definitions.hex_3e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSectionAtlas
import Theorems.hex_f2.hex_da.Thm_GlobalTheory_SNCCompBound_isPosPot_restrict
import Theorems.hex_60.hex_ca.Thm_GlobalTheory_SNCCompBound_interior_zero_eq_empty
import Theorems.hex_81.hex_b2.Thm_GlobalTheory_ChernLevineNirenberg_continuous_of_smooth
import Theorems.hex_10.hex_1e.Thm_GlobalTheory_LogResCurv_continuous_of_smooth
import Theorems.hex_82.hex_ff.Thm_GlobalTheory_LogResCurv_listForm_add
import Theorems.hex_52.hex_24.Thm_GlobalTheory_LogResCurv_listForm_self
import Theorems.hex_39.hex_e7.Thm_GlobalTheory_LogResCurv_logNormSec_nonpos
import Theorems.hex_22.hex_ea.Thm_GlobalTheory_LogResCurv_mInt_lower_of_tail
import Theorems.hex_5a.hex_02.Thm_GlobalTheory_LogResCurv_psh_mono
import Theorems.hex_60.hex_17.Thm_GlobalTheory_LogResCurv_pullback_add_ofFun
import Theorems.hex_cb.hex_e8.Thm_GlobalTheory_LogResCurv_smooth_comp_holo
import Theorems.hex_7d.hex_ba.Thm_GlobalTheory_LogResCurv_sum_log_le
import Theorems.hex_a7.hex_67.Thm_GlobalTheory_Mean4O_LogTail_tail
import Theorems.hex_22.hex_69.Thm_GlobalTheory_PshPull_isPsh_pullback
import Theorems.hex_1c.hex_08.Thm_GlobalTheory_SNCRankDrop_holoMap_comp
import Theorems.hex_8f.hex_fd.Thm_GlobalTheory_ShellMass_isPsh_of_isPosPot
import Theorems.hex_75.hex_21.Thm_GlobalTheory_T_projective_atlas_positive_potential
import Theorems.hex_86.hex_75.Thm_GlobalTheory_isBd_pullback_boundary
import Theorems.hex_45.hex_ec.Thm_ReciprocityTheory_AnForm_M_PLC_continuous_of_smooth
import Theorems.hex_8a.hex_a6.Thm_ReciprocityTheory_AnForm_M_SimpleNormalCrossingSliceCharts_isClosed_divisorComponent
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_05.hex_63.Thm_ReciprocityTheory_AnForm_M_isPotentialPullback
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_35.hex_3d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_exists_psh_chern_bound
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open ReciprocityTheory.AnForm.P GlobalTheory.Mean4O GlobalTheory.LogResCurv Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.SNCCompBound
variable {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.SNCCompBound
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas d X) (m : ℕ) (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ),
    IsBoundarySetting A α Λ σ c →
    ∀ (L : LocPot X) (s : X → X → ℂ), IsPotential A L → IsSection A L s → (∀ y, normSec L s y ≤ 1) →
    ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (B : FinHolAtlas (n + 1) Y),
    IsProjective B → ∀ (μ : Y → X) (hμ : HoloMap B A μ) (r : ℕ) (W : Fin r → Set Y)
    (e : Fin (m + 1) → Fin r → ℕ),
    IsJointSNC B μ (Fin.cons L Λ) (Fin.cons s σ) W e →
    ∀ (w : ℕ → X → ℝ) (K : ℝ), (∀ R, A.Smooth (w R)) → (∀ R, IsPsh A (α + LocPot.ofFun (w R))) →
    (∀ R x, x ∉ boundary σ →
        -(K * (1 + ∑ i, Real.log (rFun (Λ i) (σ i) x))) ≤ w R x ∧ w R x ≤ 0) →
    ∀ (k : Fin r) (Ck : FinHolAtlas n (W k)), HoloMap Ck B Subtype.val →
    GlobalTheory.SNCComp.IsSNCAtlas B μ (Fin.cons L Λ) (Fin.cons s σ) W e k Ck →
    1 ≤ e 0 k → (∀ i : Fin m, e i.succ k = 0) →
    ∃ C : ℝ, ∀ (R : ℕ) (T : Fin n → LocPot Y),
      (∀ i, T i = (α + LocPot.ofFun (w R)).pullback μ hμ.1 ∨ T i = α.pullback μ hμ.1) →
        -C ≤ mInt Ck (fun i => (T i).pullback Subtype.val continuous_subtype_val) (fun y => w R (μ y.1)) := by
  intro d X _ _ _ A m α Λ σ c hS L s _ _ _ n Y _ _ _ B hB μ hμ r W e hJ w K hw hwp hwb k Ck hCk hA _ he
  obtain ⟨hα, hαp, hσ, -⟩ := hS
  have hcl : IsClosed (W k) := by
    refine SimpleNormalCrossingSliceCharts.isClosed_divisorComponent B (L.pullback μ hμ.1) (fun y z => s (μ y) (μ z)) (e 0) W (fun y => ?_) k
    obtain ⟨χ, h1, h2, κ, h3, h4, h5⟩ := hJ y
    obtain ⟨h6, u, h7, h8, h9⟩ := h5 0
    exact ⟨χ, h1, h2, h6, κ, h3, h4, u, h7, h8, h9⟩
  haveI : CompactSpace (W k) := isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨OmY, hOY, hOYpos⟩ := GlobalTheory.T.projective_atlas_positive_potential (n + 1) Y B hB
  set Om := OmY.pullback (Subtype.val : W k → Y) continuous_subtype_val with hOm
  have hO : IsPotential Ck Om := isPotentialPullback B Ck _ hCk OmY hOY
  have hOpos : IsPosPot Ck Om := isPosPot_restrict B μ _ _ W e k Ck hCk hA OmY hOY hOYpos
  have hOp := TailBoundAlt.isPsh_of_isPosPot Ck Om hOpos
  set ν : W k → X := μ ∘ Subtype.val with hνdef
  have hν : HoloMap Ck A ν := GlobalTheory.SNCRankDrop.holoMap_comp hμ hCk
  have hint : ∀ i, interior {y | σ i (ν y) (ν y) = 0} = ∅ := fun i =>
    interior_zero_eq_empty A B μ _ _ W e k Ck hA i.succ (hσ i).2.1 (he i)
  have hBd := GlobalTheory.isBd_pullback_boundary d X A m Λ σ (fun i => ⟨(hσ i).1, (hσ i).2.1, (hσ i).2.2.2⟩) n (W k) Ck ν hν
    hint Om hO hOpos
  set Z := ν ⁻¹' boundary σ with hZ
  set ρ : W k → ℝ := fun y => Real.exp 1 - 2 * ∑ i, logNormSec (Λ i) (σ i) (ν y) with hρ
  have hα' := isPotentialPullback A Ck ν hν α hα
  have hαp' := GlobalTheory.PshPull.isPsh_pullback d X A n (W k) Ck ν hν α hα (TailBoundAlt.isPsh_of_isPosPot A α hαp)
  obtain ⟨K₂, hK₂, ha1, ha2⟩ := TailBoundAlt.exists_psh_chern_bound Ck Om _ hO hOpos hα'
  have hKm : 0 ≤ max K 0 * (1 + (m : ℝ)) := by positivity
  set K' := K₂ + max K 0 * (1 + (m : ℝ)) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hρe := hBd.2.2.2.2.2.1
  obtain ⟨C, hC⟩ := GlobalTheory.Mean4O.LogTail.tail n (W k) Ck Z ρ Om hBd K'
  have ha1' := psh_mono Ck hO hOp hα' ha1 (C' := K') (by linarith)
  have ha2' := psh_mono Ck hO hOp (isPotentialRsmul Ck _ _ hα') ha2 (C' := K') (by linarith)
  refine ⟨K' * (C * Real.log (Real.exp 1) ^ (n + 1) / Real.exp 1), fun R T hT => ?_⟩
  have hg := smooth_comp_holo A Ck ν hν _ (hw R)
  have hgc := continuous_of_smooth Ck hg
  have hgb : ∀ y, y ∉ Z → -(K' * Real.log (ρ y)) ≤ w R (ν y) ∧ w R (ν y) ≤ 0 := fun y hy => by
    obtain ⟨h1, h2⟩ := hwb R (ν y) hy
    refine ⟨le_trans ?_ h1, h2⟩
    obtain ⟨h3, h4⟩ := sum_log_le (fun i => logNormSec (Λ i) (σ i) (ν y))
      fun i => logNormSec_nonpos ((hσ i).2.2.2 _)
    have h5 : 0 ≤ Real.log (ρ y) := Real.log_nonneg ((Real.one_le_exp zero_le_one).trans (hρe y hy))
    have h6 := mul_le_mul (le_max_left K 0) h4 h3 (le_max_right K 0)
    have h7 := mul_nonneg hK₂ h5
    have h8 : K' * Real.log (ρ y) =
        K₂ * Real.log (ρ y) + max K 0 * ((1 + (m : ℝ)) * Real.log (ρ y)) := by rw [hK']; ring
    rw [h8]
    exact neg_le_neg (h6.trans (le_add_of_nonneg_left h7))
  have hwR := isPotentialAdd A _ _ hα (isPotential_ofFun A _ (hw R))
  have hTall : ∀ i, IsPotential Ck ((T i).pullback Subtype.val continuous_subtype_val) ∧
      IsPsh Ck ((T i).pullback Subtype.val continuous_subtype_val) ∧
      ListForm Ck Z ρ Om K' ((T i).pullback Subtype.val continuous_subtype_val) := fun i => by
    rcases hT i with h | h <;> rw [h]
    · have hp := GlobalTheory.PshPull.isPsh_pullback d X A n (W k) Ck ν hν _ hwR (hwp R)
      refine ⟨isPotentialPullback A Ck ν hν _ hwR, hp, ?_⟩
      rw [pullback_add_ofFun] at hp
      exact listForm_add Ck hα' ha1' ha2' hg hgb hp
    · exact ⟨hα', hαp', listForm_self Ck hK'0 hρe hα' ha1' ha2' hαp'⟩
  exact mInt_lower_of_tail Ck hBd hK'0 hC _ (fun i => (hTall i).1) (fun i => (hTall i).2.1)
    (fun i => (hTall i).2.2) hgc fun y hy => (hgb y hy).1
end GlobalTheory.SNCCompBound
