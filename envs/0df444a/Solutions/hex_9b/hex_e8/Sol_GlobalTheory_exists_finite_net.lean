-- Prove2me | solution 1 for GlobalTheory.exists_finite_net
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:19:26.274789+00:00
-- url     : https://prove2.me/submissions/9b49d5f3-78d5-4d73-9083-d69143596fb1

import Mathlib
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_c5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormProdSignMulDetSubmatrixSubOneLe
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetMeetingFibres
import Definitions.hex_90.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstRaisingMemEquivariant
import Definitions.hex_26.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetOfThickPoints
import Theorems.hex_80.hex_94.Thm_GlobalTheory_FiniteNet_pnorm_lact_rmul
import Theorems.hex_27.hex_e6.Thm_GlobalTheory_FiniteNet_dom_nonempty
import Theorems.hex_e5.hex_ad.Thm_GlobalTheory_FiniteNet_epStar_pos
import Theorems.hex_7b.hex_8b.Thm_GlobalTheory_exists_net_of_thick_points
import Theorems.hex_83.hex_3d.Thm_GlobalTheory_HyperbolicCusp_dom_nonempty
import Theorems.hex_53.hex_cd.Thm_GlobalTheory_pnorm_near_half_max
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_4a.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_maj_nonneg
import Theorems.hex_65.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_maj_nonneg
import Theorems.hex_d4.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_FD_maxBound_holds
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open Matrix hiding gram
open scoped ComplexConjugate
open GlobalTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open FiniteNet
namespace GlobalTheory
theorem _root_.solution {r : ℕ} (X : DataX E r) (la : Wt X.Ψ r) (M w : ℝ)
    (hM : 0 < M) (hw : (∑ τ, X.spread la τ) ≤ w) (hw0 : 0 < w)
    (hT : ∀ v ∈ X.L', herm X.Gm v v = 0 → ∀ b : E, cc b = b → IsIntegral ℤ b →
      ∃ γ ∈ X.Γ, X.χ la γ = 1 ∧ ∀ τ : X.Ψ,
        (γ : Matrix (Fin r) (Fin r) E).map τ.1 = X.flowMat v τ ((M : ℂ) * τ.1 b)) :
    let ε : ℝ := epStar M (fdeg E) w X.k0
    let B : ℝ := max 1 ((2 * fdeg E * r : ℝ) ^ 4 * dE E ^ 2 / (4 * ε))
    let η : ℝ := 1 / (1000 * (r : ℝ) ^ 2 * (1 + ∑ τ, ∑ i, |(la τ i : ℝ)|))
    ∃ N : Finset (Frame X.Ψ r), N.Nonempty ∧ (∀ y ∈ N, y ∈ X.dom) ∧
      (∀ P ∈ X.SS la, ∀ x ∈ X.dom, ∃ y ∈ N, X.pnorm la P x ≤ 4 * X.pnorm la P y) ∧
      Real.log N.card ≤
        2 * (fdeg E : ℝ) * (r : ℝ) ^ 2 *
          Real.log ((1 + 2 * B) * ((X.NA : ℝ) * X.NC * r * B) * X.g) +
        (2 * (fdeg E : ℝ) * (r : ℝ) ^ 2 * Real.log (6 * (r : ℝ) ^ 2 / η) +
          2 * (fdeg E : ℝ) * (r : ℝ) ^ 3 * Real.log (r * B)) ∧
      Real.log N.card ≤
        2 * (fdeg E : ℝ) * (r : ℝ) ^ 2 * Real.log (3 * (X.NA : ℝ) * X.NC * X.g * r * B ^ 2) +
        (2 * (fdeg E : ℝ) * (r : ℝ) ^ 2 * Real.log (6 * (r : ℝ) ^ 2 / η) +
          2 * (fdeg E : ℝ) * (r : ℝ) ^ 3 * Real.log (r * B)) := by
  classical
  intro ε B η
  obtain ⟨x₀, hx₀⟩ := dom_nonempty X.toData
  have hp0 : ∀ (P : Frame X.Ψ r → ℂ) y, 0 ≤ X.pnorm la P y := fun P y => by
    unfold Data.pnorm
    positivity
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨{x₀}, Finset.singleton_nonempty _, by simpa using hx₀, fun P _ x _ =>
      ⟨x₀, Finset.mem_singleton_self _, ?_⟩, by simp, by simp⟩
    rw [Subsingleton.elim x x₀]
    linarith [hp0 P x₀]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hε : 0 < ε := epStar_pos hM (Nat.cast_nonneg _) hw0 X.minWeight_pos
  have hB : 1 ≤ B := le_max_left _ _
  have hL : (0 : ℝ) ≤ ∑ τ, ∑ i, |(la τ i : ℝ)| := by positivity
  have hη0 : 0 < η := by positivity
  have hη : η ≤ 1 := by
    refine (div_le_one (by positivity)).2 ?_
    have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ hr1
    nlinarith
  obtain ⟨N, hN₁, hN₂, hN₃⟩ := exists_net_of_thick_points X hε hB (le_max_right _ _) hη0 hη
  have hNA : (1 : ℝ) ≤ X.NA := by exact_mod_cast X.NA_pos
  have hNC : (1 : ℝ) ≤ X.NC := by exact_mod_cast X.NC_pos
  have hg : (1 : ℝ) ≤ X.g := by exact_mod_cast X.g_pos
  set T : ℝ := (1 + 2 * B) * ((X.NA : ℝ) * X.NC * r * B) * X.g with hTdef
  set G : ℝ := 2 * (fdeg E : ℝ) * (r : ℝ) ^ 2 * Real.log (6 * (r : ℝ) ^ 2 / η) +
    2 * (fdeg E : ℝ) * (r : ℝ) ^ 3 * Real.log (r * B) with hG
  have hT1 : 1 ≤ T := by
    have h1 : (1 : ℝ) ≤ 1 + 2 * B := by linarith
    rw [hTdef]
    bound
  have hG0 : 0 ≤ G := by
    have h1 : 0 ≤ Real.log (6 * (r : ℝ) ^ 2 / η) :=
      Real.log_nonneg (by rw [le_div_iff₀ hη0]; nlinarith)
    have h2 : 0 ≤ Real.log (r * B) := Real.log_nonneg (by nlinarith)
    positivity
  rw [← mul_pow, ← mul_pow, ← hTdef] at hN₃
  have hbound : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ T ^ (2 * fdeg E * r ^ 2) * Real.exp G →
      Real.log n ≤ 2 * (fdeg E : ℝ) * (r : ℝ) ^ 2 * Real.log T + G ∧
      Real.log n ≤ 2 * (fdeg E : ℝ) * (r : ℝ) ^ 2 *
        Real.log (3 * (X.NA : ℝ) * X.NC * X.g * r * B ^ 2) + G := by
    intro n hn h
    have h1 := Real.log_le_log (by exact_mod_cast hn) h
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at h1
    push_cast at h1
    refine ⟨h1, h1.trans ?_⟩
    gcongr
    calc T ≤ (3 * B) * ((X.NA : ℝ) * X.NC * r * B) * X.g := by rw [hTdef]; gcongr; linarith
      _ = _ := by ring
  have hmain : ∀ P ∈ X.SS la, ∀ x ∈ X.dom, 0 < X.pnorm la P x →
      ∃ y ∈ N, X.pnorm la P x ≤ 4 * X.pnorm la P y := by
    intro P hP x hx hpos
    obtain ⟨C, hC⟩ := hP.1.2
    set S : Set ℝ := (fun y => X.pnorm la P y) '' X.dom with hS
    have hbdd : BddAbove S := ⟨C, by rintro _ ⟨y, hy, rfl⟩; exact hC y hy⟩
    have hle : ∀ y ∈ X.dom, X.pnorm la P y ≤ sSup S := fun y hy => le_csSup hbdd ⟨y, hy, rfl⟩
    have hx' := hle x hx
    have hne : S.Nonempty := ⟨_, x, hx, rfl⟩
    have hhalf : sSup S / 2 < sSup S := by linarith
    obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := exists_lt_of_lt_csSup hne hhalf
    replace hz' : sSup S / 2 < X.pnorm la P z := hz'
    have hmax := maxBound_holds r X la P M w hP hM hw hw0 hT z hz
      (fun y hy => by have := hle y hy; linarith) (by linarith)
    obtain ⟨γ, hγ, b, hb, A, ho, hA₁, hA₂⟩ := hN₂ z hz fun v hv hv0 => by
      obtain ⟨τ, hτ⟩ := hmax v hv hv0
      exact hτ.trans (Finset.single_le_sum (f := fun τ : X.Ψ => X.maj z τ (Data.emb τ.1 v))
        (fun _ _ => MajorantOperators.maj_nonneg hz _ _) (Finset.mem_univ τ))
    have h := (pnorm_near_half_max X.toData la P hP.1.1.1 (sSup S) hle _ ho
      (by rw [pnorm_lact_rmul X.toData hP.1.1 hγ hz hb]; exact hz'.le) A hA₂).2
    exact ⟨_, hA₁, by linarith⟩
  rcases N.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · refine ⟨{x₀}, Finset.singleton_nonempty _, by simpa using hx₀, fun P hP x hx =>
      ⟨x₀, Finset.mem_singleton_self _, ?_⟩, hbound _ (by simp) ?_⟩
    · by_contra h
      obtain ⟨y, hy, -⟩ := hmain P hP x hx (by linarith [hp0 P x₀, not_le.1 h])
      simp at hy
    · rw [Finset.card_singleton, Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (Real.one_le_exp hG0)
  · refine ⟨N, ⟨y₀, hy₀⟩, hN₁, fun P hP x hx => ?_, hbound _ (Finset.card_pos.2 ⟨y₀, hy₀⟩) hN₃⟩
    rcases (hp0 P x).eq_or_lt with h | h
    · exact ⟨y₀, hy₀, by linarith [hp0 P y₀]⟩
    · exact hmain P hP x hx h
end GlobalTheory
