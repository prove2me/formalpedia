-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.stepPh_grad_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:04:41.06885+00:00
-- url     : https://prove2.me/submissions/c5a14185-268e-4909-80c3-5d61992f8e70

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
import Theorems.hex_41.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_rest
import Theorems.hex_71.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_frame
import Theorems.hex_88.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_gramterm
import Theorems.hex_30.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_one_le_rW
import Theorems.hex_a2.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_base_grad
import Theorems.hex_56.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_final_arith
import Theorems.hex_79.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_norm_fderiv_comb
import Theorems.hex_04.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_ite_term
import Theorems.hex_cd.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_PB_CWeight_isClosed_bdry_of_isSection
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_8a.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GramPot_blockPot_eq_gram
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} {N j n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n : ℕ) (BM : BaseMetric M n) (p : Ψ × Fin N) (Kk : Type) [Fintype Kk] (ιk : Kk → Type) [∀ k, Fintype (ιk k)] (κ : Kk → K) (v : (Σ k, ιk k) → (Σ k, ι k)) (e : ℕ) (R : AnLogRes (mCoordIdeal (y ∘ v)) ⊤ e) (pr : R.X → BM.Rb.X) (hp : HoloMap R.A BM.Rb.A pr), HasStepCharts M BM p κ v R pr → IsPotential R.A (potOf R (fsHerm ιk fun k => M.dy p (κ k))) → ∀ x, ∃ (ψ : OpenPartialHomeomorph R.X (Fin e → ℂ)) (V : Set R.X) (c : ℝ), IsCompatChart R.A ψ ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ ψ.source ∧ ∀ x' ∈ V, x' ∉ bdry (fun x y => BM.s (pr x) (pr y)) → ‖fderiv ℝ (stepPh M BM p v R pr ∘ ψ.symm) (ψ x')‖ ≤ c * rW (BM.L.pullback pr hp.1) (fun x y => BM.s (pr x) (pr y)) x' ^ c * Real.exp (rW (BM.L.pullback pr hp.1) (fun x y => BM.s (pr x) (pr y)) x' / 2) := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n BM p Kk _ ιk _ κ v e R pr hp hSC hPot x₀
  obtain ⟨W, l, H, D, hW, hx₀W, hWU, hWO, hH, hHd, hD, hDne, hform⟩ := hSC x₀ x₀ (R.mem_U x₀)
  obtain ⟨i, hi⟩ := R.A.cover x₀
  set ψ := R.A.chart i with hψ
  have hu₀ : ψ x₀ ∈ ψ.target := ψ.map_source hi
  have hsx : ψ.symm (ψ x₀) = x₀ := ψ.left_inv hi
  have hWm : ∀ᶠ u in nhds (ψ x₀), u ∈ ψ.target ∧ ψ.symm u ∈ W := by
    have h1 := ψ.open_target.mem_nhds hu₀
    have h2 : ∀ᶠ u in nhds (ψ x₀), ψ.symm u ∈ W :=
      (ψ.continuousAt_symm hu₀).eventually_mem (hW.mem_nhds (by rw [hsx]; exact hx₀W))
    exact Filter.Eventually.and h1 h2
  have hHan : ∀ a b, AnalyticAt ℂ (fun u => H (ψ.symm u) a b) (ψ x₀) := fun a b =>
    hH a b i (ψ x₀) ⟨hu₀, by show ψ.symm (ψ x₀) ∈ W; rw [hsx]; exact hx₀W⟩
  obtain ⟨b, a₀, hb, ha₀, ha₁, hfr⟩ := frame N e (fun u => H (ψ.symm u)) (ψ x₀) hHan
    (by simpa only [hsx] using (hHd x₀ hx₀W).2)
  obtain ⟨c₁, hc₁, hbase⟩ := base_grad BM R.A pr hp i x₀ hi
  obtain ⟨c₂, hc₂, hrest⟩ := rest e R.X R.A i x₀ W D
    (fun y' => Real.log ((fsHerm ιk fun k => M.dy p (κ k)).h (R.lift x₀ y'))) hW hx₀W hi hD hDne
    (fun j' => ((hPot.1 x₀) j').mono (fun w hw => ⟨hw.1, hWU hw.2⟩))
  have hall := hWm.and (hfr.and (hbase.and hrest))
  obtain ⟨t, ht, htO, hut⟩ := eventually_nhds_iff.1 hall
  have hclosed : IsClosed (bdry BM.s) :=
    GlobalTheory.CompanionTheory.Ar.PB.CWeight.isClosed_bdry_of_isSection n BM.Rb.X BM.Rb.A BM.L BM.s BM.sec
  set b' := b + c₁ with hb'
  have hb'1 : 1 ≤ b' := by rw [hb']; linarith
  set Tc : ℝ := 3 * (N : ℝ) ^ 4 * b' ^ 3 / a₀ with hTc
  have hTc0 : 0 ≤ Tc := by rw [hTc]; positivity
  refine ⟨ψ, ψ.source ∩ ψ ⁻¹' t, 2 * Tc + c₂ + 4 * |BM.Cst|, fun j' => ⟨R.A.holo j' i, R.A.holo i j'⟩,
    ψ.isOpen_inter_preimage htO, ⟨hi, hut⟩, Set.inter_subset_left, ?_⟩
  rintro x' ⟨hx's, hx't⟩ hbd
  have hxs : ψ.symm (ψ x') = x' := ψ.left_inv hx's
  have hprb : pr x' ∉ bdry BM.s := hbd
  set u := ψ x' with hu
  have hut' := ht u hx't
  have hprc : ContinuousAt (fun y => pr (ψ.symm y)) u :=
    hp.1.continuousAt.comp (ψ.continuousAt_symm hut'.1.1)
  have hnb : ∀ᶠ y in nhds u, pr (ψ.symm y) ∉ bdry BM.s :=
    hprc.eventually_mem (hclosed.isOpen_compl.mem_nhds (by
      show pr (ψ.symm u) ∉ bdry BM.s
      rw [hxs]; exact hprb))
  have hnt : ∀ᶠ y in nhds u, y ∈ t := htO.mem_nhds hx't
  have hxW : x' ∈ W := by simpa only [hxs] using hut'.1.2
  have hxO : pr x' ∈ BM.O l \ bdry BM.s := ⟨hWO _ hxW, hprb⟩
  have hxO' : pr (ψ.symm u) ∈ BM.O l \ bdry BM.s := by rw [hxs]; exact hxO
  set r := rW BM.L BM.s (pr x') with hr
  have hr1 : 1 ≤ r := one_le_rW BM _
  have hexp : 1 ≤ Real.exp (r / 2) := Real.one_le_exp (by linarith)
  set Gt : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ := fun y => BM.G l p.1 (pr (ψ.symm y)) with hGt
  have hGu : Gt u = BM.G l p.1 (pr x') := by simp only [hGt, hxs]
  have hGd : ∀ a c, DifferentiableAt ℝ (fun y => Gt y a c) u := fun a c =>
    (hut'.2.2.1 l p.1 a c hxO').1
  have hGb : ∀ a c, ‖fderiv ℝ (fun y => Gt y a c) u‖ ≤ b' * r ^ |BM.Cst| * Real.exp (r / 2) := fun a c => by
    have h := (hut'.2.2.1 l p.1 a c hxO').2
    rw [hxs] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_) (Real.exp_pos _).le)
    · rw [hb']; linarith
    · exact Real.rpow_nonneg (by linarith) _
  have hpos : ∀ᶠ y in nhds u, (Gt y).PosDef ∧ pr (ψ.symm y) ∉ bdry BM.s ∧ y ∈ t := by
    filter_upwards [hnb, hnt] with y hy hyt
    exact ⟨(BM.G_pos l p.1 _ ⟨hWO _ (ht y hyt).1.2, hy⟩).2, hy, hyt⟩
  have hsz := BM.size l p.1 (pr x') hxO

  have hterm : ∀ (S : Finset (Fin N)) (A : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ),
      (∀ a c, DifferentiableAt ℝ (fun y => A y a c) u) → (∀ᶠ y in nhds u, (A y).det ≠ 0) →
      (∀ a c, ‖A u a c‖ ≤ b' ∧ ‖fderiv ℝ (fun y => A y a c) u‖ ≤ b') →
      ((A u)ᴴ * A u - (a₀ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef →
      DifferentiableAt ℝ (fun y => Real.log ((A y * selM S)ᴴ * Gt y * (A y * selM S)).det.re) u ∧
      ‖fderiv ℝ (fun y => Real.log ((A y * selM S)ᴴ * Gt y * (A y * selM S)).det.re) u‖ ≤
        Tc * r ^ (4 * |BM.Cst|) * Real.exp (r / 2) := by
    intro S A h1 h2 h3 h4
    have := gramterm N S (Fin e → ℂ) Gt A u b' a₀ BM.Cst r hb'1 ha₀ hr1 hGd h1
      (hpos.and h2 |>.mono fun y hy => ⟨hy.1.1, hy.2⟩) (by rw [hGu]; exact hsz.1) (by rw [hGu]; exact hsz.2)
      hGb h3 h4
    refine ⟨this.1, this.2.trans (le_of_eq ?_)⟩
    rw [hTc]; ring
  set T := Tc * r ^ (4 * |BM.Cst|) * Real.exp (r / 2) with hT
  have hT0 : 0 ≤ T := by rw [hT]; have : 0 ≤ r ^ (4 * |BM.Cst|) := Real.rpow_nonneg (by linarith) _; positivity
  have hone : ∀ S : Finset (Fin N), DifferentiableAt ℝ (fun y => Real.log ((selM S)ᴴ * Gt y * selM S).det.re) u ∧
      ‖fderiv ℝ (fun y => Real.log ((selM S)ᴴ * Gt y * selM S).det.re) u‖ ≤ T := by
    intro S
    have h := hterm S (fun _ => 1) (fun a c => differentiableAt_const _) (by simp)
      (fun a c => ⟨?_, by simpa using (by linarith : (0 : ℝ) ≤ b')⟩) ?_
    · simpa only [Matrix.one_mul] using h
    · rw [Matrix.one_apply]
      split_ifs <;> simp <;> linarith
    · have e1 : ((1 : Matrix (Fin N) (Fin N) ℂ)ᴴ * 1 - (a₀ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
          ((1 - a₀ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        simp [sub_smul]
      rw [e1]
      exact Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 ha₁)
  have hHt := hterm (stepCols N j p.2) (fun y => H (ψ.symm y))
    (fun a c => (hut'.2.1.1 a c).1)
    (by filter_upwards [hnt] with y hy using (hHd _ (ht y hy).1.2).2)
    (fun a c => ⟨(hut'.2.1.1 a c).2.1.trans (by rw [hb']; linarith),
      (hut'.2.1.1 a c).2.2.trans (by rw [hb']; linarith)⟩)
    hut'.2.1.2
  have t₁ := ite_term (j ≤ (p.2 : ℕ) + 1) _ u T hT0 (fun _ => hone (wIdx N j))
  have t₂ := ite_term ((p.2 : ℕ) + 1 = N) _ u T hT0 (fun _ => hone (omIdx N j))
  have t₃ := ite_term (IsProperStep N j p.2) _ u T hT0 (fun _ => hHt)
  have hB := hut'.2.2.2
  have heq : (stepPh M BM p v R pr ∘ ψ.symm) =ᶠ[nhds u] fun y =>
      (1 / 2) * ((if j ≤ (p.2 : ℕ) + 1 then Real.log ((selM (wIdx N j))ᴴ * Gt y * selM (wIdx N j)).det.re else 0) +
        (if (p.2 : ℕ) + 1 = N then Real.log ((selM (omIdx N j))ᴴ * Gt y * selM (omIdx N j)).det.re else 0) +
        (if IsProperStep N j p.2 then Real.log ((H (ψ.symm y) * selM (stepCols N j p.2))ᴴ * Gt y * (H (ψ.symm y) * selM (stepCols N j p.2))).det.re else 0)) +
      (Real.log ‖D (ψ.symm y)‖ - Real.log ((fsHerm ιk fun k => M.dy p (κ k)).h (R.lift x₀ (ψ.symm y)))) := by
    filter_upwards [hpos] with y hy
    have hf := hform (ψ.symm y) (ht y hy.2.2).1.2 hy.2.1
    have hg := (GramPot.blockPot_eq_gram N j p.2 (BM.G l p.1 (pr (ψ.symm y))) (H (ψ.symm y))).2.2 hy.1
    rw [hg] at hf
    show stepPh M BM p v R pr (ψ.symm y) = _
    simp only [hGt]
    linarith
  rw [heq.fderiv_eq]
  refine (norm_fderiv_comb _ _ _ _ u T c₂ t₁ t₂ t₃ hB).trans ?_
  have hfin := final_arith (2 * Tc) c₂ |BM.Cst| r (Real.exp (r / 2)) (by positivity) hc₂ (abs_nonneg _) hr1 hexp
  have e2 : 2 * T = 2 * Tc * r ^ (4 * |BM.Cst|) * Real.exp (r / 2) := by rw [hT]; ring
  rw [e2]
  exact hfin
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
