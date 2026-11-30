-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens.dens_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:16:47.588794+00:00
-- url     : https://prove2.me/submissions/d30135d4-64c3-4c58-b81c-949a3e240b68

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalytic
import Definitions.hex_e1.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricVectorLogResolution
import Theorems.hex_56.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Dens_exists_good_param
import Theorems.hex_a6.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Dens_exists_off_bdry
import Theorems.hex_46.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_PB_HoloLift_holo_of_analytic_lift
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_00.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_orbit_symm
import Theorems.hex_40.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_orbit_trans
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n : ℕ) (BM : BaseMetric M n) (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (P' J' : Ideal (MRing ι')) (e : ℕ) (R' : AnLogRes P' J' e), J' = ⊤ → ∀ (l : Fin BM.q) (vec : BM.Rb.X → (Ψ → Matrix (Fin N) (Fin N) ℂ) → (Σ k, ι' k) → ℂ) (T : Ψ → Matrix (Fin N) (Fin N) ℂ), (∀ τ', IsLowerUni (T τ')) → (∀ (m : ℕ) (V : Set (Fin m → ℂ)) (bp : (Fin m → ℂ) → BM.Rb.X) (hh : Ψ → (Fin m → ℂ) → Matrix (Fin N) (Fin N) ℂ), IsOpen V → ContinuousOn bp V → (∀ k, AnalyticOnNhd ℂ (BM.Rb.A.chart k ∘ bp) (V ∩ bp ⁻¹' (BM.Rb.A.chart k).source)) → (∀ u ∈ V, bp u ∈ BM.O l) → (∀ τ' r s, AnalyticOnNhd ℂ (fun u => hh τ' u r s) V) → (∀ u ∈ V, ∀ τ', IsBlockDiag j (hh τ' u) ∧ (hh τ' u).det ≠ 0) → ∀ q, AnalyticOnNhd ℂ (fun u => vec (bp u) (fun τ' => hh τ' u) q) V) → (∀ b ∈ BM.O l, ∀ h : Ψ → Matrix (Fin N) (Fin N) ℂ, (∀ τ', IsBlockDiag j (h τ') ∧ (h τ').det ≠ 0) → vec b h ∈ mcPts P') → ∀ (x : R'.X), ∀ b ∈ BM.O l, ∀ h₀ : Ψ → Matrix (Fin N) (Fin N) ℂ, (∀ τ', IsBlockDiag j (h₀ τ') ∧ (h₀ τ').det ≠ 0) → SameOrbit (R'.lift x x) (vec b h₀) → ∀ V, IsOpen V → x ∈ V → ∃ x' ∈ V, ∃ b' ∈ BM.O l \ bdry BM.s, ∃ h' : Ψ → Matrix (Fin N) (Fin N) ℂ, (∀ τ', IsBlockDiag j (h' τ') ∧ (h' τ').det ≠ 0) ∧ SameOrbit (R'.lift x' x') (vec b' h') ∧ ∀ (τ' : Ψ) (i : Fin N), IsProperStep N j i → minorIJ (h' τ') (stepCols N j i) (stepCols N j i) ≠ 0 ∧ minorIJ (h' τ' * T τ') (stepCols N j i) (stepCols N j i) ≠ 0 := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n BM K' _ ι' _ P' J' e R' hJ l vec T hT hAn hMem x b hb h₀ hh₀ hx V hV hxV
  subst hJ
  obtain ⟨kb, hkb⟩ := BM.Rb.A.cover b
  have hnot : ∀ z, z ∉ mcPts (⊤ : Ideal (MRing ι')) := by
    intro z hz
    have := hz.2 1 trivial
    simp at this
  let tl : (Fin (n + 1) → ℂ) →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have htl : ∀ u, tl u = Fin.tail u := fun u => rfl
  let c := BM.Rb.A.chart kb
  let bp : (Fin (n + 1) → ℂ) → BM.Rb.X := fun u => c.symm (Fin.tail u)
  let hh : Ψ → (Fin (n + 1) → ℂ) → Matrix (Fin N) (Fin N) ℂ := fun τ' u => hline h₀ (u 0) τ'
  let V₀ : Set (Fin (n + 1) → ℂ) := {u | Fin.tail u ∈ c.target ∧ bp u ∈ BM.O l ∧ ∀ τ', (hh τ' u).det ≠ 0}
  have hc0 : Continuous fun u : Fin (n + 1) → ℂ => u 0 := continuous_apply 0
  have hV₀ : IsOpen V₀ := by
    have h1 : IsOpen (tl ⁻¹' (c.target ∩ c.symm ⁻¹' BM.O l)) :=
      (c.isOpen_inter_preimage_symm (BM.O_open l)).preimage tl.continuous
    have h2 : IsOpen (⋂ τ' : Ψ, {u : Fin (n + 1) → ℂ | (hh τ' u).det ≠ 0}) := by
      refine isOpen_iInter_of_finite fun τ' => ?_
      have hcm : Continuous fun u : Fin (n + 1) → ℂ => hh τ' u := by
        refine continuous_matrix fun r s => ?_
        show Continuous fun u : Fin (n + 1) → ℂ => ((1 - u 0) • h₀ τ' + u 0 • (1 : Matrix (Fin N) (Fin N) ℂ)) r s
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        fun_prop
      exact isOpen_ne_fun hcm.matrix_det continuous_const
    convert h1.inter h2 using 1
    ext u
    simp only [V₀, bp, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, htl, and_assoc]
  have hbpc : ContinuousOn bp V₀ := by
    refine c.continuousOn_symm.comp tl.continuous.continuousOn fun u hu => hu.1
  have hchart : ∀ k, AnalyticOnNhd ℂ (BM.Rb.A.chart k ∘ bp) (V₀ ∩ bp ⁻¹' (BM.Rb.A.chart k).source) := by
    intro k u hu
    exact AnalyticAt.comp (g := BM.Rb.A.chart k ∘ c.symm) (f := tl)
      (BM.Rb.A.holo kb k _ ⟨hu.1.1, hu.2⟩) (tl.analyticAt u)
  have hentries : ∀ τ' r s, AnalyticOnNhd ℂ (fun u => hh τ' u r s) V₀ := by
    intro τ' r s u _
    have hp : AnalyticAt ℂ (fun u : Fin (n + 1) → ℂ => u 0) u :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) 0).analyticAt u
    show AnalyticAt ℂ (fun u : Fin (n + 1) → ℂ => ((1 - u 0) • h₀ τ' + u 0 • (1 : Matrix (Fin N) (Fin N) ℂ)) r s) u
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((analyticAt_const.sub hp).mul analyticAt_const).add (hp.mul analyticAt_const)
  have hbd : ∀ u ∈ V₀, ∀ τ', IsBlockDiag j (hh τ' u) ∧ (hh τ' u).det ≠ 0 := by
    intro u hu τ'
    refine ⟨fun r s hrs => ?_, hu.2.2 τ'⟩
    have hne : r ≠ s := by
      rintro rfl
      exact hrs Iff.rfl
    show ((1 - u 0) • h₀ τ' + u 0 • (1 : Matrix (Fin N) (Fin N) ℂ)) r s = 0
    simp [Matrix.add_apply, Matrix.smul_apply, (hh₀ τ').1 r s hrs, Matrix.one_apply_ne hne]
  let μ : (Fin (n + 1) → ℂ) → (Σ k, ι' k) → ℂ := fun u => vec (bp u) fun τ' => hh τ' u
  have hμ : ∀ q, AnalyticOnNhd ℂ (fun u => μ u q) V₀ :=
    hAn (n + 1) V₀ bp hh hV₀ hbpc hchart (fun u hu => hu.2.1) hentries hbd
  have hex : ∀ u, ∃ z : R'.X, u ∈ V₀ → SameOrbit (R'.lift z z) (μ u) := by
    intro u
    by_cases hu : u ∈ V₀
    · obtain ⟨z, hz⟩ := R'.surj (μ u) (hMem (bp u) hu.2.1 _ (hbd u hu)) (hnot _)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨x, fun h => absurd h hu⟩
  choose g hg using hex
  have hgc : ContinuousOn g V₀ :=
    (HoloLift.holo_of_analytic_lift K' ι' P' ⊤ e (n + 1) R' rfl V₀ μ g hV₀ hμ hg).1
  let u₀ : Fin (n + 1) → ℂ := Fin.cons 0 (c b)
  have ht₀ : Fin.tail u₀ = c b := Fin.tail_cons _ _
  have hz₀ : u₀ 0 = 0 := Fin.cons_zero _ _
  have hb₀ : bp u₀ = b := by
    show c.symm (Fin.tail u₀) = b
    rw [ht₀]
    exact c.left_inv hkb
  have hhh₀ : (fun τ' => hh τ' u₀) = h₀ := by
    funext τ'
    show hline h₀ (u₀ 0) τ' = h₀ τ'
    rw [hz₀]
    simp [hline]
  have hu₀ : u₀ ∈ V₀ := by
    refine ⟨?_, ?_, fun τ' => ?_⟩
    · rw [ht₀]
      exact c.map_source hkb
    · rw [hb₀]
      exact hb
    · have : hh τ' u₀ = h₀ τ' := congrFun hhh₀ τ'
      rw [this]
      exact (hh₀ τ').2
  have hgx : g u₀ = x := by
    refine R'.inj _ _ (hnot _) (orbit_trans (hg u₀ hu₀) ?_)
    have : μ u₀ = vec b h₀ := by
      show vec (bp u₀) (fun τ' => hh τ' u₀) = _
      rw [hb₀, hhh₀]
    rw [this]
    exact orbit_symm hx
  have hW : IsOpen (V₀ ∩ g ⁻¹' V) := hgc.isOpen_inter_preimage hV₀ hV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW u₀ ⟨hu₀, by
    show g u₀ ∈ V
    rw [hgx]
    exact hxV⟩
  have hO' : IsOpen (c.source ∩ c ⁻¹' Metric.ball (c b) ε) := c.isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨p, ⟨hps, hpb⟩, hpoff⟩ := exists_off_bdry BM hO' ⟨b, hkb, Metric.mem_ball_self hε⟩
  obtain ⟨s, hs, hgood⟩ := exists_good_param h₀ T hT (fun i => stepCols N j i) hε
  let u : Fin (n + 1) → ℂ := Fin.cons s (c p)
  have htu : Fin.tail u = c p := Fin.tail_cons _ _
  have hzu : u 0 = s := Fin.cons_zero _ _
  have hbu : bp u = p := by
    show c.symm (Fin.tail u) = p
    rw [htu]
    exact c.left_inv hps
  have hmem : u ∈ Metric.ball u₀ ε := by
    refine Metric.mem_ball.2 ((dist_pi_lt_iff hε).2 fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hzu, hz₀, dist_zero_right]
      exact hs
    · have h1 : u i.succ = c p i := Fin.cons_succ _ _ _
      have h2 : u₀ i.succ = c b i := Fin.cons_succ _ _ _
      rw [h1, h2]
      exact lt_of_le_of_lt (dist_le_pi_dist _ _ i) (Metric.mem_ball.1 hpb)
  obtain ⟨huV, hugV⟩ := hball hmem
  refine ⟨g u, hugV, p, ⟨hbu ▸ huV.2.1, hpoff⟩, fun τ' => hh τ' u, hbd u huV, ?_, ?_⟩
  · have := hg u huV
    rw [show μ u = vec p (fun τ' => hh τ' u) from by
      show vec (bp u) _ = _
      rw [hbu]] at this
    exact this
  · intro τ' i _
    have := hgood τ' i
    rw [← hzu] at this
    exact this
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Dens
