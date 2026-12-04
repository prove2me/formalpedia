-- Prove2me | solution 1 for RoughSurfaceScattering.layer_ansatz_tsp_limits
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T14:23:15.944171+00:00
-- url     : https://prove2.me/submissions/61835a72-5ff9-40b5-bf80-5ea434afaa96
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_cb.hex_b1.Thm_RoughSurfaceScattering_layer_ansatz_upper_props
import Theorems.hex_e3.hex_5f.Thm_RoughSurfaceScattering_layer_ansatz_lower_props
import Theorems.hex_d6.hex_36.Thm_RoughSurfaceScattering_layer_ansatz_normal_limits

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

lemma lat_line_cont (s : ℝ) (c : ℝ) : Continuous fun ε : ℝ => (pt s (c + ε) : R2) := by
  have : (fun ε : ℝ => (pt s (c + ε) : R2)) = fun ε => s • pt 1 0 + (c + ε) • pt 0 1 := by
    funext ε; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop

lemma lat_nebot (f : ℝ → ℝ) (s : ℝ) (S : Set R2) (σ : ℝ)
    (hS : ∀ ε : ℝ, 0 < ε → (pt s (f s + σ * ε) : R2) ∈ S) : (𝓝[S] (gpt f s)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have hc : Continuous fun ε : ℝ => (pt s (f s + σ * ε) : R2) := by
    have := (lat_line_cont s (f s)).comp (continuous_const.mul continuous_id (f := fun ε : ℝ => σ))
    simpa [Function.comp_def] using this
  have ht : Tendsto (fun ε : ℝ => (pt s (f s + σ * ε) : R2)) (𝓝[>] 0) (𝓝 (gpt f s)) := by
    have := hc.tendsto 0
    simp only [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => hS ε hε)

/-- Identification of the boundary value of a `C¹` extension with the one-sided limit of the
derivative of a function `P` that agrees with `u` on an open side `D`. -/
lemma lat_bdry_deriv (D Sstrip W : Set R2) (u P : R2 → ℂ) (Du : R2 → (R2 →L[ℝ] ℂ)) (x0 v : R2)
    (a : ℂ) (hD : IsOpen D) (hW : IsOpen W) (hx0W : x0 ∈ W) (hDW : D ∩ W ⊆ Sstrip)
    (hx0 : x0 ∈ Sstrip) (hne : (𝓝[D] x0).NeBot)
    (hC1 : IsC1On Sstrip u Du) (huP : ∀ x ∈ D, u x = P x)
    (ha : Tendsto (fun x => fderiv ℝ P x v) (𝓝[D] x0) (𝓝 a)) : Du x0 v = a := by
  have hcont : Tendsto Du (𝓝[Sstrip] x0) (𝓝 (Du x0)) := hC1.2.1 x0 hx0
  have hmem : Sstrip ∈ 𝓝[D] x0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hx0W)]
      with x hx1 hx2
    exact hDW ⟨hx1, hx2⟩
  have h1 : Tendsto Du (𝓝[D] x0) (𝓝 (Du x0)) := hcont.mono_left (nhdsWithin_le_of_mem hmem)
  have h2 : Tendsto (fun x => Du x v) (𝓝[D] x0) (𝓝 (Du x0 v)) :=
    ((ContinuousLinearMap.apply ℝ ℂ v).continuous.tendsto _).comp h1
  have hev : ∀ᶠ x in 𝓝[D] x0, Du x v = fderiv ℝ P x v := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hx0W)]
      with x hx1 hx2
    have hint : x ∈ interior Sstrip :=
      interior_maximal hDW (hD.inter hW) ⟨hx1, hx2⟩
    have hder := hC1.2.2 x hint
    have heq : u =ᶠ[𝓝 x] P := by
      filter_upwards [hD.mem_nhds hx1] with y hy using huP y hy
    rw [← heq.fderiv_eq, hder.fderiv]
  exact tendsto_nhds_unique (h2.congr' hev) ha

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) (g1 g2 φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ)
    (hM : Mop f kp km μ hm hp φ ψ = (g1, g2)) :
    IsTSPSolution f kp km μ g1 g2
      (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2))
      (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x +
        (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))) := by
  obtain ⟨hU, hUf, Dup, hCDp, hBCp, hHp, ⟨Cp, hCp⟩, hRp⟩ :=
    layer_ansatz_upper_props f hf kp hpar.1 α hα0 hα1 hm hhm φ ψ hφ hψ
  obtain ⟨hL, hLf, Dum, hCDm, hBCm, hHm, ⟨Cm, hCm⟩, hRm⟩ :=
    layer_ansatz_lower_props f hf km μ hpar.2.1 hpar.2.2.1 α hα0 hα1 hp hhp φ ψ hφ hψ
  have hμ : 0 < μ := hpar.2.2.1
  have hc0 : Continuous fun x : R2 => x 0 := by fun_prop
  have hc1 : Continuous fun x : R2 => x 1 := by fun_prop
  have hfc : Continuous f := hf.1.continuous
  have hopenP : IsOpen (Dplus f) := isOpen_lt (hfc.comp hc0) hc1
  have hopenM : IsOpen (Dminus f) := isOpen_lt hc1 (hfc.comp hc0)
  have hbdd : ∃ Cf, ∀ t, |f t| ≤ Cf := hf.2.2.1
  obtain ⟨Cf, hCf⟩ := hbdd
  have hfsup : ∀ s, f s ≤ fsup f := fun s =>
    le_ciSup ⟨Cf, by rintro _ ⟨t, rfl⟩; exact (abs_le.mp (hCf t)).2⟩ s
  have hfinf : ∀ s, finf f ≤ f s := fun s =>
    ciInf_le ⟨-Cf, by rintro _ ⟨t, rfl⟩; exact (abs_le.mp (hCf t)).1⟩ s
  refine ⟨hU, hL, Dup, Dum, hUf, hLf, hCDp, hCDm, hBCp, hBCm, hHp, hHm, ?_, ?_, ?_, hRp, hRm⟩
  · -- first transmission condition: pure algebra with the operator `M`
    intro s
    have h1 := congrArg (fun p => p.1 s) hM
    simp only [Mop] at h1
    have e0 : (gpt f s : R2) 0 = s := by simp [gpt, pt]
    have e1 : (gpt f s : R2) 1 = f s := by simp [gpt, pt]
    simp only [e0, e1, lt_irrefl, if_false]
    have hd : ∀ k a σ (χ : ℝ → ℂ), doubleLayer f k a σ χ (gpt f s) =
        bdryInt f (dnyGam f (Gimp k a σ)) χ s := fun _ _ _ _ => rfl
    have hs : ∀ k a σ (χ : ℝ → ℂ), singleLayer f k a σ χ (gpt f s) =
        bdryInt f (kerGam f (Gimp k a σ)) χ s := fun _ _ _ _ => rfl
    rw [hd, hd, hs, hs, ← h1]
    have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    push_cast
    field_simp
    ring
  · -- second transmission condition: boundary values of the gradients are one-sided limits
    intro s
    have hg0 : (gpt f s : R2) 0 = s := by simp [gpt, pt]
    have hg1 : (gpt f s : R2) 1 = f s := by simp [gpt, pt]
    obtain ⟨a, b, ha, hb, hab⟩ :=
      layer_ansatz_normal_limits f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp φ ψ hφ hψ s
    have hneP : (𝓝[Dplus f] (gpt f s)).NeBot := lat_nebot f s _ 1 fun ε hε => by
      show f ((pt s (f s + 1 * ε) : R2) 0) < (pt s (f s + 1 * ε) : R2) 1
      simp [pt]; linarith
    have hneM : (𝓝[Dminus f] (gpt f s)).NeBot := lat_nebot f s _ (-1) fun ε hε => by
      show (pt s (f s + -1 * ε) : R2) 1 < f ((pt s (f s + -1 * ε) : R2) 0)
      simp [pt]; linarith
    have hA : Dup (gpt f s) (normal f s) = a := by
      refine lat_bdry_deriv (Dplus f) (stripPlus f hU) {x | x 1 < hU} _ _ Dup (gpt f s)
        (normal f s) a hopenP (isOpen_lt hc1 continuous_const) ?_ ?_ ?_ hneP hBCp.1 ?_ ha
      · show (gpt f s : R2) 1 < hU
        rw [hg1]; linarith [hfsup s]
      · rintro x ⟨hx1, hx2⟩
        exact ⟨subset_closure hx1, fun h => lt_asymm (show hU < x 1 from h) hx2⟩
      · refine ⟨mem_closure_iff_nhdsWithin_neBot.mpr hneP, fun h => ?_⟩
        have : hU < (gpt f s : R2) 1 := h
        rw [hg1] at this; linarith [hfsup s]
      · intro x hx
        have : f (x 0) < x 1 := hx
        simp only [if_pos this, add_zero]
    have hB : Dum (gpt f s) (normal f s) = b := by
      refine lat_bdry_deriv (Dminus f) (stripMinus f hL) {x | hL < x 1} _ _ Dum (gpt f s)
        (normal f s) b hopenM (isOpen_lt continuous_const hc1) ?_ ?_ ?_ hneM hBCm.1 ?_ hb
      · show hL < (gpt f s : R2) 1
        rw [hg1]; linarith [hfinf s]
      · rintro x ⟨hx1, hx2⟩
        exact ⟨subset_closure hx1, fun h => lt_asymm (show x 1 < hL from h) hx2⟩
      · refine ⟨mem_closure_iff_nhdsWithin_neBot.mpr hneM, fun h => ?_⟩
        have : (gpt f s : R2) 1 < hL := h
        rw [hg1] at this; linarith [hfinf s]
      · intro x hx
        have : x 1 < f (x 0) := hx
        simp only [if_pos this, add_zero]
    rw [hA, hB, hab]
    have h2 := congrArg (fun p => p.2 s) hM
    exact h2
  · -- decay condition with `β = 0`: both fields are bounded
    refine ⟨0, max Cp Cm, fun x hx => ?_, fun x hx => ?_⟩
    · rw [Real.rpow_zero, one_mul]; exact le_trans (hCp x hx) (le_max_left _ _)
    · rw [Real.rpow_zero, one_mul]; exact le_trans (hCm x hx) (le_max_right _ _)
