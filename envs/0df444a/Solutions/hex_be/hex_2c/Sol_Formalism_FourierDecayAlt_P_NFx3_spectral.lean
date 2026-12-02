-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.spectral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T22:54:46.690828+00:00
-- url     : https://prove2.me/submissions/83d0c030-6dfa-415c-8267-53a3e39c30db

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_1d.hex_c4.Thm_Formalism_FourierDecayAlt_P_NFx3_exists_sep
import Theorems.hex_f1.hex_d4.Thm_Formalism_FourierDecayAlt_P_NFx3_lag_slice
import Theorems.hex_c4.hex_2b.Thm_Formalism_FourierDecayAlt_P_NFx3_end_ext_dom
import Theorems.hex_6f.hex_dc.Thm_Formalism_FourierDecayAlt_P_NFx3_aeval_commute
import Theorems.hex_de.hex_cf.Thm_Formalism_FourierDecayAlt_P_NFx3_coe_fsum
import Theorems.hex_47.hex_2d.Thm_Formalism_FourierDecayAlt_P_NFx3_coe_smulEnd
import Theorems.hex_73.hex_43.Thm_Formalism_FourierDecayAlt_P_NFx3_ll_fsum
import Theorems.hex_40.hex_9c.Thm_Formalism_FourierDecayAlt_P_NFx3_dec_of
import Theorems.hex_9b.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx2_ll_tL
import Theorems.hex_5b.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_Dp_open
import Theorems.hex_2e.hex_9e.Thm_Formalism_QuantumDeterminants_linOps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
  [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ}
  {π : Mx P.k P.r → (Wp →L[ℂ] Wp)} {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)}

theorem solution (hT22 : RadialDecompositionSpectral) (hTy : M.TyComplete) (hpl : IsPlace P z z' π π')
    (Xo : ActualOps P.k P.r z z' π π')
    (hop : ∀ Y l i, Commute (Xo.t Y 1 1) (Xo.op l i)) (hfn : ∀ Y j, Commute (Xo.t Y 1 1) (Xo.fn j)) :
    ∃ Pj : M.Ty P → Module.End ℂ (RadSp P.k P.r z z' π π'),
      (∑ ρ, Pj ρ = 1) ∧ (∀ ρ σ, Pj ρ * Pj σ = if ρ = σ then Pj ρ else 0) ∧
      (∀ Y, Xo.t Y 1 1 = Xo.fn 4 * ∑ ρ, M.xC P ρ Y • Pj ρ) ∧
      (∀ ρ l i, Commute (Pj ρ) (Xo.op l i)) ∧ (∀ ρ j, Commute (Pj ρ) (Xo.fn j)) := by
--EXTRA--
  obtain ⟨Y0, hsep⟩ := Formalism.FourierDecayAlt.P.NFx3.exists_sep P hpl.1 hTy
  set x : M.Ty P → ℂ := fun ρ => M.xC P ρ Y0 with hxdef
  set T := Xo.fn 5 * Xo.t Y0 1 1 with hTdef
  have hDo : IsOpen (Qx5.Dp P.k P.r z z') := Formalism.FourierDecayAlt.P.Qx8.Dp_open P.k P.r z z'
  have hDom : ∀ {c : Fin P.r → ℂ} {g : Mx P.k P.r}, c ∈ OmX P.r → g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z' →
      (c, g) ∈ DomR P.k P.r z z' := fun hc hg => ⟨hc, hg.1, hg.2⟩
  -- slices of the projections
  have hslice : ∀ (Φ : RadSp P.k P.r z z' π π') {c : Fin P.r → ℂ} (hc : c ∈ OmX P.r) (dec : M.Ty P → Mx P.k P.r → (Wq →L[ℂ] Wp))
      (hsm : ∀ σ, SmoothLev P.k P.r (Fin.last P.r) (Qx5.Dp P.k P.r z z') (dec σ))
      (hev : ∀ σ, ∀ g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z',
        tL P.k P.r z z' (Fin.last P.r) Y0 1 1 (dec σ) g = ((GGl P.k P.r z z' g : ℂ) * x σ) • dec σ g)
      (a : M.Ty P → ℂ)
      (hΨ : ∀ g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z', (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = ∑ σ, a σ • dec σ g)
      (ρ : M.Ty P) {g : Mx P.k P.r} (hg : g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z'),
      ((Polynomial.aeval T (lag x ρ) Φ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) c g = a ρ • dec ρ g :=
    fun Φ c hc dec hsm hev a hΨ ρ g hg =>
      Formalism.FourierDecayAlt.P.NFx3.lag_slice Xo Y0 x hsep hc dec hsm hev Φ a hΨ ρ hg
  -- decomposition of any Φ along a slice
  have hdec := fun (Φ : RadSp P.k P.r z z' π π') {c : Fin P.r → ℂ} (hc : c ∈ OmX P.r) =>
    Formalism.FourierDecayAlt.P.NFx3.dec_of hT22 hpl Φ hc
  have hff : ∀ j j', Commute (Xo.fn j) (Xo.fn j') := by
    intro j j'
    show Xo.fn j * Xo.fn j' = Xo.fn j' * Xo.fn j
    apply Formalism.FourierDecayAlt.P.NFx3.end_ext_dom
    intro Φ c hc g hg
    simp only [Module.End.mul_apply]
    rw [Xo.fn_apply j _ (c, g) (hDom hc hg), Xo.fn_apply j' _ (c, g) (hDom hc hg),
      Xo.fn_apply j' _ (c, g) (hDom hc hg), Xo.fn_apply j _ (c, g) (hDom hc hg), smul_comm]
  have hWS : ∀ (Φ : RadSp P.k P.r z z' π π') {g : Mx P.k P.r}, g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z' →
      (fun c' => (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c' g) ∈ WSm P.r (Wq →L[ℂ] Wp) := by
    intro Φ g hg
    refine ⟨?_, fun c' hc' => Φ.2.1 (c', g) (fun h => hc' h.1)⟩
    intro c₀ hc₀
    letI : NormedAddCommGroup (Mx P.k P.r) := Matrix.normedAddCommGroup
    letI : NormedSpace ℝ (Mx P.k P.r) := Matrix.normedSpace
    obtain ⟨U, F, hU, hx0, hF, hΦF⟩ := Φ.2.2.1 (c₀, g) (hDom hc₀ hg)
    have he : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun c' : Fin P.r → ℂ => (c', g)) := contDiff_id.prodMk contDiff_const
    have hFa : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F (c₀, g) := hF.contDiffAt (hU.mem_nhds hx0)
    have hcomp : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun c' => F (c', g)) c₀ := hFa.comp c₀ he.contDiffAt
    have hev : (fun c' => (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c' g) =ᶠ[nhds c₀] fun c' => F (c', g) := by
      have hopen : IsOpen ((fun c' : Fin P.r → ℂ => (c', g)) ⁻¹' U) := hU.preimage he.continuous
      filter_upwards [hopen.mem_nhds hx0] with c' hc'
      exact hΦF (c', g) hc' hg.1
    exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt
  have hfo : ∀ l i, Commute (Xo.fn 5) (Xo.op l i) := by
    intro l i
    show Xo.fn 5 * Xo.op l i = Xo.op l i * Xo.fn 5
    apply Formalism.FourierDecayAlt.P.NFx3.end_ext_dom
    intro Φ c hc g hg
    simp only [Module.End.mul_apply]
    rw [Xo.fn_apply 5 _ (c, g) (hDom hc hg), Xo.op_apply, Xo.op_apply]
    have hfun : (fun c' => ((Xo.fn 5 Φ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) c' g) =
        fnVal P.k P.r z z' 5 g • (fun c' => (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c' g) := by
      funext c'
      by_cases hc' : c' ∈ OmX P.r
      · rw [Xo.fn_apply 5 _ (c', g) (hDom hc' hg)]; rfl
      · rw [(Xo.fn 5 Φ).2.1 (c', g) (fun h => hc' h.1), Pi.smul_apply, Φ.2.1 (c', g) (fun h => hc' h.1), smul_zero]
    show fnVal P.k P.r z z' 5 g • opL l i (fun c' => (Φ : Fn P.k P.r (Wq →L[ℂ] Wp)) c' g) c =
      opL l i (fun c' => ((Xo.fn 5 Φ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) c' g) c
    rw [hfun, (Formalism.QuantumDeterminants.linOps P.r (Wq →L[ℂ] Wp) l i _ _ (fnVal P.k P.r z z' 5 g)
      (hWS Φ hg) (hWS Φ hg)).2]
    rfl
  refine ⟨fun ρ => Polynomial.aeval T (lag x ρ), ?_, ?_, ?_, ?_, ?_⟩
  · apply Formalism.FourierDecayAlt.P.NFx3.end_ext_dom
    intro Φ c hc g hg
    obtain ⟨dec, hsm, hsum, hev⟩ := hdec Φ hc
    rw [Formalism.FourierDecayAlt.P.NFx3.coe_fsum, Module.End.one_apply, hsum g hg]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    exact hslice Φ hc dec hsm (fun σ g hg => hev σ Y0 g hg) (fun _ => 1) hsum ρ hg
  · intro ρ σ
    apply Formalism.FourierDecayAlt.P.NFx3.end_ext_dom
    intro Φ c hc g hg
    obtain ⟨dec, hsm, hsum, hev⟩ := hdec Φ hc
    have hev0 : ∀ σ, ∀ g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z',
        tL P.k P.r z z' (Fin.last P.r) Y0 1 1 (dec σ) g = ((GGl P.k P.r z z' g : ℂ) * x σ) • dec σ g :=
      fun σ g hg => hev σ Y0 g hg
    have hσ : ∀ g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z',
        ((Polynomial.aeval T (lag x σ) Φ : RadSp P.k P.r z z' π π') : Fn P.k P.r (Wq →L[ℂ] Wp)) c g =
          ∑ τ, (if τ = σ then (1 : ℂ) else 0) • dec τ g := by
      intro g hg
      rw [hslice Φ hc dec hsm hev0 (fun _ => 1) hsum σ hg]
      simp
    rw [Module.End.mul_apply, hslice _ hc dec hsm hev0 _ hσ ρ hg]
    split_ifs with h
    · subst h; rw [hslice Φ hc dec hsm hev0 (fun _ => 1) hsum ρ hg]
    · simp
  · intro Y
    apply Formalism.FourierDecayAlt.P.NFx3.end_ext_dom
    intro Φ c hc g hg
    obtain ⟨dec, hsm, hsum, hev⟩ := hdec Φ hc
    have hev0 : ∀ σ, ∀ g ∈ Glev P.k P.r (Fin.last P.r) ∩ Qx5.Dp P.k P.r z z',
        tL P.k P.r z z' (Fin.last P.r) Y0 1 1 (dec σ) g = ((GGl P.k P.r z z' g : ℂ) * x σ) • dec σ g :=
      fun σ g hg => hev σ Y0 g hg
    have hLL := Formalism.FourierDecayAlt.P.Qx2.ll_tL (E := Wq →L[ℂ] Wp) (i := Fin.last P.r) hDo z z' Y 1 1
    rw [Xo.t_apply Y 1 1 Φ (c, g) (hDom hc hg)]
    rw [hLL.loc _ (fun y => ∑ σ, (1 : ℂ) • dec σ y) (fun y hy => hsum y hy) g hg,
      Formalism.FourierDecayAlt.P.NFx3.ll_fsum hLL Finset.univ (fun _ => 1) dec hsm hg]
    rw [Module.End.mul_apply, Xo.fn_apply 4 _ (c, g) (hDom hc hg), Formalism.FourierDecayAlt.P.NFx3.coe_fsum]
    simp_rw [Formalism.FourierDecayAlt.P.NFx3.coe_smulEnd]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hslice Φ hc dec hsm hev0 (fun _ => 1) hsum ρ hg, hev ρ Y g hg]
    simp only [one_smul, smul_smul, fnVal]
    ring_nf
  · intro ρ l i
    exact Formalism.FourierDecayAlt.P.NFx3.aeval_commute ((hfo l i).mul_left (hop Y0 l i)) _
  · intro ρ j
    exact Formalism.FourierDecayAlt.P.NFx3.aeval_commute ((hff 5 j).mul_left (hfn Y0 j)) _

