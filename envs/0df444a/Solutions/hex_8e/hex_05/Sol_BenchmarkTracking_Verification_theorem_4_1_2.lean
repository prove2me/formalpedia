-- Prove2me | solution 2 for BenchmarkTracking.Verification.theorem_4_1
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:04:51.745338+00:00
-- url     : https://prove2.me/submissions/4a0c6e46-b162-4a4c-bbfa-c69ca6c650f6

import Mathlib
import Definitions.hex_e6.hex_67.Def_SourceProof_7be8f6c16d4e97d51082b39d
import Definitions.hex_4d.hex_a4.Def_SourceProof_0129182f737e7ec760682fd7
import Definitions.hex_10.hex_21.Def_SourceProof_897f4468bda055e30d77d502
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE
import Definitions.hex_41.hex_d3.Def_BenchmarkTracking_Verification_Control

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification.Disproof41

/-! ### Part 1: the corner lemma -/

theorem uQ : UniqueDiffOn ℝ (Ici (0:ℝ) ×ˢ Ici (0:ℝ)) :=
  (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)

theorem cl_int_Q {x : ℝ × ℝ} (hx : x ∈ Ici (0:ℝ) ×ˢ Ici (0:ℝ)) :
    x ∈ closure (interior (Ici (0:ℝ) ×ˢ Ici (0:ℝ))) := by
  rw [interior_prod_eq, interior_Ici, closure_prod_eq, closure_Ioi]
  exact hx

theorem sec_r {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {r h : ℝ} (hh : 0 ≤ h)
    (hF : HasFDerivWithinAt F L (Ici 0 ×ˢ Ici 0) (r, h)) :
    HasDerivWithinAt (fun r' => F (r', h)) (L (1, 0)) (Ici 0) r := by
  have h1 : HasDerivWithinAt (fun r' : ℝ => (r', h)) ((1:ℝ), (0:ℝ)) (Ici 0) r :=
    (hasDerivWithinAt_id r _).prodMk (hasDerivWithinAt_const r _ h)
  exact hF.comp_hasDerivWithinAt r h1 (fun x hx => mk_mem_prod hx (mem_Ici.mpr hh))

theorem sec_h {F : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {r h : ℝ} (hr : 0 ≤ r)
    (hF : HasFDerivWithinAt F L (Ici 0 ×ˢ Ici 0) (r, h)) :
    HasDerivWithinAt (fun h' => F (r, h')) (L (0, 1)) (Ici 0) h := by
  have h1 : HasDerivWithinAt (fun h' : ℝ => (r, h')) ((0:ℝ), (1:ℝ)) (Ici 0) h :=
    (hasDerivWithinAt_const h _ r).prodMk (hasDerivWithinAt_id h _)
  exact hF.comp_hasDerivWithinAt h h1 (fun x hx => mk_mem_prod (mem_Ici.mpr hr) hx)

theorem sec_r_clm {G : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {L : ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ)} {r h : ℝ}
    (hh : 0 ≤ h) (hG : HasFDerivWithinAt G L (Ici 0 ×ˢ Ici 0) (r, h)) (v : ℝ × ℝ) :
    HasDerivWithinAt (fun r' => G (r', h) v) (L (1, 0) v) (Ici 0) r := by
  have h1 : HasDerivWithinAt (fun r' : ℝ => (r', h)) ((1:ℝ), (0:ℝ)) (Ici 0) r :=
    (hasDerivWithinAt_id r _).prodMk (hasDerivWithinAt_const r _ h)
  have h2 := hG.comp_hasDerivWithinAt r h1 (fun x hx => mk_mem_prod hx (mem_Ici.mpr hh))
  have h3 := h2.clm_apply (hasDerivWithinAt_const r (Ici 0) v)
  simpa using h3

theorem sec_h_clm {G : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {L : ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ)} {r h : ℝ}
    (hr : 0 ≤ r) (hG : HasFDerivWithinAt G L (Ici 0 ×ˢ Ici 0) (r, h)) (v : ℝ × ℝ) :
    HasDerivWithinAt (fun h' => G (r, h') v) (L (0, 1) v) (Ici 0) h := by
  have h1 : HasDerivWithinAt (fun h' : ℝ => (r, h')) ((0:ℝ), (1:ℝ)) (Ici 0) h :=
    (hasDerivWithinAt_const h _ r).prodMk (hasDerivWithinAt_id h _)
  have h2 := hG.comp_hasDerivWithinAt h h1 (fun x hx => mk_mem_prod (mem_Ici.mpr hr) hx)
  have h3 := h2.clm_apply (hasDerivWithinAt_const h (Ici 0) v)
  simpa using h3

/-- Corner lemma: `f ∈ C²([0,∞)²)`, `f_x(0,h) = c`, `f_h(x,0) = f_x(x,0)` force `f_xx(0,0) = 0`. -/
theorem corner2 {f : ℝ → ℝ → ℝ} {c : ℝ}
    (hf : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => f q.1 q.2) (Ici 0 ×ˢ Ici 0))
    (h1 : ∀ h : ℝ, 0 ≤ h → pd2₁ f (Ici 0) 0 h = c)
    (h2 : ∀ x : ℝ, 0 ≤ x → pd2₂ f (Ici 0) x 0 = pd2₁ f (Ici 0) x 0) :
    pd2₁ (pd2₁ f (Ici 0)) (Ici 0) 0 0 = 0 := by
  set F : ℝ × ℝ → ℝ := fun q => f q.1 q.2 with hFdef
  set Q : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0 with hQ
  set G := fderivWithin ℝ F Q with hG
  have h00 : ((0:ℝ), (0:ℝ)) ∈ Q := ⟨(mem_Ici.mpr le_rfl), (mem_Ici.mpr le_rfl)⟩
  have hdiff : DifferentiableOn ℝ F Q := hf.differentiableOn (by norm_num)
  have hG1 : ContDiffOn ℝ 1 G Q := hf.fderivWithin uQ (by norm_num)
  have hGd : DifferentiableOn ℝ G Q := hG1.differentiableOn (by norm_num)
  set G' := fderivWithin ℝ G Q (0, 0) with hG'
  have hGa : HasFDerivWithinAt G G' Q (0, 0) := (hGd _ h00).hasFDerivWithinAt
  have u0 := uniqueDiffOn_Ici (0:ℝ) 0 (mem_Ici.mpr le_rfl)
  have hk : ∀ h : ℝ, 0 ≤ h → G (0, h) (1, 0) = c := by
    intro h hh
    have hmem : ((0:ℝ), h) ∈ Q := ⟨(mem_Ici.mpr le_rfl), mem_Ici.mpr hh⟩
    have hd := sec_r hh (hdiff _ hmem).hasFDerivWithinAt
    have e := hd.derivWithin u0
    rw [← e]
    exact h1 h hh
  have hr : ∀ r : ℝ, 0 ≤ r → G (r, 0) (1, 0) = pd2₁ f (Ici 0) r 0 := by
    intro r hr
    have hmem : (r, (0:ℝ)) ∈ Q := ⟨mem_Ici.mpr hr, (mem_Ici.mpr le_rfl)⟩
    have hd := sec_r (le_refl (0:ℝ)) (hdiff _ hmem).hasFDerivWithinAt
    exact (hd.derivWithin (uniqueDiffOn_Ici 0 r (mem_Ici.mpr hr))).symm
  have hj : ∀ r : ℝ, 0 ≤ r → G (r, 0) (0, 1) = G (r, 0) (1, 0) := by
    intro r hr0
    have hmem : (r, (0:ℝ)) ∈ Q := ⟨mem_Ici.mpr hr0, (mem_Ici.mpr le_rfl)⟩
    have hd := sec_h hr0 (hdiff _ hmem).hasFDerivWithinAt
    have e := hd.derivWithin u0
    rw [← e, hr r hr0]
    exact h2 r hr0
  have e1 : G' (0, 1) (1, 0) = 0 := by
    have hA := sec_h_clm (le_refl (0:ℝ)) hGa (1, 0)
    have hB : HasDerivWithinAt (fun h' => G (0, h') (1, 0)) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0:ℝ) (Ici 0) c).congr (fun x hx => hk x hx) (hk 0 le_rfl)
    exact u0.eq_deriv _ hA hB
  have hA10 := sec_r_clm (le_refl (0:ℝ)) hGa (1, 0)
  have e2 : G' (1, 0) (0, 1) = G' (1, 0) (1, 0) := by
    have hA := sec_r_clm (le_refl (0:ℝ)) hGa (0, 1)
    have hB : HasDerivWithinAt (fun r' => G (r', 0) (0, 1)) (G' (1, 0) (1, 0)) (Ici 0) 0 :=
      hA10.congr (fun x hx => hj x hx) (hj 0 le_rfl)
    exact u0.eq_deriv _ hA hB
  have e3 : pd2₁ (pd2₁ f (Ici 0)) (Ici 0) 0 0 = G' (1, 0) (1, 0) := by
    have hB : HasDerivWithinAt (fun r' => pd2₁ f (Ici 0) r' 0) (G' (1, 0) (1, 0)) (Ici 0) 0 :=
      hA10.congr (fun x hx => (hr x hx).symm) (hr 0 le_rfl).symm
    exact hB.derivWithin u0
  have hsym : IsSymmSndFDerivWithinAt ℝ F Q (0, 0) :=
    (hf.contDiffWithinAt h00).isSymmSndFDerivWithinAt (by simp) uQ (cl_int_Q h00) h00
  have := hsym (1, 0) (0, 1)
  rw [← hG, ← hG', e2, e1] at this
  rw [e3, this]

/-- The three-variable version on the slice `z = 0`. -/
theorem corner3 {u : ℝ → ℝ → ℝ → ℝ} {c : ℝ}
    (hC : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ => u q.1 q.2.1 q.2.2) (Ici 0 ×ˢ Ici 0 ×ˢ Ici 0))
    (h1 : ∀ h z : ℝ, 0 ≤ h → 0 ≤ z → pd3₁ u (Ici 0) 0 h z = c)
    (h2 : ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → pd3₂ u (Ici 0) x 0 z = pd3₁ u (Ici 0) x 0 z) :
    pd3₁ (pd3₁ u (Ici 0)) (Ici 0) 0 0 0 = 0 := by
  have hf : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2 0) (Ici 0 ×ˢ Ici 0) := by
    have hm : ContDiff ℝ 2 (fun q : ℝ × ℝ => (q.1, q.2, (0:ℝ))) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    have := hC.comp hm.contDiffOn (fun q (hq : q ∈ Ici (0:ℝ) ×ˢ Ici (0:ℝ)) => ⟨hq.1, hq.2, mem_Ici.mpr le_rfl⟩)
    exact this
  exact corner2 (f := fun x h => u x h 0) hf (fun h hh => h1 h 0 hh le_rfl)
    (fun x hx => h2 x 0 hx le_rfl)

/-! ### Part 2: a standard three-dimensional Brownian motion -/

theorem brownian_meas (t : ℝ≥0) : Measurable (brownian t) :=
  (Prove2MeSourceProof.h_897f4468bda055e30d77d502
    (h := Prove2MeSourceProof.h_ec15ca98ca31b58b2f1479da)).choose_spec.1 t

abbrev Ω3 : Type := Fin 3 → (ℝ≥0 → ℝ)

noncomputable def P3 : Measure Ω3 := Measure.pi (fun _ => gaussianLimit)

instance : IsProbabilityMeasure P3 := by unfold P3; infer_instance

noncomputable def B3 (t : ℝ≥0) (ω : Ω3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => brownian t (ω i))

theorem B3_apply (t : ℝ≥0) (ω : Ω3) (i : Fin 3) : B3 t ω i = brownian t (ω i) := rfl

theorem B3_std : EthierKurtz.IsStandardBrownian P3 B3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
      (measurable_pi_lambda _ fun i => (brownian_meas t).comp (measurable_pi_apply i))
  · intro ω
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => Prove2MeSourceProof.h_0129182f737e7ec760682fd7 (ω i))
  · intro i
    have hB := Prove2MeSourceProof.h_7be8f6c16d4e97d51082b39d
    have hev : MeasurePreserving (Function.eval i) P3 gaussianLimit :=
      measurePreserving_eval (fun _ => gaussianLimit) i
    refine ⟨⟨fun I => ?_⟩, ae_of_all _ fun ω => ?_⟩
    · exact (hB.hasLaw I).comp hev.hasLaw
    · exact Prove2MeSourceProof.h_0129182f737e7ec760682fd7 (ω i)
  · have := iIndepFun_pi (μ := fun _ : Fin 3 => gaussianLimit)
      (X := fun _ (x : ℝ≥0 → ℝ) (t : ℝ≥0) => brownian t x)
      (fun _ => (measurable_pi_lambda _ fun t => brownian_meas t).aemeasurable)
    exact this

/-! ### Part 3: admissible parameters -/

noncomputable def M0 : Params 1 where
  mu := fun _ => 1
  sigma := 1
  muZ := 1
  sigmaZ := 0
  muB := 0
  sigmaB := 1
  gamma := fun _ => 1
  eta := fun _ => 1
  beta := 1
  p := 1 / 2

theorem M0_standing : M0.Standing := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [M0, dotProduct] <;> norm_num
  intro h
  have := congrFun h 0
  simp at this

theorem M0_kappa2 : M0.kappa2 < M0.muZ := by
  simp [Params.kappa2, M0]

theorem M0_sigmaB : M0.sigmaB ≠ 0 := by simp [M0]

end BenchmarkTracking.Verification.Disproof41

open BenchmarkTracking.Verification BenchmarkTracking.Verification.Disproof41 in
theorem solution : ¬ (∀ {d : ℕ} (M : Params d) (hM : M.Standing) (hZ : M.kappa2 < M.muZ)
    (hσB : M.sigmaB ≠ 0),
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ < ρ →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (B : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin 3)), EthierKurtz.IsStandardBrownian P₀ B →
      ((∀ x h z : ℝ, 0 ≤ x → 0 ≤ h → 0 ≤ z →
          ∃ y ∈ Ioc 0 M.beta, ∀ y' ∈ Ioc 0 M.beta,
            uHat M ρ P₀ B y h z + y * x ≤ uHat M ρ P₀ B y' h z + y' * x) ∧
        IsClassicalSolHJB M ρ (uPrimal M ρ P₀ B) ∧
        ∀ x h z : ℝ, 0 ≤ x → 0 ≤ h → 0 ≤ z →
          0 < pd3₁ (uPrimal M ρ P₀ B) (Ici 0) x h z ∧
            pd3₁ (pd3₁ (uPrimal M ρ P₀ B) (Ici 0)) (Ici 0) x h z < 0) ∧
      (∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (Pr : Measure Ω) (F : Filtration ℝ≥0 mΩ)
          (W : Ω → ℝ → Fin d → ℝ), IsControlBasis Pr F W →
        ∀ (θ : ℝ≥0 → Ω → (Fin d → ℝ)) (c : ℝ≥0 → Ω → ℝ) (J : Fin d → ℝ≥0 → Ω → ℝ),
          IsAdmissible M Pr F W θ c J →
          ∀ x h z : ℝ, 0 ≤ x → 0 ≤ h → 0 ≤ z →
            utilityTerm M ρ Pr c ≤
              (uPrimal M ρ P₀ B x h z : EReal) +
                (M.beta : EReal) * (costTerm M ρ Pr W θ c J x h z : EReal)) ∧
      (∀ x h z : ℝ, 0 ≤ x → 0 ≤ h → 0 ≤ z →
        ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (Pr : Measure Ω) (F : Filtration ℝ≥0 mΩ)
          (W : Ω → ℝ → Fin d → ℝ) (X : ℝ≥0 → Ω → ℝ) (J : Fin d → ℝ≥0 → Ω → ℝ),
          IsControlBasis Pr F W ∧
          IsFeedbackSolution M Pr F W (uPrimal M ρ P₀ B) x h z X J ∧
          costTerm M ρ Pr W (thetaProc M W (uPrimal M ρ P₀ B) h z X)
              (cProc M W (uPrimal M ρ P₀ B) h z X) J x h z < ∞ ∧
          utilityTerm M ρ Pr (cProc M W (uPrimal M ρ P₀ B) h z X) =
            (uPrimal M ρ P₀ B x h z : EReal) +
              (M.beta : EReal) *
                (costTerm M ρ Pr W (thetaProc M W (uPrimal M ρ P₀ B) h z X)
                  (cProc M W (uPrimal M ρ P₀ B) h z X) J x h z : EReal))) := by
  intro H
  obtain ⟨ρ₀, -, hall⟩ := H M0 M0_standing M0_kappa2 M0_sigmaB
  obtain ⟨⟨-, hHJB, hpos⟩, -, -⟩ := hall (ρ₀ + 1) (by linarith) Ω3 P3 B3 B3_std
  obtain ⟨hC, -, hx0, hh0⟩ := hHJB
  have hzero := corner3 hC hx0 hh0
  have hneg := (hpos 0 0 0 le_rfl le_rfl le_rfl).2
  linarith
