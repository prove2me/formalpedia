-- Prove2me | solution 1 for PositivityTheory.RL.Der.hl_deriv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:16:58.369483+00:00
-- url     : https://prove2.me/submissions/3247eb94-813c-4303-9666-be76c63e61e1

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7b.hex_ac.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_SchwartzDqTendsto
import Definitions.hex_e5.hex_0a.Def_Development_WeilBound_ThetaLifts_SchwartzMoments_NormIterComp
import Definitions.hex_17.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_EvIHalfTrace
import Theorems.hex_eb.hex_26.Thm_PositivityTheory_RL_Der_chirp_mul
import Theorems.hex_33.hex_6b.Thm_PositivityTheory_RL_Der_hasDerivAt_hl
import Theorems.hex_5e.hex_0a.Thm_PositivityTheory_ThKOwn_schwartz_dq_tendsto
import Theorems.hex_c9.hex_9e.Thm_PositivityTheory_ThKOwn_tens_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix SchwartzMap LineDeriv
open NumberField Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Der
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem solution (a : V) (L : V →L[ℝ] ℝ) (f : 𝓢(V, ℂ)) :
    ∃ G : ℝ → 𝓢(V, ℂ), (∀ t x, G t x = hl a L t f x) ∧
      ∀ T : 𝓢(V, ℂ) →L[ℂ] ℂ, HasDerivAt (fun t => T (G t)) (T (dop a L f)) 0 := by
  have temperate_exp : Function.HasTemperateGrowth (fun t : ℝ => Complex.exp (Complex.I * t)) := by
    have hd : ∀ n : ℕ, iteratedDeriv n (fun t : ℝ => Complex.exp (Complex.I * t)) = fun t : ℝ => Complex.I ^ n * Complex.exp (Complex.I * t) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        funext t
        rw [iteratedDeriv_succ, ih]
        have : HasDerivAt (fun t : ℝ => Complex.I ^ n * Complex.exp (Complex.I * t)) (Complex.I ^ n * (Complex.exp (Complex.I * t) * (Complex.I * 1))) t :=
          (((hasDerivAt_id (t : ℂ)).const_mul Complex.I).cexp.const_mul _).comp_ofReal
        rw [this.deriv]; ring
    refine ⟨Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff),
      fun n => ⟨0, 1, fun t => ?_⟩⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hd, norm_mul, norm_pow,
      Complex.norm_I, one_pow, one_mul, Complex.norm_exp_I_mul_ofReal]
    simp
  have chirp_tg {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : ℝ) {q : V → ℝ} (hq : q.HasTemperateGrowth) : (chirp c q).HasTemperateGrowth := by
    have h1 : (fun x => -(2 * Real.pi) * c * q x).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const _).mul hq
    exact temperate_exp.comp h1
  have chirp_one {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (q : V → ℝ) (x : V) : chirp (-1) q x * chirp 1 q x = 1 := by
    rw [mul_comm, chirp_mul]
    simp
  have hl_schwartz {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V) (L : V →L[ℝ] ℝ) (f : 𝓢(V, ℂ)) (t : ℝ) : ∃ G : 𝓢(V, ℂ), ∀ x, G x = hl a L t f x := by
    have hq : (fun x => t * L x + t ^ 2 * (L a / 2)).HasTemperateGrowth :=
      ((Function.HasTemperateGrowth.const t).mul L.hasTemperateGrowth).add (Function.HasTemperateGrowth.const _)
    refine ⟨SchwartzMap.smulLeftCLM ℂ (chirp 1 fun x => t * L x + t ^ 2 * (L a / 2))
      (SchwartzMap.compSubConstCLM ℂ (-(t • a)) f), fun x => ?_⟩
    rw [SchwartzMap.smulLeftCLM_apply_apply (chirp_tg 1 hq), SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, hl, chirp]
    simp only [smul_eq_mul]
    congr 2
    push_cast
    ring
  have hl_line_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V) (L : V →L[ℝ] ℝ) (f : 𝓢(V, ℂ)) :
      ∃ G : ℝ → 𝓢(V, ℂ), (∀ t x, G t x = hl a L t f x) ∧
        (a ≠ 0 → ∀ T : 𝓢(V, ℂ) →L[ℂ] ℂ, HasDerivAt (fun t => T (G t)) (T (dop a L f)) 0) := by
    choose G hG using hl_schwartz a L f
    refine ⟨G, hG, fun ha T => ?_⟩
    have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
    obtain ⟨g₀, -, hg₀⟩ := exists_dual_vector ℝ a hna
    set lam : V →L[ℝ] ℝ := ‖a‖⁻¹ • g₀ with hlam
    have hla : lam a = 1 := by
      simp only [hlam, ContinuousLinearMap.smul_apply, hg₀, smul_eq_mul]
      simpa using inv_mul_cancel₀ hna
    set q : V → ℝ := fun x => lam x * L x + (-(L a / 2)) * (lam x * lam x) with hq
    have hqt : q.HasTemperateGrowth :=
      (lam.hasTemperateGrowth.mul L.hasTemperateGrowth).add
        ((Function.HasTemperateGrowth.const _).mul (lam.hasTemperateGrowth.mul lam.hasTemperateGrowth))
    have hdiff : ∀ (x : V) (t : ℝ), q (x + t • a) - q x = t * L x + t ^ 2 * (L a / 2) := fun x t => by
      simp only [hq, map_add, map_smul, hla, smul_eq_mul]
      ring
    have t1 := chirp_tg 1 hqt
    have t2 := chirp_tg (-1) hqt
    set P := SchwartzMap.smulLeftCLM ℂ (chirp 1 q) with hP
    set Pi := SchwartzMap.smulLeftCLM ℂ (chirp (-1) q) with hPi
    set g : 𝓢(V, ℂ) := P f with hg
    have hGe : ∀ t, G t = Pi (SchwartzMap.compSubConstCLM ℂ (-(t • a)) g) := fun t => by
      ext x
      rw [hG, hPi, SchwartzMap.smulLeftCLM_apply_apply t2, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, hg, hP,
        SchwartzMap.smulLeftCLM_apply_apply t1, hl, ← hdiff]
      simp only [smul_eq_mul]
      rw [← mul_assoc, mul_comm (chirp (-1) q x), chirp_mul]
    have hf : Pi g = f := by
      ext x
      rw [hPi, SchwartzMap.smulLeftCLM_apply_apply t2, hg, hP, SchwartzMap.smulLeftCLM_apply_apply t1]
      simp only [smul_eq_mul]
      rw [← mul_assoc, chirp_one, one_mul]
    have hG0 : G 0 = f := by
      ext x
      rw [hG]
      simp [hl]
    have hder : ∀ T₁ : 𝓢(V, ℂ) →L[ℂ] ℂ, HasDerivAt (fun t => T₁ (G t)) (T₁ (Pi (∂_{a} g))) 0 := fun T₁ => by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h := PositivityTheory.ThKOwn.schwartz_dq_tendsto g a
      have h2 := (((T₁.comp Pi).restrictScalars ℝ).continuous.tendsto _).comp h
      refine h2.congr fun t => ?_
      simp only [Function.comp, map_smul, map_sub, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.comp_apply,
        zero_add, hG0, hGe, hf]
    have hid : Pi (∂_{a} g) = dop a L f := by
      ext x
      have h1 := hder (BoundedContinuousFunction.evalCLM ℂ x ∘L SchwartzMap.toBoundedContinuousFunctionCLM ℂ V ℂ)
      have e : (fun t => (BoundedContinuousFunction.evalCLM ℂ x ∘L SchwartzMap.toBoundedContinuousFunctionCLM ℂ V ℂ) (G t)) =
          fun t => hl a L t f x := by
        funext t
        exact hG t x
      rw [e] at h1
      exact h1.unique (hasDerivAt_hl a L f x)
    rw [← hid]
    exact hder T
  have exists_bump : ∃ φ : 𝓢(ℝ, ℂ), ∀ᶠ t in 𝓝 (0 : ℝ), φ t = 1 := by
    let b : ContDiffBump (0 : ℝ) := default
    have h1 : HasCompactSupport (fun t => ((b t : ℝ) : ℂ)) := b.hasCompactSupport.comp_left Complex.ofReal_zero
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t => ((b t : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp b.contDiff
    refine ⟨h1.toSchwartzMap h2, b.eventuallyEq_one.mono fun t ht => ?_⟩
    show ((b t : ℝ) : ℂ) = 1
    rw [ht]
    simp
  choose G hG using hl_schwartz a L f
  refine ⟨G, hG, ?_⟩
  obtain ⟨φ, hφ⟩ := exists_bump
  let ι : V →L[ℝ] WithLp 2 (ℝ × V) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ ℝ V
  have hι : ∀ x, ι x = WithLp.toLp 2 (0, x) := fun x => rfl
  have hanti : AntilipschitzWith ‖WithLp.sndL 2 ℝ ℝ V‖₊ ι :=
    (WithLp.sndL 2 ℝ ℝ V).lipschitz.to_rightInverse fun x => rfl
  let R : 𝓢(WithLp 2 (ℝ × V), ℂ) →L[ℂ] 𝓢(V, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ ι.hasTemperateGrowth hanti
  have hR : ∀ g x, R g x = g (WithLp.toLp 2 (0, x)) := fun g x => rfl
  obtain ⟨G', hG', hD⟩ := hl_line_deriv (WithLp.toLp 2 ((1 : ℝ), a)) (L ∘L WithLp.sndL 2 ℝ ℝ V)
    (PositivityTheory.ThKOwn.tens φ f)
  have hne : WithLp.toLp 2 ((1 : ℝ), a) ≠ 0 := fun h => by
    have := congrArg (WithLp.fstL 2 ℝ ℝ V) h
    simp at this
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), G t = R (G' t) := hφ.mono fun t ht => by
    ext x
    rw [hR, hG, hG', hl, hl]
    have e : WithLp.toLp 2 ((0 : ℝ), x) + t • WithLp.toLp 2 ((1 : ℝ), a) = WithLp.toLp 2 (t, x + t • a) := by
      rw [← WithLp.toLp_smul, ← WithLp.toLp_add]
      simp
    rw [e, PositivityTheory.ThKOwn.tens_apply, ht, one_mul]
    rfl
  set g₁ := R (dop (WithLp.toLp 2 ((1 : ℝ), a)) (L ∘L WithLp.sndL 2 ℝ ℝ V) (PositivityTheory.ThKOwn.tens φ f))
  have hder : ∀ T : 𝓢(V, ℂ) →L[ℂ] ℂ, HasDerivAt (fun t => T (G t)) (T g₁) 0 := fun T =>
    (hD hne (T ∘L R)).congr_of_eventuallyEq (hev.mono fun t ht => by simp only [ht]; rfl)
  have hid : g₁ = dop a L f := by
    ext x
    have h1 := hder (BoundedContinuousFunction.evalCLM ℂ x ∘L SchwartzMap.toBoundedContinuousFunctionCLM ℂ V ℂ)
    have e : (fun t => (BoundedContinuousFunction.evalCLM ℂ x ∘L SchwartzMap.toBoundedContinuousFunctionCLM ℂ V ℂ) (G t)) =
        fun t => hl a L t f x := by
      funext t
      exact hG t x
    rw [e] at h1
    exact h1.unique (hasDerivAt_hl a L f x)
  rw [← hid]
  exact hder
