-- Prove2me | solution 1 for RiemProxGrad.Rate.eq_3_17
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:47:06.691875+00:00
-- url     : https://prove2.me/submissions/1023de54-0055-40a3-ac36-3aae2cf3b566

import Mathlib
import Definitions.hex_60.hex_dc.Def_RiemOpt_BFGS_Setting
import Definitions.hex_9e.hex_2e.Def_RiemOpt_FR_Setting
import Definitions.hex_e8.hex_20.Def_RiemProxGrad_Global_Setting
import Definitions.hex_13.hex_ec.Def_RiemProxGrad_Rate_Setting

open Bundle Manifold Filter Topology
open scoped ContDiff
open RiemProxGrad.Rate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
/-- Clarke stationarity of `ℓ = ⟨a,·⟩ + c/2‖·‖² + h` gives `-(a + c•η) ∈ ∂h(η)`. -/
theorem clarke_stat_aux {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : V) (c : ℝ) (h : V → ℝ) (η : V)
    (hst : (0 : V) ∈ RiemProxGrad.Global.clarkeSubdiff
      (fun v => inner ℝ a v + c / 2 * ‖v‖ ^ 2 + h v) η) :
    -(a + c • η) ∈ RiemProxGrad.Global.clarkeSubdiff h η := by
  intro v
  have h0 := hst v
  simp only [inner_zero_left, EReal.coe_zero] at h0
  unfold RiemProxGrad.Global.clarkeDirDeriv at h0 ⊢
  set F : Filter (V × ℝ) := 𝓝 η ×ˢ 𝓝[>] (0 : ℝ) with hF
  let u : V × ℝ → ℝ := fun q => inner ℝ a v + c * inner ℝ q.1 v + c / 2 * q.2 * ‖v‖ ^ 2
  let w : V × ℝ → ℝ := fun q => (h (q.1 + q.2 • v) - h q.1) / q.2
  have hev : ∀ᶠ q in F, (((((inner ℝ a (q.1 + q.2 • v) + c / 2 * ‖q.1 + q.2 • v‖ ^ 2 +
      h (q.1 + q.2 • v)) - (inner ℝ a q.1 + c / 2 * ‖q.1‖ ^ 2 + h q.1)) / q.2 : ℝ) : EReal)) =
      ((fun q => ((u q : ℝ) : EReal)) + (fun q => ((w q : ℝ) : EReal))) q := by
    have : ∀ᶠ q in F, q.2 ≠ 0 := by
      have : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≠ 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht using ne_of_gt ht
      exact (tendsto_snd.eventually this)
    filter_upwards [this] with q hq
    simp only [Pi.add_apply, u, w, ← EReal.coe_add]
    congr 1
    rw [inner_add_right, inner_smul_right, norm_add_sq_real, inner_smul_right, norm_smul,
      Real.norm_eq_abs]
    field_simp
    rw [sq_abs]
    ring
  have hu : Tendsto (fun q => ((u q : ℝ) : EReal)) F
      (𝓝 ((inner ℝ a v + c * inner ℝ η v + c / 2 * 0 * ‖v‖ ^ 2 : ℝ) : EReal)) := by
    have hc : Continuous u := by fun_prop
    have h1 : F ≤ 𝓝 (η, (0:ℝ)) := by
      rw [hF, nhds_prod_eq]; exact Filter.prod_mono le_rfl nhdsWithin_le_nhds
    exact (continuous_coe_real_ereal.tendsto _).comp ((hc.tendsto (η, 0)).mono_left h1)
  have hlu := hu.limsup_eq
  rw [Filter.limsup_congr hev] at h0
  have hle := EReal.limsup_add_le (f := F) (u := fun q => ((u q : ℝ) : EReal))
    (v := fun q => ((w q : ℝ) : EReal)) (Or.inl (by rw [hlu]; exact EReal.coe_ne_bot _))
    (Or.inl (by rw [hlu]; exact EReal.coe_ne_top _))
  have h2 := h0.trans hle
  rw [hlu] at h2
  have key : ((inner ℝ (-(a + c • η)) v : ℝ) : EReal) =
      -((inner ℝ a v + c * inner ℝ η v + c / 2 * 0 * ‖v‖ ^ 2 : ℝ) : EReal) := by
    rw [← EReal.coe_neg]; congr 1
    rw [inner_neg_left, inner_add_left, inner_smul_left]; simp
  rw [key]
  set A : ℝ := inner ℝ a v + c * inner ℝ η v + c / 2 * 0 * ‖v‖ ^ 2
  set B := limsup (fun q => ((w q : ℝ) : EReal)) F
  -- 0 ≤ A + B → -A ≤ B
  have := EReal.sub_le_of_le_add' (a := (0:EReal)) (b := (A : EReal)) (c := B) h2
  simpa using this

theorem fderiv_pullback_zero
    (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (hP : StandingAssumptions f g grad R) (x : M) (ξ : TangentSpace 𝓘(ℝ, E) x) :
    fderiv ℝ (fun v : TangentSpace 𝓘(ℝ, E) x => f (R x v)) 0 ξ = inner ℝ (grad x) ξ := by
  obtain ⟨hsm, h0, hd⟩ := hP.isRetraction x
  have hRd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E ↦ R x w) 0 :=
    (hsm.mdifferentiable (by simp)) 0
  have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (R x 0) := hP.differentiable _
  have hcomp := mfderiv_comp (0 : E) hfd hRd
  have hcd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun w : E => f (R x w)) 0 :=
    MDifferentiableAt.comp (I' := 𝓘(ℝ, E)) (0 : E) hfd hRd
  rw [mdifferentiableAt_iff_differentiableAt] at hcd
  have hD : ∀ u : E, fderiv ℝ (fun w : E => f (R x w)) 0 u = inner ℝ (grad x) u := by
    intro u
    rw [← mfderiv_eq_fderiv]
    have := congrArg (fun L => L u) hcomp
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun w : E => f (R x w)) 0 u = _
    erw [this, ContinuousLinearMap.comp_apply, hd u, hP.isGradient x u, RiemOpt.BFGS.Df]
    have key : ∀ y : M, y = x → ∀ u : E,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x u := by
      rintro y rfl u; rfl
    exact key _ h0 u
  -- transfer between the two normed structures
  let e : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    { LinearEquiv.refl ℝ E with
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  have hF : HasFDerivAt (fun w : E => f (R x w)) (fderiv ℝ (fun w : E => f (R x w)) 0) (e.symm 0) :=
    hcd.hasFDerivAt
  have h2 := hF.comp (0 : TangentSpace 𝓘(ℝ, E) x) e.symm.hasFDerivAt
  have h3 : ((fun w : E => f (R x w)) ∘ e.symm) = (fun v : TangentSpace 𝓘(ℝ, E) x => f (R x v)) := rfl
  rw [h3] at h2
  rw [h2.fderiv, ContinuousLinearMap.comp_apply]
  exact hD _

theorem ell_zero (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x) (g : M → ℝ)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M) (Ltilde : ℝ) (y : M) (hR0 : R y 0 = y) :
    ell grad g R Ltilde y 0 = g y := by
  simp [ell, hR0]

theorem step_desc (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M) (L Ltilde : ℝ) (y : M)
    (η : TangentSpace 𝓘(ℝ, E) y) (hR0 : R y 0 = y)
    (hsm : f (R y η) ≤ f y + inner ℝ (grad y) η + L / 2 * ‖η‖ ^ 2)
    (hdec : ell grad g R Ltilde y η ≤ ell grad g R Ltilde y 0) :
    objective f g y - objective f g (R y η) ≥ beta L Ltilde * ‖η‖ ^ 2 := by
  rw [ell_zero grad g R Ltilde y hR0] at hdec
  simp only [ell] at hdec
  simp only [objective, beta]
  nlinarith

theorem iter_in_sublevel (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M) (L Ltilde : ℝ) (x : ℕ → M)
    (η : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k))
    (hP : StandingAssumptions f g grad R) (hL : L < Ltilde)
    (hsm : IsRetractionSmooth f grad R L (RiemProxGrad.Global.sublevel (objective f g) (x 0)))
    (hrun : IsRPGRun grad g R Ltilde x η) :
    ∀ k, x k ∈ RiemProxGrad.Global.sublevel (objective f g) (x 0) ∧
      objective f g (x k) - objective f g (x (k + 1)) ≥ beta L Ltilde * ‖η k‖ ^ 2 := by
  have hstep : ∀ k, x k ∈ RiemProxGrad.Global.sublevel (objective f g) (x 0) →
      objective f g (x k) - objective f g (x (k + 1)) ≥ beta L Ltilde * ‖η k‖ ^ 2 := by
    intro k hk
    rw [hrun.step k]
    exact step_desc f g grad R L Ltilde (x k) (η k) (hP.isRetraction (x k)).2.1
      (hsm _ hk _) (hrun.decrease k)
  have hb : 0 ≤ beta L Ltilde := by unfold beta; linarith
  have hmem : ∀ k, x k ∈ RiemProxGrad.Global.sublevel (objective f g) (x 0) := by
    intro k
    induction k with
    | zero => show objective f g (x 0) ≤ objective f g (x 0); exact le_refl _
    | succ n ih =>
      have := hstep n ih
      have : 0 ≤ beta L Ltilde * ‖η n‖ ^ 2 := by positivity
      show objective f g (x (n+1)) ≤ objective f g (x 0)
      have : objective f g (x n) ≤ objective f g (x 0) := ih
      linarith
  exact fun k => ⟨hmem k, hstep k (hmem k)⟩

theorem lemma_3_1'
    (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (L Ltilde : ℝ) (x : ℕ → M) (η : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k))
    (hP : StandingAssumptions f g grad R) (hLt : 0 < Ltilde) (hL : L < Ltilde)
    (h32 : Assumption32 f g grad R L (x 0))
    (hrun : IsRPGRun grad g R Ltilde x η) (k : ℕ) :
    objective f g (x k) - objective f g (x (k + 1)) ≥ beta L Ltilde * ‖η k‖ ^ 2 :=
  (iter_in_sublevel f g grad R L Ltilde x η hP hL h32 hrun k).2

theorem lemma_3_4'
    (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (L Ltilde : ℝ) (Ω : Set M)
    (hP : StandingAssumptions f g grad R) (hLt : 0 < Ltilde) (hL : L < Ltilde)
    (hΩ : IsOpen Ω) (hfs : RiemProxGrad.Global.IsLRetractionSmooth R f grad L Ω)
    (hfc : IsRetractionConvexDiff f R Ω)
    (hgc : IsRetractionConvex g R Ω)
    (x : M) (ηs : TangentSpace 𝓘(ℝ, E) x)
    (hstat : (0 : TangentSpace 𝓘(ℝ, E) x) ∈ RiemProxGrad.Global.clarkeSubdiff (ell grad g R Ltilde x) ηs)
    (hdec : ell grad g R Ltilde x ηs ≤ ell grad g R Ltilde x 0)
    (hx : x ∈ Ω) (hz : R x ηs ∈ Ω) (ξ : TangentSpace 𝓘(ℝ, E) x) (hy : R x ξ ∈ Ω) :
    objective f g (R x ηs) ≤ objective f g (R x ξ) + Ltilde / 2 * (‖ξ‖ ^ 2 - ‖ξ - ηs‖ ^ 2) := by
  have hR0 : R x 0 = x := (hP.isRetraction x).2.1
  have hsub := clarke_stat_aux (grad x) Ltilde (fun v => g (R x v)) ηs hstat
  have hg := hgc x hx ξ ηs hy hz _ hsub
  have hx0 : R x 0 ∈ Ω := by rw [hR0]; exact hx
  have hf := hfc x hx ξ 0 hy hx0
  rw [sub_zero, fderiv_pullback_zero f g grad R hP x ξ, hR0] at hf
  have hs := hfs x hx ηs hz
  simp only [objective]
  rw [inner_neg_left, inner_add_left, inner_smul_left, inner_sub_right, inner_sub_right] at hg
  rw [norm_sub_sq_real]
  simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hg
  have hc : inner ℝ ηs ξ = inner ℝ ξ ηs := real_inner_comm _ _
  nlinarith [sq_nonneg ‖ηs‖]

theorem rate_setup
    (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (L Ltilde : ℝ) (Ω : Set M)
    (x : ℕ → M) (η : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k))
    (hP : StandingAssumptions f g grad R) (hL : L < Ltilde)
    (h33 : Assumption33 f g grad R L (x 0) Ω)
    (hrun : IsRPGRun grad g R Ltilde x η)
    (xstar : M) (hxstar : MapClusterPt xstar atTop x) :
    (∀ k, x k ∈ Ω) ∧ xstar ∈ Ω ∧ (∀ k, objective f g xstar ≤ objective f g (x k)) ∧
      (∀ k, objective f g (x k) - objective f g (x (k + 1)) ≥ beta L Ltilde * ‖η k‖ ^ 2) ∧
      (∀ k, objective f g (x k) ≤ objective f g (x 0)) := by
  obtain ⟨hΩo, hsubΩ, hsm, hfc, hgc⟩ := h33
  have hsm' : IsRetractionSmooth f grad R L (RiemProxGrad.Global.sublevel (objective f g) (x 0)) :=
    fun y hy η => hsm y (hsubΩ hy) η
  have H := iter_in_sublevel f g grad R L Ltilde x η hP hL hsm' hrun
  have hb : 0 ≤ beta L Ltilde := by unfold beta; linarith
  have hFc : Continuous (objective f g) :=
    hP.differentiable.continuous.add hP.continuous_g
  have hanti : Antitone (fun k => objective f g (x k)) := by
    apply antitone_nat_of_succ_le
    intro n
    have := (H n).2
    have : 0 ≤ beta L Ltilde * ‖η n‖ ^ 2 := by positivity
    linarith
  have hstar : ∀ k, objective f g xstar ≤ objective f g (x k) := by
    intro k
    have hc := mapClusterPt_atTop_iff_forall_mem_closure.mp hxstar k
    have hcl : IsClosed {y | objective f g y ≤ objective f g (x k)} :=
      isClosed_le hFc continuous_const
    have hsub : x '' Set.Ici k ⊆ {y | objective f g y ≤ objective f g (x k)} := by
      rintro _ ⟨n, hn, rfl⟩
      exact hanti hn
    exact closure_minimal hsub hcl hc
  refine ⟨fun k => hsubΩ (H k).1, hsubΩ (hstar 0), hstar, fun k => (H k).2, fun k => (H k).1⟩

theorem eq_3_17'
    (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (Rinv : (x : M) → M → TangentSpace 𝓘(ℝ, E) x) (L Ltilde κ : ℝ) (Ω : Set M)
    (x : ℕ → M) (η : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k))
    (hP : StandingAssumptions f g grad R) (hLt : 0 < Ltilde) (hL : L < Ltilde)
    (h31 : Assumption31 (objective f g) (x 0))
    (h33 : Assumption33 f g grad R L (x 0) Ω)
    (hinv : IsInverseRetractionOn R Rinv Ω) (h34 : Assumption34 Rinv Ω κ)
    (hrun : IsRPGRun grad g R Ltilde x η)
    (hsel : ∀ k, Rinv (x k) (x (k + 1)) = η k)
    (xstar : M) (hxstar : MapClusterPt xstar atTop x)
    (k : ℕ) :
    objective f g (x (k + 1)) - objective f g xstar ≤
        Ltilde / 2 * (‖Rinv (x k) xstar‖ ^ 2 - ‖Rinv (x k) xstar - η k‖ ^ 2) ∧
      Ltilde / 2 * (‖Rinv (x k) xstar‖ ^ 2 - ‖Rinv (x k) xstar - η k‖ ^ 2) ≤
        Ltilde / 2 * (‖Rinv (x k) xstar‖ ^ 2 - ‖Rinv (x (k + 1)) xstar‖ ^ 2) +
          Ltilde / 2 * κ * ‖η k‖ ^ 2 := by
  obtain ⟨hxΩ, hsΩ, -, -, -⟩ := rate_setup f g grad R L Ltilde Ω x η hP hL h33 hrun xstar hxstar
  obtain ⟨hΩo, hsubΩ, hsm, hfc, hgc⟩ := h33
  constructor
  · have hz : R (x k) (η k) ∈ Ω := by rw [← hrun.step k]; exact hxΩ (k + 1)
    have hRs : R (x k) (Rinv (x k) xstar) = xstar := hinv _ (hxΩ k) _ hsΩ
    have hy : R (x k) (Rinv (x k) xstar) ∈ Ω := by rw [hRs]; exact hsΩ
    have := lemma_3_4' f g grad R L Ltilde Ω hP hLt hL hΩo (fun y hy η _ => hsm y hy η) hfc hgc
      (x k) (η k) (hrun.stationary k) (hrun.decrease k) (hxΩ k) hz (Rinv (x k) xstar) hy
    rw [hRs, ← hrun.step k] at this
    linarith
  · have h := h34 (x k) (hxΩ k) (x (k + 1)) (hxΩ (k + 1)) xstar hsΩ
    rw [hsel k] at h
    have h2 := (abs_le.mp h).1
    have : 0 ≤ Ltilde / 2 := by linarith
    nlinarith

theorem eq_3_18'
    (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (Rinv : (x : M) → M → TangentSpace 𝓘(ℝ, E) x) (L Ltilde κ : ℝ) (Ω : Set M)
    (x : ℕ → M) (η : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k))
    (hP : StandingAssumptions f g grad R) (hLt : 0 < Ltilde) (hL : L < Ltilde)
    (h31 : Assumption31 (objective f g) (x 0))
    (h33 : Assumption33 f g grad R L (x 0) Ω)
    (hinv : IsInverseRetractionOn R Rinv Ω) (h34 : Assumption34 Rinv Ω κ)
    (hrun : IsRPGRun grad g R Ltilde x η)
    (hsel : ∀ k, Rinv (x k) (x (k + 1)) = η k)
    (xstar : M) (hxstar : MapClusterPt xstar atTop x)
    (k : ℕ) :
    objective f g (x (k + 1)) - objective f g xstar ≤
      Ltilde / 2 * (‖Rinv (x k) xstar‖ ^ 2 - ‖Rinv (x (k + 1)) xstar‖ ^ 2) +
        Ltilde * κ / (2 * beta L Ltilde) * (objective f g (x k) - objective f g (x (k + 1))) := by
  obtain ⟨h1, h2⟩ := eq_3_17' f g grad R Rinv L Ltilde κ Ω x η hP hLt hL h31 h33 hinv h34 hrun
    hsel xstar hxstar k
  obtain ⟨hxΩ, -, -, hdesc, -⟩ := rate_setup f g grad R L Ltilde Ω x η hP hL h33 hrun xstar hxstar
  have hb : 0 < beta L Ltilde := by unfold beta; linarith
  have hd := hdesc k
  suffices hk : Ltilde / 2 * κ * ‖η k‖ ^ 2 ≤
      Ltilde * κ / (2 * beta L Ltilde) * (objective f g (x k) - objective f g (x (k + 1))) by
    linarith
  rcases le_or_gt 0 κ with hκ | hκ
  · have e : Ltilde * κ / (2 * beta L Ltilde) * (objective f g (x k) - objective f g (x (k + 1)))
        = Ltilde / 2 * κ / beta L Ltilde * (objective f g (x k) - objective f g (x (k + 1))) := by
      field_simp
    rw [e]
    have hc : 0 ≤ Ltilde / 2 * κ / beta L Ltilde := by positivity
    have : ‖η k‖ ^ 2 ≤ (objective f g (x k) - objective f g (x (k + 1))) / beta L Ltilde := by
      rw [le_div_iff₀ hb]; linarith
    calc Ltilde / 2 * κ * ‖η k‖ ^ 2
        = Ltilde / 2 * κ / beta L Ltilde * (beta L Ltilde * ‖η k‖ ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hd hc
  · -- κ < 0 forces η k = 0
    have h := h34 (x k) (hxΩ k) (x (k + 1)) (hxΩ (k + 1)) (x (k + 1)) (hxΩ (k + 1))
    rw [hsel k] at h
    have hn : ‖η k‖ ^ 2 = 0 := by
      have := (abs_nonneg _).trans h
      nlinarith [sq_nonneg ‖η k‖]
    have hη : η k = 0 := by
      have : ‖η k‖ = 0 := by nlinarith [norm_nonneg (η k)]
      exact norm_eq_zero.mp this
    have hx : x (k + 1) = x k := by rw [hrun.step k, hη]; exact (hP.isRetraction (x k)).2.1
    rw [hn, hx]; simp

theorem sum_bound
    (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (Rinv : (x : M) → M → TangentSpace 𝓘(ℝ, E) x) (L Ltilde κ : ℝ) (Ω : Set M)
    (x : ℕ → M) (η : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k))
    (hP : StandingAssumptions f g grad R) (hLt : 0 < Ltilde) (hL : L < Ltilde)
    (h31 : Assumption31 (objective f g) (x 0))
    (h33 : Assumption33 f g grad R L (x 0) Ω)
    (hinv : IsInverseRetractionOn R Rinv Ω) (h34 : Assumption34 Rinv Ω κ)
    (hrun : IsRPGRun grad g R Ltilde x η)
    (hsel : ∀ k, Rinv (x k) (x (k + 1)) = η k)
    (xstar : M) (hxstar : MapClusterPt xstar atTop x) (k : ℕ) :
    ∑ s ∈ Finset.range k, (objective f g (x (s + 1)) - objective f g xstar) ≤
      Ltilde / 2 * (‖Rinv (x 0) xstar‖ ^ 2 - ‖Rinv (x k) xstar‖ ^ 2) +
        Ltilde * κ / (2 * beta L Ltilde) * (objective f g (x 0) - objective f g (x k)) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := eq_3_18' f g grad R Rinv L Ltilde κ Ω x η hP hLt hL h31 h33 hinv h34 hrun hsel
      xstar hxstar n
    linarith

theorem eq_3_19'
    (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (Rinv : (x : M) → M → TangentSpace 𝓘(ℝ, E) x) (L Ltilde κ : ℝ) (Ω : Set M)
    (x : ℕ → M) (η : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k))
    (hP : StandingAssumptions f g grad R) (hLt : 0 < Ltilde) (hL : L < Ltilde)
    (h31 : Assumption31 (objective f g) (x 0))
    (h33 : Assumption33 f g grad R L (x 0) Ω)
    (hinv : IsInverseRetractionOn R Rinv Ω) (h34 : Assumption34 Rinv Ω κ)
    (hrun : IsRPGRun grad g R Ltilde x η)
    (hsel : ∀ k, Rinv (x k) (x (k + 1)) = η k)
    (xstar : M) (hxstar : MapClusterPt xstar atTop x)
    (k : ℕ) (hk : 1 ≤ k) :
    (1 / (k : ℝ)) * ∑ s ∈ Finset.range k, objective f g (x (s + 1)) - objective f g xstar ≤
      Ltilde / (2 * k) * (‖Rinv (x 0) xstar‖ ^ 2 - ‖Rinv (x k) xstar‖ ^ 2) +
        Ltilde * κ / (2 * beta L Ltilde * k) * (objective f g (x 0) - objective f g xstar) := by
  have hS := sum_bound f g grad R Rinv L Ltilde κ Ω x η hP hLt hL h31 h33 hinv h34 hrun hsel
    xstar hxstar k
  obtain ⟨hxΩ, hsΩ, hstar, -, -⟩ := rate_setup f g grad R L Ltilde Ω x η hP hL h33 hrun xstar hxstar
  have hb : 0 < beta L Ltilde := by unfold beta; linarith
  -- κ-term comparison
  have hκt : Ltilde * κ / (2 * beta L Ltilde) * (objective f g (x 0) - objective f g (x k)) ≤
      Ltilde * κ / (2 * beta L Ltilde) * (objective f g (x 0) - objective f g xstar) := by
    rcases le_or_gt 0 κ with hκ | hκ
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [hstar k]
    · have h := h34 (x 0) (hxΩ 0) xstar hsΩ xstar hsΩ
      have hn : ‖Rinv (x 0) xstar‖ ^ 2 = 0 := by
        have := (abs_nonneg _).trans h
        nlinarith [sq_nonneg ‖Rinv (x 0) xstar‖]
      have h0 : Rinv (x 0) xstar = 0 := by
        have : ‖Rinv (x 0) xstar‖ = 0 := by nlinarith [norm_nonneg (Rinv (x 0) xstar)]
        exact norm_eq_zero.mp this
      have hxs : xstar = x 0 := by
        rw [← hinv (x 0) (hxΩ 0) xstar hsΩ, h0]; exact (hP.isRetraction (x 0)).2.1
      have h1 := hstar k
      have h2 : objective f g (x k) ≤ objective f g (x 0) :=
        (rate_setup f g grad R L Ltilde Ω x η hP hL h33 hrun xstar hxstar).2.2.2.2 k
      rw [hxs] at h1 ⊢
      have : objective f g (x k) = objective f g (x 0) := le_antisymm h2 h1
      rw [this]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : (1 / (k : ℝ)) * ∑ s ∈ Finset.range k, objective f g (x (s + 1)) - objective f g xstar
      = (1 / (k : ℝ)) * ∑ s ∈ Finset.range k, (objective f g (x (s + 1)) - objective f g xstar) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [hsum]
  have e1 : Ltilde / (2 * k) * (‖Rinv (x 0) xstar‖ ^ 2 - ‖Rinv (x k) xstar‖ ^ 2) +
        Ltilde * κ / (2 * beta L Ltilde * k) * (objective f g (x 0) - objective f g xstar) =
      (1 / (k : ℝ)) * (Ltilde / 2 * (‖Rinv (x 0) xstar‖ ^ 2 - ‖Rinv (x k) xstar‖ ^ 2) +
        Ltilde * κ / (2 * beta L Ltilde) * (objective f g (x 0) - objective f g xstar)) := by
    field_simp
  rw [e1]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem theorem_3_2'
    (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (Rinv : (x : M) → M → TangentSpace 𝓘(ℝ, E) x) (L Ltilde κ : ℝ) (Ω : Set M)
    (x : ℕ → M) (η : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k))
    (hP : StandingAssumptions f g grad R) (hLt : 0 < Ltilde) (hL : L < Ltilde)
    (h31 : Assumption31 (objective f g) (x 0))
    (h33 : Assumption33 f g grad R L (x 0) Ω)
    (hinv : IsInverseRetractionOn R Rinv Ω) (h34 : Assumption34 Rinv Ω κ)
    (hrun : IsRPGRun grad g R Ltilde x η)
    (hsel : ∀ k, Rinv (x k) (x (k + 1)) = η k)
    (xstar : M) (hxstar : MapClusterPt xstar atTop x)
    (k : ℕ) (hk : 1 ≤ k) :
    objective f g (x k) - objective f g xstar ≤
      (1 / (k : ℝ)) * (Ltilde / 2 * ‖Rinv (x 0) xstar‖ ^ 2 +
        Ltilde * κ / (2 * beta L Ltilde) * (objective f g (x 0) - objective f g xstar)) := by
  have h19 := eq_3_19' f g grad R Rinv L Ltilde κ Ω x η hP hLt hL h31 h33 hinv h34 hrun hsel
    xstar hxstar k hk
  obtain ⟨-, -, -, hdesc, -⟩ := rate_setup f g grad R L Ltilde Ω x η hP hL h33 hrun xstar hxstar
  have hb : 0 < beta L Ltilde := by unfold beta; linarith
  have hanti : Antitone (fun k => objective f g (x k)) := by
    apply antitone_nat_of_succ_le
    intro n
    have := hdesc n
    have : 0 ≤ beta L Ltilde * ‖η n‖ ^ 2 := by positivity
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlow : objective f g (x k) ≤ (1 / (k : ℝ)) * ∑ s ∈ Finset.range k, objective f g (x (s + 1)) := by
    have : ∑ s ∈ Finset.range k, objective f g (x k) ≤ ∑ s ∈ Finset.range k, objective f g (x (s + 1)) := by
      apply Finset.sum_le_sum
      intro s hs
      exact hanti (by simp at hs; omega)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hkpos]
    linarith
  have e1 : Ltilde / (2 * k) * (‖Rinv (x 0) xstar‖ ^ 2 - ‖Rinv (x k) xstar‖ ^ 2) +
        Ltilde * κ / (2 * beta L Ltilde * k) * (objective f g (x 0) - objective f g xstar) =
      (1 / (k : ℝ)) * (Ltilde / 2 * ‖Rinv (x 0) xstar‖ ^ 2 +
        Ltilde * κ / (2 * beta L Ltilde) * (objective f g (x 0) - objective f g xstar)) -
        Ltilde / (2 * k) * ‖Rinv (x k) xstar‖ ^ 2 := by
    field_simp; ring
  have hnn : 0 ≤ Ltilde / (2 * k) * ‖Rinv (x k) xstar‖ ^ 2 := by positivity
  linarith


theorem solution
    (f g : M → ℝ) (grad : (x : M) → TangentSpace 𝓘(ℝ, E) x)
    (R : (x : M) → TangentSpace 𝓘(ℝ, E) x → M)
    (Rinv : (x : M) → M → TangentSpace 𝓘(ℝ, E) x) (L Ltilde κ : ℝ) (Ω : Set M)
    (x : ℕ → M) (η : (k : ℕ) → TangentSpace 𝓘(ℝ, E) (x k))
    (hP : StandingAssumptions f g grad R) (hLt : 0 < Ltilde) (hL : L < Ltilde)
    (h31 : Assumption31 (objective f g) (x 0))
    (h33 : Assumption33 f g grad R L (x 0) Ω)
    (hinv : IsInverseRetractionOn R Rinv Ω) (h34 : Assumption34 Rinv Ω κ)
    (hrun : IsRPGRun grad g R Ltilde x η)
    (hsel : ∀ k, Rinv (x k) (x (k + 1)) = η k)
    (xstar : M) (hxstar : MapClusterPt xstar atTop x)
    (k : ℕ) :
    objective f g (x (k + 1)) - objective f g xstar ≤
        Ltilde / 2 * (‖Rinv (x k) xstar‖ ^ 2 - ‖Rinv (x k) xstar - η k‖ ^ 2) ∧
      Ltilde / 2 * (‖Rinv (x k) xstar‖ ^ 2 - ‖Rinv (x k) xstar - η k‖ ^ 2) ≤
        Ltilde / 2 * (‖Rinv (x k) xstar‖ ^ 2 - ‖Rinv (x (k + 1)) xstar‖ ^ 2) +
          Ltilde / 2 * κ * ‖η k‖ ^ 2 := by
  apply eq_3_17' <;> assumption
