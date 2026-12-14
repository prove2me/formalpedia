-- Prove2me | solution 1 for HOTrap.Supplement.delayed_information_chain
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-14T17:42:32.524969+00:00
-- url     : https://prove2.me/submissions/11edc61f-b1a5-4a17-ba95-65a04da993b6

import Mathlib
import Definitions.hex_4f.hex_d4.Def_HOTrap_HolderClass
import Definitions.hex_eb.hex_65.Def_HOTrap_Supplement_RandomFOAlg
import Definitions.hex_5c.hex_d1.Def_HOTrap_Supplement_effectiveCurvature

/-!
# The delayed-information chain (Lemmas 6.10, 6.11 and 6.12 combined)

A direct proof.  The hard distribution is the law of a normalised chain of `N` quadratic phases
`½⟪x_s, A_s x_s⟫ - ⟪b_s, x_s⟫` coupled by smooth gates, rescaled by `x ↦ (ε²/μ) g((μ/ε) x)`.
Each phase operator is `U D U⁻¹` with `U` Haar distributed on the orthogonal group and `D` a
fixed diagonal matrix with eigenvalues `1, 4, 16 (i+1)²`; the right-hand side is a normalised
standard Gaussian vector.

Outline (all helper declarations are in the namespace `HOTrap.DIC`):

* adaptive invariance: a matrix-vector algorithm run on a rotation-invariant instance can be
  replaced by a rotated copy whose iterates stay in a Krylov space enlarged by a few coordinate
  directions (`lift_main`);
* exclusion: a point of such a space is far from `A⁻¹ b` with overwhelming probability, by a
  polynomial lower bound on the spectrum (`spectrum_lower_bound`) and Gaussian tail bounds
  (`single_phase`);
* the chain, its regularity, the certification of near-stationary points and the locality of
  its oracle (`chain`, `chain_holder_one`, `chain_holder_high`, `chain_certify`,
  `chain_eventuallyEq_gate_off`, `chain_eventuallyEq_forcing_off`);
* simulation of a first-order algorithm by a matrix-vector algorithm for one phase (`sim_main`)
  and the sequential union bound over phases and hitting times (`core_bound`);
* rescaling and assembly (`schain_prob`, `solution`).
-/

/-!
# Orthogonal operators, reflections and stabilizer samplers

Part of the proof of `HOTrap.Supplement.delayed_information_chain`
(design: `local/hotrap/dic_design.md`).
-/

namespace HOTrap.DIC

open MeasureTheory

/-- The Euclidean space of one phase block. -/
abbrev Vec (M : ℕ) := EuclideanSpace ℝ (Fin M)

/-- The orthogonal group of `Vec M`, as the unitary elements of its operator algebra. -/
noncomputable abbrev Orth (M : ℕ) : Type := ↥(unitary (Vec M →L[ℝ] Vec M))

/-- Shortcut instance.  Without it, every search for the scalar action of `Orth M` first tries to
make `Orth M` a semiring, and that search fails slowly. -/
instance (priority := high) Orth.instSMul {M : ℕ} {Ω : Type*} [MulAction (Orth M) Ω] :
    SMul (Orth M) Ω := inferInstance

variable {M : ℕ}

/-- The action of an orthogonal operator on a vector. -/
noncomputable abbrev Orth.app (g : Orth M) (x : Vec M) : Vec M := (g : Vec M →L[ℝ] Vec M) x

theorem Orth.app_one (x : Vec M) : (1 : Orth M).app x = x := rfl

theorem Orth.app_mul (g h : Orth M) (x : Vec M) : (g * h).app x = g.app (h.app x) := rfl

theorem Orth.norm_app (g : Orth M) (x : Vec M) : ‖g.app x‖ = ‖x‖ := Unitary.norm_map g x

theorem Orth.inner_app (g : Orth M) (x y : Vec M) :
    inner ℝ (g.app x) (g.app y) = inner ℝ x y := Unitary.inner_map_map g x y

theorem Orth.inv_app_app (g : Orth M) (x : Vec M) : g⁻¹.app (g.app x) = x := by
  rw [← Orth.app_mul, inv_mul_cancel, Orth.app_one]

theorem Orth.app_inv_app (g : Orth M) (x : Vec M) : g.app (g⁻¹.app x) = x := by
  rw [← Orth.app_mul, mul_inv_cancel, Orth.app_one]

theorem Orth.app_eq_iff (g : Orth M) (x y : Vec M) : g.app x = y ↔ x = g⁻¹.app y := by
  constructor
  · rintro rfl; rw [Orth.inv_app_app]
  · rintro rfl; rw [Orth.app_inv_app]

theorem Orth.measurable_app : Measurable fun p : Orth M × Vec M => p.1.app p.2 := by
  have h : Continuous fun p : Orth M × Vec M => p.1.app p.2 := by
    have h1 : Continuous fun p : (Vec M →L[ℝ] Vec M) × Vec M => p.1 p.2 :=
      isBoundedBilinearMap_apply.continuous
    exact h1.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact h.measurable

instance : ContinuousStar (Vec M →L[ℝ] Vec M) where
  continuous_star := by
    show Continuous fun A : Vec M →L[ℝ] Vec M => ContinuousLinearMap.adjoint A
    exact (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Vec M) (F := Vec M)).continuous

instance : MeasurableInv (Orth M) := ⟨continuous_inv.measurable⟩

instance : MeasurableMul₂ (Orth M) := ⟨continuous_mul.measurable⟩

/-- `g` fixes every vector of the family `d`. -/
def Fixes {k : ℕ} (g : Orth M) (d : Fin k → Vec M) : Prop := ∀ i, g.app (d i) = d i

theorem Fixes.one {k : ℕ} (d : Fin k → Vec M) : Fixes (1 : Orth M) d := fun _ => rfl

theorem Fixes.mul {k : ℕ} {g h : Orth M} {d : Fin k → Vec M} (hg : Fixes g d) (hh : Fixes h d) :
    Fixes (g * h) d := fun i => by rw [Orth.app_mul, hh i, hg i]

theorem Fixes.inv {k : ℕ} {g : Orth M} {d : Fin k → Vec M} (hg : Fixes g d) : Fixes g⁻¹ d :=
  fun i => by
    have := Orth.inv_app_app g (d i)
    rwa [hg i] at this

theorem Fixes.init {k : ℕ} {g : Orth M} {d : Fin (k + 1) → Vec M} (hg : Fixes g d) :
    Fixes g (Fin.init d) := fun i => hg i.castSucc

theorem fixes_snoc {k : ℕ} {g : Orth M} {d : Fin k → Vec M} {v : Vec M} :
    Fixes g (Fin.snoc d v : Fin (k + 1) → Vec M) ↔ Fixes g d ∧ g.app v = v := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h i.castSucc
      simpa using this
    · have := h (Fin.last k)
      simpa using this
  · rintro ⟨h1, h2⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h2
    · simpa using h1 j

/-- The reflection that exchanges `a` and `b` (when they have the same norm); the identity when
`a = b`. -/
noncomputable def reflTo (a b : Vec M) : Orth M :=
  Unitary.linearIsometryEquiv.symm (Submodule.reflection (Submodule.span ℝ {a - b})ᗮ)

theorem reflTo_app (a b x : Vec M) :
    (reflTo a b).app x = Submodule.reflection (Submodule.span ℝ {a - b})ᗮ x := rfl

theorem reflTo_app_left {a b : Vec M} (h : ‖a‖ = ‖b‖) : (reflTo a b).app a = b := by
  rw [reflTo_app]; exact Submodule.reflection_sub h

theorem reflTo_app_of_inner {a b x : Vec M} (h : inner ℝ x a = inner ℝ x b) :
    (reflTo a b).app x = x := by
  rw [reflTo_app]
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, h, sub_self]

theorem reflTo_app_formula (a b x : Vec M) :
    (reflTo a b).app x = x - (2 * (inner ℝ (a - b) x / ‖a - b‖ ^ 2)) • (a - b) := by
  rw [reflTo_app, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  module

theorem measurable_reflTo : Measurable fun p : Vec M × Vec M => reflTo p.1 p.2 := by
  have key : Measurable fun p : Vec M × Vec M =>
      ((reflTo p.1 p.2 : Orth M) : Vec M →L[ℝ] Vec M) := by
    have h : (fun p : Vec M × Vec M => ((reflTo p.1 p.2 : Orth M) : Vec M →L[ℝ] Vec M)) =
        fun p => ContinuousLinearMap.id ℝ (Vec M) -
          (2 / ‖p.1 - p.2‖ ^ 2) • (innerSL ℝ (p.1 - p.2)).smulRight (p.1 - p.2) := by
      funext p
      ext1 x
      have := reflTo_app_formula p.1 p.2 x
      simp only [Orth.app] at this
      rw [this]
      simp only [sub_apply, ContinuousLinearMap.id_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        smul_smul]
      congr 2
      ring
    rw [h]
    have hsub : Measurable fun p : Vec M × Vec M => p.1 - p.2 := measurable_fst.sub measurable_snd
    have h2 : Continuous fun u : Vec M => (innerSL ℝ u).smulRight u := by
      have hb : IsBoundedBilinearMap ℝ fun q : (Vec M →L[ℝ] ℝ) × Vec M => q.1.smulRight q.2 :=
        isBoundedBilinearMap_smulRight
      exact hb.continuous.comp (((innerSL ℝ).continuous).prodMk continuous_id)
    have h3 : Measurable fun p : Vec M × Vec M => (2 : ℝ) / ‖p.1 - p.2‖ ^ 2 :=
      measurable_const.div ((hsub.norm).pow_const 2)
    have h4 : Measurable fun p : Vec M × Vec M =>
        (innerSL ℝ (p.1 - p.2)).smulRight (p.1 - p.2) := h2.measurable.comp hsub
    exact measurable_const.sub (h3.smul h4)
  exact key.subtype_mk

/-- A sampler for the stabilizer of the vectors `d`: it lands in the stabilizer and commutes with
right multiplication by elements of the stabilizer. -/
noncomputable def stab : (k : ℕ) → (Fin k → Vec M) → Orth M → Orth M
  | 0, _, g => g
  | k + 1, d, g =>
      reflTo ((stab k (Fin.init d) g).app (d (Fin.last k))) (d (Fin.last k)) *
        stab k (Fin.init d) g

theorem stab_fixes : ∀ (k : ℕ) (d : Fin k → Vec M) (g : Orth M), Fixes (stab k d g) d
  | 0, _, _ => fun i => i.elim0
  | k + 1, d, g => by
      have ih := stab_fixes k (Fin.init d) g
      intro i
      rw [stab, Orth.app_mul]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact reflTo_app_left (Orth.norm_app _ _)
      · have hj : (stab k (Fin.init d) g).app (d j.castSucc) = d j.castSucc := ih j
        rw [hj]
        apply reflTo_app_of_inner
        conv_lhs => rw [← hj]
        rw [Orth.inner_app]

theorem stab_mul : ∀ (k : ℕ) (d : Fin k → Vec M) (g h : Orth M), Fixes h d →
    stab k d (g * h) = stab k d g * h
  | 0, _, _, _, _ => rfl
  | k + 1, d, g, h, hh => by
      have ih := stab_mul k (Fin.init d) g h hh.init
      rw [stab, ih, Orth.app_mul, hh (Fin.last k), stab, mul_assoc]

theorem measurable_stab : ∀ k : ℕ,
    Measurable fun p : (Fin k → Vec M) × Orth M => stab k p.1 p.2
  | 0 => measurable_snd
  | k + 1 => by
      have ih := measurable_stab k
      have h1 : Measurable fun p : (Fin (k + 1) → Vec M) × Orth M =>
          stab k (Fin.init p.1) p.2 :=
        ih.comp ((measurable_pi_lambda _ fun i =>
          (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk measurable_snd)
      have h2 : Measurable fun p : (Fin (k + 1) → Vec M) × Orth M => p.1 (Fin.last k) :=
        (measurable_pi_apply _).comp measurable_fst
      have h3 : Measurable fun p : (Fin (k + 1) → Vec M) × Orth M =>
          (stab k (Fin.init p.1) p.2).app (p.1 (Fin.last k)) :=
        Orth.measurable_app.comp (h1.prodMk h2)
      have h4 := measurable_reflTo.comp (h3.prodMk h2)
      exact h4.mul h1

attribute [irreducible] reflTo

end HOTrap.DIC

/-!
# Adaptive invariance under stabilizers

`SI P ν D` says that the law `P ⊗ ν` is invariant under orthogonal maps that are chosen as a
measurable function of the data `D` (and of the side randomness) and fix every vector of the data.
It is preserved when a vector that transforms equivariantly is appended to the data.
-/

namespace HOTrap.DIC

open MeasureTheory
open scoped ENNReal

variable {M : ℕ}

theorem measurable_snoc {k : ℕ} :
    Measurable fun p : (Fin k → Vec M) × Vec M => (Fin.snoc p.1 p.2 : Fin (k + 1) → Vec M) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

section prod

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

theorem lintegral_prod_assoc' (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite μ]
    [SFinite ν] [SFinite τ] (G : α × (β × γ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ q, G q ∂(μ.prod (ν.prod τ)) = ∫⁻ c, ∫⁻ p, G (p.1, (p.2, c)) ∂(μ.prod ν) ∂τ := by
  have h1 := (measurePreserving_prodAssoc μ ν τ).lintegral_comp hG
  rw [← h1]
  exact lintegral_prod_symm' (fun a => G (MeasurableEquiv.prodAssoc a))
    (hG.comp MeasurableEquiv.prodAssoc.measurable)

theorem lintegral_prod_assoc'' (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite μ]
    [SFinite ν] [SFinite τ] (G : α × (β × γ) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ q, G q ∂(μ.prod (ν.prod τ)) = ∫⁻ p, ∫⁻ c, G (p.1, (p.2, c)) ∂τ ∂(μ.prod ν) := by
  have h1 := (measurePreserving_prodAssoc μ ν τ).lintegral_comp hG
  rw [← h1]
  exact lintegral_prod (fun a => G (MeasurableEquiv.prodAssoc a))
    (hG.comp MeasurableEquiv.prodAssoc.measurable).aemeasurable

end prod

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction (Orth M) Ω] [MeasurableSMul₂ (Orth M) Ω]

/-- Stabilizer invariance of the law `P ⊗ ν` relative to the data `D`. -/
structure SI {Z : Type*} [MeasurableSpace Z] (P : Measure Ω) (ν : Measure Z) {k : ℕ}
    (D : Ω × Z → Fin k → Vec M) : Prop where
  meas : Measurable D
  inv : ∀ (g : Orth M) (ω : Ω) (ζ : Z), Fixes g (D (ω, ζ)) → D (g • ω, ζ) = D (ω, ζ)
  law : ∀ (R : (Fin k → Vec M) × Z → Orth M), Measurable R → (∀ d ζ, Fixes (R (d, ζ)) d) →
    ∀ f : Ω × Z → ℝ≥0∞, Measurable f →
      ∫⁻ p, f (R (D p, p.2) • p.1, p.2) ∂(P.prod ν) = ∫⁻ p, f p ∂(P.prod ν)

variable {Z : Type*} [MeasurableSpace Z] {P : Measure Ω} {ν : Measure Z} {k : ℕ}

/-- The empty data: this is the invariance of `P` under each fixed orthogonal map. -/
theorem SI.base [SFinite P] [SFinite ν] (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P)
    (D : Ω × Z → Fin 0 → Vec M) : SI P ν D where
  meas := measurable_pi_lambda _ fun i => i.elim0
  inv g ω ζ _ := funext fun i => i.elim0
  law R hR _ f hf := by
    have hD : ∀ p, D p = fun i => i.elim0 := fun p => funext fun i => i.elim0
    simp only [hD]
    have hm : Measurable fun p : Ω × Z => f (R ((fun i => i.elim0), p.2) • p.1, p.2) := by
      refine hf.comp (Measurable.prodMk ?_ measurable_snd)
      exact (hR.comp (measurable_const.prodMk measurable_snd)).smul measurable_fst
    rw [lintegral_prod_symm' _ hm, lintegral_prod_symm' _ hf]
    refine lintegral_congr fun ζ => ?_
    have h2 : Measurable fun ω : Ω => f (ω, ζ) := hf.comp (measurable_id.prodMk measurable_const)
    conv_rhs => rw [← hP (R ((fun i => i.elim0), ζ))]
    rw [lintegral_map h2 (measurable_const_smul _)]

/-- Independent side randomness can be added. -/
theorem SI.dummy [SFinite P] [SFinite ν] {D : Ω × Z → Fin k → Vec M} (h : SI P ν D)
    {Z' : Type*} [MeasurableSpace Z'] (ν' : Measure Z') [SFinite ν'] :
    SI P (ν.prod ν') (fun p : Ω × (Z × Z') => D (p.1, p.2.1)) where
  meas := h.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  inv g ω ζ hg := h.inv g ω ζ.1 hg
  law R hR hfix f hf := by
    have hm : Measurable fun q : Ω × (Z × Z') => f (R (D (q.1, q.2.1), q.2) • q.1, q.2) := by
      refine hf.comp (Measurable.prodMk ?_ measurable_snd)
      refine Measurable.smul (hR.comp (Measurable.prodMk ?_ measurable_snd)) measurable_fst
      exact h.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    rw [lintegral_prod_assoc' P ν ν' _ hm, lintegral_prod_assoc' P ν ν' _ hf]
    refine lintegral_congr fun c => ?_
    exact h.law (fun q => R (q.1, (q.2, c)))
      (hR.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      (fun d ζ => hfix d (ζ, c)) (fun p => f (p.1, (p.2, c)))
      (hf.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))

omit [MeasurableSMul₂ (Orth M) Ω] in
/-- A vector that is a function of the data can be appended. -/
theorem SI.append_fn {D : Ω × Z → Fin k → Vec M} (h : SI P ν D)
    (x : (Fin k → Vec M) × Z → Vec M) (hx : Measurable x) :
    SI P ν (fun p => (Fin.snoc (D p) (x (D p, p.2)) : Fin (k + 1) → Vec M)) where
  meas := measurable_snoc.comp (h.meas.prodMk (hx.comp (h.meas.prodMk measurable_snd)))
  inv g ω ζ hg := by
    have h1 := h.inv g ω ζ (fixes_snoc.1 hg).1
    simp only [h1]
  law R hR hfix f hf := by
    have := h.law (fun q => R (Fin.snoc q.1 (x q), q.2))
      (hR.comp ((measurable_snoc.comp (measurable_fst.prodMk hx)).prodMk measurable_snd))
      (fun d ζ => (fixes_snoc.1 (hfix _ ζ)).1) f hf
    exact this

/-- The integral identity behind the step lemma. -/
theorem lintegral_stab_twist (mO : Measure (Orth M)) [IsProbabilityMeasure mO]
    [mO.IsMulRightInvariant] (d : Fin k → Vec M) (w : Vec M)
    (φ : Orth M → ℝ≥0∞) (hφ : Measurable φ) (Ψ : Orth M → Orth M) (hΨm : Measurable Ψ)
    (hΨ : ∀ g, Fixes g d → ∃ r, Fixes r (Fin.snoc d w : Fin (k + 1) → Vec M) ∧ Ψ g = g * r)
    (hΨ' : ∀ g h, Fixes g d → Fixes h (Fin.snoc d w : Fin (k + 1) → Vec M) →
      Ψ (g * h) = Ψ g * h) :
    ∫⁻ g₀, φ (Ψ (stab k d g₀)) ∂mO = ∫⁻ g₀, φ (stab k d g₀) ∂mO := by
  set d' : Fin (k + 1) → Vec M := Fin.snoc d w with hd'
  set hinv : Orth M → Orth M := fun g₁ => (stab (k + 1) d' g₁)⁻¹ with hhinv
  have hstab : Measurable fun g₀ : Orth M => stab k d g₀ :=
    (measurable_stab k).comp (measurable_const.prodMk measurable_id)
  have hhm : Measurable hinv :=
    ((measurable_stab (k + 1)).comp (measurable_const.prodMk measurable_id)).inv
  have hfix' : ∀ g₁, Fixes (hinv g₁) d' := fun g₁ => (stab_fixes (k + 1) d' g₁).inv
  have hfix : ∀ g₁, Fixes (hinv g₁) d := fun g₁ => (fixes_snoc.1 (hfix' g₁)).1
  -- first identity: insert the second sampler
  have e1 : ∀ (χ : Orth M → Orth M), Measurable χ →
      (∀ g h, Fixes g d → Fixes h d' → χ (g * h) = χ g * h) →
      ∫⁻ g₀, φ (χ (stab k d g₀)) ∂mO = ∫⁻ g₀, ∫⁻ g₁, φ (χ (stab k d g₀) * hinv g₁) ∂mO ∂mO := by
    intro χ hχ hχ'
    have hm0 : Measurable fun g₀ : Orth M => φ (χ (stab k d g₀)) := hφ.comp (hχ.comp hstab)
    calc ∫⁻ g₀, φ (χ (stab k d g₀)) ∂mO
        = ∫⁻ _g₁ : Orth M, ∫⁻ g₀, φ (χ (stab k d g₀)) ∂mO ∂mO := by
          rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ g₁, ∫⁻ g₀, φ (χ (stab k d (g₀ * hinv g₁))) ∂mO ∂mO := by
          refine lintegral_congr fun g₁ => ?_
          exact (lintegral_mul_right_eq_self (fun g₀ => φ (χ (stab k d g₀))) (hinv g₁)).symm
      _ = ∫⁻ g₁, ∫⁻ g₀, φ (χ (stab k d g₀) * hinv g₁) ∂mO ∂mO := by
          refine lintegral_congr fun g₁ => lintegral_congr fun g₀ => ?_
          rw [stab_mul k d g₀ _ (hfix g₁), hχ' _ _ (stab_fixes k d g₀) (hfix' g₁)]
      _ = ∫⁻ g₀, ∫⁻ g₁, φ (χ (stab k d g₀) * hinv g₁) ∂mO ∂mO := by
          refine lintegral_lintegral_swap ?_
          refine Measurable.aemeasurable ?_
          exact hφ.comp (((hχ.comp hstab).comp measurable_snd).mul (hhm.comp measurable_fst))
  have e2 := e1 id measurable_id (fun g h _ _ => rfl)
  simp only [id] at e2
  rw [e1 Ψ hΨm hΨ', e2]
  refine lintegral_congr fun g₀ => ?_
  obtain ⟨r, hr, hΨr⟩ := hΨ (stab k d g₀) (stab_fixes k d g₀)
  have key : ∀ g₁, Ψ (stab k d g₀) * hinv g₁ = stab k d g₀ * hinv (g₁ * r⁻¹) := by
    intro g₁
    rw [hΨr, hhinv]
    simp only
    rw [stab_mul (k + 1) d' g₁ r⁻¹ hr.inv, mul_inv_rev, inv_inv, mul_assoc]
  simp only [key]
  exact lintegral_mul_right_eq_self (fun g₁ => φ (stab k d g₀ * hinv g₁)) r⁻¹

/-- **Step lemma.** A vector that transforms equivariantly under the stabilizer of the data can be
appended to the data. -/
theorem SI.step [SFinite P] [SFinite ν] (mO : Measure (Orth M)) [IsProbabilityMeasure mO]
    [mO.IsMulRightInvariant] {D : Ω × Z → Fin k → Vec M} (h : SI P ν D)
    (v : Ω × Z → Vec M) (hv : Measurable v)
    (hequiv : ∀ (g : Orth M) (ω : Ω) (ζ : Z), Fixes g (D (ω, ζ)) → v (g • ω, ζ) = g.app (v (ω, ζ))) :
    SI P ν (fun p => (Fin.snoc (D p) (v p) : Fin (k + 1) → Vec M)) where
  meas := measurable_snoc.comp (h.meas.prodMk hv)
  inv g ω ζ hg := by
    obtain ⟨h1, h2⟩ := fixes_snoc.1 hg
    simp only [h.inv g ω ζ h1, hequiv g ω ζ h1, h2]
  law R hR hfix f hf := by
    set D' : Ω × Z → Fin (k + 1) → Vec M := fun p => Fin.snoc (D p) (v p) with hD'
    have hD'm : Measurable D' := measurable_snoc.comp (h.meas.prodMk hv)
    set F : Ω × Z → ℝ≥0∞ := fun p => f (R (D' p, p.2) • p.1, p.2) with hF
    have hFm : Measurable F :=
      hf.comp (((hR.comp (hD'm.prodMk measurable_snd)).smul measurable_fst).prodMk measurable_snd)
    have hd := h.dummy mO
    have hRs : Measurable fun q : (Fin k → Vec M) × (Z × Orth M) => stab k q.1 q.2.2 :=
      (measurable_stab k).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    -- averaging over the first sampler does not change the integral
    have avg : ∀ G : Ω × Z → ℝ≥0∞, Measurable G →
        ∫⁻ p, ∫⁻ g₀, G (stab k (D p) g₀ • p.1, p.2) ∂mO ∂(P.prod ν) = ∫⁻ p, G p ∂(P.prod ν) := by
      intro G hG
      have h1 := hd.law (fun q => stab k q.1 q.2.2) hRs (fun d ζ => stab_fixes k d _)
        (fun p => G (p.1, p.2.1)) (hG.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      have hm1 : Measurable fun q : Ω × (Z × Orth M) =>
          G (stab k (D (q.1, q.2.1)) q.2.2 • q.1, q.2.1) := by
        refine hG.comp (Measurable.prodMk ?_ (measurable_fst.comp measurable_snd))
        refine Measurable.smul (hRs.comp (Measurable.prodMk ?_ measurable_snd)) measurable_fst
        exact h.meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
      have h2 := lintegral_prod_assoc'' P ν mO
        (fun q : Ω × (Z × Orth M) => G (stab k (D (q.1, q.2.1)) q.2.2 • q.1, q.2.1)) hm1
      have h3 := lintegral_prod_assoc'' P ν mO (fun q : Ω × (Z × Orth M) => G (q.1, q.2.1))
        (hG.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      simp only at h2 h3
      rw [← h2, h1, h3]
      simp
    rw [← avg F hFm, ← avg f hf]
    refine lintegral_congr fun p => ?_
    obtain ⟨ω, ζ⟩ := p
    set d := D (ω, ζ) with hd0
    set w := v (ω, ζ) with hw0
    set φ : Orth M → ℝ≥0∞ := fun g => f (g • ω, ζ) with hφ
    set Ψ : Orth M → Orth M := fun g => R (Fin.snoc d (g.app w), ζ) * g with hΨ
    have hφm : Measurable φ := hf.comp ((measurable_id.smul measurable_const).prodMk measurable_const)
    have happ : Measurable fun g : Orth M => g.app w :=
      Orth.measurable_app.comp (measurable_id.prodMk measurable_const)
    have hΨm : Measurable Ψ := by
      refine Measurable.mul (hR.comp (Measurable.prodMk ?_ measurable_const)) measurable_id
      exact measurable_snoc.comp (measurable_const.prodMk happ)
    have hFφ : ∀ g, Fixes g d → F (g • ω, ζ) = φ (Ψ g) := by
      intro g hg
      simp only [hF, hD', hφ, hΨ, h.inv g ω ζ hg, hequiv g ω ζ hg, mul_smul]
      rfl
    have h1 : ∀ g, Fixes g d → ∃ r, Fixes r (Fin.snoc d w : Fin (k + 1) → Vec M) ∧ Ψ g = g * r := by
      intro g hg
      obtain ⟨hρ1, hρ2⟩ := fixes_snoc.1 (hfix (Fin.snoc d (g.app w)) ζ)
      refine ⟨g⁻¹ * R (Fin.snoc d (g.app w), ζ) * g, fixes_snoc.2 ⟨(hg.inv.mul hρ1).mul hg, ?_⟩, ?_⟩
      · rw [Orth.app_mul, Orth.app_mul, hρ2, Orth.inv_app_app]
      · simp only [hΨ]; group
    have h2 : ∀ g h', Fixes g d → Fixes h' (Fin.snoc d w : Fin (k + 1) → Vec M) →
        Ψ (g * h') = Ψ g * h' := by
      intro g h' _ hh'
      simp only [hΨ]
      rw [Orth.app_mul, (fixes_snoc.1 hh').2, mul_assoc]
    have := lintegral_stab_twist mO d w φ hφm Ψ hΨm h1 h2
    calc ∫⁻ g₀, F (stab k d g₀ • ω, ζ) ∂mO = ∫⁻ g₀, φ (Ψ (stab k d g₀)) ∂mO :=
          lintegral_congr fun g₀ => hFφ _ (stab_fixes k d g₀)
      _ = ∫⁻ g₀, φ (stab k d g₀) ∂mO := this

end HOTrap.DIC

/-!
# The Haar probability on the orthogonal group and the one-phase instance space
-/

namespace HOTrap.DIC

open MeasureTheory ProbabilityTheory

variable {M : ℕ}

instance : CompactSpace (Orth M) := by
  have hcl : IsClosed (unitary (Vec M →L[ℝ] Vec M) : Set (Vec M →L[ℝ] Vec M)) := isClosed_unitary
  have hbd : Bornology.IsBounded (unitary (Vec M →L[ℝ] Vec M) : Set (Vec M →L[ℝ] Vec M)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun U hU => ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact (Unitary.norm_map (⟨U, hU⟩ : Orth M) x).le
  exact isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hcl hbd)

/-- The Haar probability measure on the orthogonal group (left invariant). -/
noncomputable def haarO (M : ℕ) : Measure (Orth M) := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure (haarO M) :=
  ⟨by simpa [haarO] using (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Orth M))))⟩

instance : (haarO M).IsMulLeftInvariant := by
  unfold haarO; infer_instance

/-- A right invariant probability measure on the orthogonal group. -/
noncomputable def haarR (M : ℕ) : Measure (Orth M) := (haarO M).inv

instance : (haarR M).IsMulRightInvariant := by
  unfold haarR; infer_instance

instance : IsProbabilityMeasure (haarR M) := by
  unfold haarR Measure.inv
  exact Measure.isProbabilityMeasure_map measurable_inv.aemeasurable

/-- A one-phase instance: an orthogonal frame and a Gaussian direction. -/
def PInst (M : ℕ) : Type := Orth M × Vec M

instance : MeasurableSpace (PInst M) := inferInstanceAs (MeasurableSpace (Orth M × Vec M))

/-- The frame of an instance. -/
def PInst.frame (ω : PInst M) : Orth M := ω.1

/-- The direction vector of an instance. -/
def PInst.dir (ω : PInst M) : Vec M := ω.2

theorem PInst.measurable_frame : Measurable (PInst.frame : PInst M → Orth M) := measurable_fst

theorem PInst.measurable_dir : Measurable (PInst.dir : PInst M → Vec M) := measurable_snd

noncomputable instance : MulAction (Orth M) (PInst M) where
  smul g ω := (g * ω.1, g.app ω.2)
  one_smul ω := by
    show ((1 : Orth M) * ω.1, (1 : Orth M).app ω.2) = ω
    rw [one_mul, Orth.app_one]
    rfl
  mul_smul g h ω := by
    show ((g * h) * ω.1, (g * h).app ω.2) = (g * (h * ω.1), g.app (h.app ω.2))
    rw [mul_assoc, Orth.app_mul]

theorem PInst.smul_frame (g : Orth M) (ω : PInst M) : (g • ω).frame = g * ω.frame := rfl

theorem PInst.smul_dir (g : Orth M) (ω : PInst M) : (g • ω).dir = g.app ω.dir := rfl

instance : MeasurableSMul₂ (Orth M) (PInst M) where
  measurable_smul := by
    have h1 : Measurable fun p : Orth M × PInst M => p.1 * p.2.1 :=
      measurable_fst.mul (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun p : Orth M × PInst M => p.1.app p.2.2 :=
      Orth.measurable_app.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact h1.prodMk h2

/-- The law of a one-phase instance. -/
noncomputable def phaseLaw (M : ℕ) : Measure (PInst M) :=
  (haarO M).prod (stdGaussian (Vec M))

instance : IsProbabilityMeasure (phaseLaw M) :=
  (inferInstance : @IsProbabilityMeasure (Orth M × Vec M) _
    ((haarO M).prod (stdGaussian (Vec M))))

theorem stdGaussian_map_app (g : Orth M) :
    (stdGaussian (Vec M)).map (fun x => g.app x) = stdGaussian (Vec M) :=
  stdGaussian_map (Unitary.linearIsometryEquiv g)

theorem phaseLaw_map_smul (g : Orth M) :
    (phaseLaw M).map (fun ω => g • ω) = phaseLaw M := by
  have h1 : Measurable fun U : Orth M => g * U := measurable_const_mul g
  have h2 : Measurable fun x : Vec M => g.app x :=
    Orth.measurable_app.comp (measurable_const.prodMk measurable_id)
  have h := Measure.map_prod_map (haarO M) (stdGaussian (Vec M)) h1 h2
  rw [map_mul_left_eq_self, stdGaussian_map_app] at h
  exact h.symm

end HOTrap.DIC

/-!
# Measurable Gram–Schmidt residuals, fresh directions and the swap reflection
-/

namespace HOTrap.DIC

variable {M : ℕ}

theorem Fixes.app_of_mem_span {k : ℕ} {g : Orth M} {d : Fin k → Vec M} (hg : Fixes g d)
    {x : Vec M} (hx : x ∈ Submodule.span ℝ (Set.range d)) : g.app x = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hg i
  | zero => exact map_zero _
  | add y z _ _ hy hz =>
    show (g : Vec M →L[ℝ] Vec M) (y + z) = y + z
    rw [map_add]; exact congrArg₂ (· + ·) hy hz
  | smul a y _ hy =>
    show (g : Vec M →L[ℝ] Vec M) (a • y) = a • y
    rw [map_smul]; exact congrArg (a • ·) hy

theorem span_range_init_le {k : ℕ} (d : Fin (k + 1) → Vec M) :
    Submodule.span ℝ (Set.range (Fin.init d)) ≤ Submodule.span ℝ (Set.range d) := by
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨i.castSucc, rfl⟩

/-- The residual of `v` after removing its components along the span of the family `d`. -/
noncomputable def resid : (k : ℕ) → (Fin k → Vec M) → Vec M → Vec M
  | 0, _, v => v
  | k + 1, d, v =>
      resid k (Fin.init d) v -
        (inner ℝ (resid k (Fin.init d) (d (Fin.last k))) (resid k (Fin.init d) v) /
          ‖resid k (Fin.init d) (d (Fin.last k))‖ ^ 2) • resid k (Fin.init d) (d (Fin.last k))

theorem sub_resid_mem : ∀ (k : ℕ) (d : Fin k → Vec M) (v : Vec M),
    v - resid k d v ∈ Submodule.span ℝ (Set.range d)
  | 0, _, v => by simp [resid]
  | k + 1, d, v => by
    have h1 := span_range_init_le d (sub_resid_mem k (Fin.init d) v)
    have h2 := span_range_init_le d (sub_resid_mem k (Fin.init d) (d (Fin.last k)))
    have h3 : d (Fin.last k) ∈ Submodule.span ℝ (Set.range d) :=
      Submodule.subset_span ⟨_, rfl⟩
    have h4 : resid k (Fin.init d) (d (Fin.last k)) ∈ Submodule.span ℝ (Set.range d) := by
      have := Submodule.sub_mem _ h3 h2
      simpa using this
    have h5 := Submodule.add_mem _ h1 (Submodule.smul_mem _
      (inner ℝ (resid k (Fin.init d) (d (Fin.last k))) (resid k (Fin.init d) v) /
          ‖resid k (Fin.init d) (d (Fin.last k))‖ ^ 2) h4)
    rw [resid]
    convert h5 using 1
    abel

theorem inner_resid_of_mem_span {k : ℕ} {d : Fin k → Vec M} {y : Vec M}
    (hy : ∀ j, inner ℝ y (d j) = 0) {x : Vec M} (hx : x ∈ Submodule.span ℝ (Set.range d)) :
    inner ℝ y x = 0 := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact hy i
  | zero => exact inner_zero_right _
  | add z z' _ _ hz hz' => rw [inner_add_right, hz, hz', add_zero]
  | smul a z _ hz => rw [inner_smul_right, hz, mul_zero]

theorem inner_resid : ∀ (k : ℕ) (d : Fin k → Vec M) (v : Vec M) (j : Fin k),
    inner ℝ (resid k d v) (d j) = 0
  | 0, _, _, j => j.elim0
  | k + 1, d, v, j => by
    have ihv := inner_resid k (Fin.init d) v
    have ihu := inner_resid k (Fin.init d) (d (Fin.last k))
    rw [resid]
    set u := resid k (Fin.init d) (d (Fin.last k)) with hu
    set w := resid k (Fin.init d) v with hw
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · -- the last vector
      have hmem := sub_resid_mem k (Fin.init d) (d (Fin.last k))
      have hperp : ∀ i, inner ℝ (w - (inner ℝ u w / ‖u‖ ^ 2) • u) (Fin.init d i) = 0 := by
        intro i
        rw [inner_sub_left, inner_smul_left, ihv i, ihu i]
        simp
      have h1 := inner_resid_of_mem_span hperp hmem
      rw [← hu] at h1
      have h2 : inner ℝ (w - (inner ℝ u w / ‖u‖ ^ 2) • u) u = 0 := by
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
        by_cases h0 : u = 0
        · simp [h0]
        · have : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
          simp only [conj_trivial]
          rw [div_mul_cancel₀ _ this, real_inner_comm u w, sub_self]
      have h3 : d (Fin.last k) = u + (d (Fin.last k) - u) := by abel
      rw [h3, inner_add_right, h2, h1, add_zero]
    · have : d j'.castSucc = Fin.init d j' := rfl
      rw [this, inner_sub_left, inner_smul_left, ihv j', ihu j']
      simp

theorem measurable_resid : ∀ k : ℕ,
    Measurable fun p : (Fin k → Vec M) × Vec M => resid k p.1 p.2
  | 0 => measurable_snd
  | k + 1 => by
    have ih := measurable_resid k
    have hinit : Measurable fun p : (Fin (k + 1) → Vec M) × Vec M => Fin.init p.1 :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply i.castSucc).comp measurable_fst
    have hlast : Measurable fun p : (Fin (k + 1) → Vec M) × Vec M => p.1 (Fin.last k) :=
      (measurable_pi_apply _).comp measurable_fst
    have hu : Measurable fun p : (Fin (k + 1) → Vec M) × Vec M =>
        resid k (Fin.init p.1) (p.1 (Fin.last k)) := ih.comp (hinit.prodMk hlast)
    have hw : Measurable fun p : (Fin (k + 1) → Vec M) × Vec M =>
        resid k (Fin.init p.1) p.2 := ih.comp (hinit.prodMk measurable_snd)
    have hc : Measurable fun p : (Fin (k + 1) → Vec M) × Vec M =>
        inner ℝ (resid k (Fin.init p.1) (p.1 (Fin.last k))) (resid k (Fin.init p.1) p.2) /
          ‖resid k (Fin.init p.1) (p.1 (Fin.last k))‖ ^ 2 :=
      (hu.inner hw).div (hu.norm.pow_const 2)
    exact hw.sub (hc.smul hu)

/-- The `j`-th coordinate vector (zero if `j` is out of range). -/
noncomputable def ecoord (j : ℕ) : Vec M :=
  if h : j < M then EuclideanSpace.single (⟨j, h⟩ : Fin M) (1 : ℝ) else 0

theorem linearIndependent_ecoord {K : ℕ} (hK : K ≤ M) :
    LinearIndependent ℝ (fun j : Fin K => (ecoord (j : ℕ) : Vec M)) := by
  have h1 : Orthonormal ℝ (fun j : Fin K => EuclideanSpace.basisFun (Fin M) ℝ (Fin.castLE hK j)) :=
    (EuclideanSpace.basisFun (Fin M) ℝ).orthonormal.comp _ (Fin.castLE_injective hK)
  have h2 : (fun j : Fin K => (ecoord (j : ℕ) : Vec M)) =
      fun j : Fin K => EuclideanSpace.basisFun (Fin M) ℝ (Fin.castLE hK j) := by
    funext j
    have hj : (j : ℕ) < M := lt_of_lt_of_le j.2 hK
    simp only [ecoord, hj, dif_pos, EuclideanSpace.basisFun_apply]
    rfl
  rw [h2]
  exact h1.linearIndependent

/-- The span of the first `K` coordinate vectors together with the family `d`. -/
def spanWith (K : ℕ) {k : ℕ} (d : Fin k → Vec M) : Submodule ℝ (Vec M) :=
  Submodule.span ℝ (Set.range d) ⊔ Submodule.span ℝ (Set.range fun j : Fin K => (ecoord (j : ℕ) : Vec M))

/-- The first nonzero residual among those of the coordinate vectors `e_0, …, e_{K-1}`. -/
noncomputable def fresh : (K : ℕ) → {k : ℕ} → (Fin k → Vec M) → Vec M
  | 0, _, _ => 0
  | K + 1, k, d => if fresh K d = 0 then resid k d (ecoord K) else fresh K d

theorem inner_fresh : ∀ (K : ℕ) {k : ℕ} (d : Fin k → Vec M) (j : Fin k),
    inner ℝ (fresh K d) (d j) = 0
  | 0, _, _, _ => inner_zero_left _
  | K + 1, k, d, j => by
    rw [fresh]
    split_ifs
    · exact inner_resid k d _ j
    · exact inner_fresh K d j

theorem spanWith_mono {K K' : ℕ} (h : K ≤ K') {k : ℕ} (d : Fin k → Vec M) :
    spanWith K d ≤ spanWith K' d := by
  refine sup_le_sup le_rfl (Submodule.span_mono ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨Fin.castLE h j, rfl⟩

theorem fresh_mem : ∀ (K : ℕ) {k : ℕ} (d : Fin k → Vec M), fresh K d ∈ spanWith K d
  | 0, _, _ => Submodule.zero_mem _
  | K + 1, k, d => by
    rw [fresh]
    split_ifs
    · have h1 : ecoord K - resid k d (ecoord K) ∈ spanWith (K + 1) d :=
        Submodule.mem_sup_left (sub_resid_mem k d _)
      have h2 : (ecoord K : Vec M) ∈ spanWith (K + 1) d :=
        Submodule.mem_sup_right (Submodule.subset_span ⟨Fin.last K, rfl⟩)
      have := Submodule.sub_mem _ h2 h1
      simpa using this
    · exact spanWith_mono (Nat.le_succ K) d (fresh_mem K d)

theorem resid_eq_zero_of_fresh : ∀ (K : ℕ) {k : ℕ} (d : Fin k → Vec M), fresh K d = 0 →
    ∀ j, j < K → resid k d (ecoord j) = 0
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | K + 1, k, d, h, j, hj => by
    rw [fresh] at h
    by_cases h0 : fresh K d = 0
    · rw [if_pos h0] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact resid_eq_zero_of_fresh K d h0 j hlt
      · exact h
    · rw [if_neg h0] at h
      exact absurd h h0

theorem fresh_ne_zero {K k : ℕ} (hk : k < K) (hK : K ≤ M) (d : Fin k → Vec M) :
    fresh K d ≠ 0 := by
  intro h
  have hall := resid_eq_zero_of_fresh K d h
  have hmem : ∀ j : Fin K, (ecoord (j : ℕ) : Vec M) ∈ Submodule.span ℝ (Set.range d) := by
    intro j
    have := sub_resid_mem k d (ecoord (j : ℕ))
    rwa [hall j j.2, sub_zero] at this
  have hli := linearIndependent_ecoord (M := M) hK
  have hli' : LinearIndependent ℝ
      (fun j : Fin K => (⟨ecoord (j : ℕ), hmem j⟩ : Submodule.span ℝ (Set.range d))) := by
    apply LinearIndependent.of_comp (Submodule.span ℝ (Set.range d)).subtype
    exact hli
  have h1 := hli'.fintype_card_le_finrank
  have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range d)) ≤ Fintype.card (Fin k) :=
    finrank_range_le_card d
  simp only [Fintype.card_fin] at h1 h2
  omega

theorem measurable_fresh : ∀ (K k : ℕ), Measurable fun d : Fin k → Vec M => fresh K d
  | 0, _ => measurable_const
  | K + 1, k => by
    have ih := measurable_fresh K k
    have hr : Measurable fun d : Fin k → Vec M => resid k d (ecoord K) :=
      (measurable_resid k).comp (measurable_id.prodMk measurable_const)
    have hset : MeasurableSet {d : Fin k → Vec M | fresh K d = 0} :=
      ih (measurableSet_singleton 0)
    exact Measurable.ite hset hr ih

/-- The reflection that fixes the family `d` and moves the residual of `v` onto the fresh
direction. -/
noncomputable def swapR (K : ℕ) {k : ℕ} (d : Fin k → Vec M) (v : Vec M) : Orth M :=
  reflTo (resid k d v) ((‖resid k d v‖ / ‖fresh K d‖) • fresh K d)

theorem swapR_fixes (K : ℕ) {k : ℕ} (d : Fin k → Vec M) (v : Vec M) : Fixes (swapR K d v) d := by
  intro j
  apply reflTo_app_of_inner
  rw [real_inner_comm, inner_resid k d v j, real_inner_comm, inner_smul_left, inner_fresh K d j]
  simp

theorem swapR_app_mem {K k : ℕ} (hk : k < K) (hK : K ≤ M) (d : Fin k → Vec M) (v : Vec M) :
    (swapR K d v).app v ∈ spanWith K d := by
  have hφ := fresh_ne_zero hk hK d
  have hnorm : ‖resid k d v‖ = ‖(‖resid k d v‖ / ‖fresh K d‖) • fresh K d‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hφ)]
  have h1 : (swapR K d v).app (resid k d v) = (‖resid k d v‖ / ‖fresh K d‖) • fresh K d :=
    reflTo_app_left hnorm
  have h2 : (swapR K d v).app (v - resid k d v) = v - resid k d v :=
    (swapR_fixes K d v).app_of_mem_span (sub_resid_mem k d v)
  have h3 : (swapR K d v).app v =
      (v - resid k d v) + (‖resid k d v‖ / ‖fresh K d‖) • fresh K d := by
    have hv : v = (v - resid k d v) + resid k d v := by abel
    have h4 : (swapR K d v).app v = (swapR K d v).app ((v - resid k d v) + resid k d v) :=
      congrArg (swapR K d v).app hv
    have h5 : (swapR K d v).app ((v - resid k d v) + resid k d v) =
        (swapR K d v).app (v - resid k d v) + (swapR K d v).app (resid k d v) :=
      map_add ((swapR K d v : Orth M) : Vec M →L[ℝ] Vec M) _ _
    rw [h4, h5, h2, h1]
  rw [h3]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (sub_resid_mem k d v))
    (Submodule.smul_mem _ _ (fresh_mem K d))

theorem measurable_swapR (K k : ℕ) :
    Measurable fun p : (Fin k → Vec M) × Vec M => swapR K p.1 p.2 := by
  have hr := measurable_resid (M := M) k
  have hf : Measurable fun p : (Fin k → Vec M) × Vec M => fresh K p.1 :=
    (measurable_fresh K k).comp measurable_fst
  have hc : Measurable fun p : (Fin k → Vec M) × Vec M => ‖resid k p.1 p.2‖ / ‖fresh K p.1‖ :=
    (hr.norm).div hf.norm
  have hb : Measurable fun p : (Fin k → Vec M) × Vec M =>
      (‖resid k p.1 p.2‖ / ‖fresh K p.1‖) • fresh K p.1 := hc.smul hf
  have hpair : Measurable fun p : (Fin k → Vec M) × Vec M =>
      (resid k p.1 p.2, (‖resid k p.1 p.2‖ / ‖fresh K p.1‖) • fresh K p.1) := hr.prodMk hb
  have := measurable_reflTo.comp hpair
  exact this

attribute [irreducible] swapR

end HOTrap.DIC

/-!
# Matrix-vector algorithms and the lifting construction

A matrix-vector algorithm interacting with an equivariant random instance can be coupled with a
"virtual" run in which every query is a combination of earlier answers, of the disclosed vector and
of a few fixed coordinate vectors.
-/

namespace HOTrap.DIC

open MeasureTheory
open scoped ENNReal

variable {M : ℕ}

theorem measurable_init {k : ℕ} :
    Measurable fun d : Fin (k + 1) → Vec M => (Fin.init d : Fin k → Vec M) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.castSucc

/-- The disclosed vector at step `n`: `b` from step `r` on, zero before. -/
def gateVec (r n : ℕ) (b : Vec M) : Vec M := if r ≤ n then b else 0

theorem gateVec_app (r n : ℕ) (g : Orth M) (b : Vec M) :
    gateVec r n (g.app b) = g.app (gateVec r n b) := by
  unfold gateVec
  split_ifs
  · rfl
  · exact (map_zero (g : Vec M →L[ℝ] Vec M)).symm

theorem measurable_gateVec (r n : ℕ) : Measurable (gateVec r n : Vec M → Vec M) := by
  by_cases h : r ≤ n
  · have : (gateVec r n : Vec M → Vec M) = id := by funext b; simp [gateVec, h]
    rw [this]; exact measurable_id
  · have : (gateVec r n : Vec M → Vec M) = fun _ => 0 := by funext b; simp [gateVec, h]
    rw [this]; exact measurable_const

/-- A deterministic adaptive matrix-vector algorithm: the `n`-th point is a measurable function of
the earlier answers and of the disclosed vector. -/
structure MVAlg (M : ℕ) where
  /-- The query rule. -/
  query : (n : ℕ) → (Fin n → Vec M) × Vec M → Vec M
  meas : ∀ n, Measurable (query n)

namespace MVAlg

variable (𝒜 : MVAlg M)

/-- The answers to the first `n` queries, with disclosure index `r`. -/
noncomputable def ans (r : ℕ) (A : Vec M → Vec M) (b : Vec M) : (n : ℕ) → Fin n → Vec M
  | 0 => fun i => i.elim0
  | n + 1 => Fin.snoc (ans r A b n) (A (𝒜.query n (ans r A b n, gateVec r n b)))

/-- The `n`-th point of the run. -/
noncomputable def pt (r : ℕ) (A : Vec M → Vec M) (b : Vec M) (n : ℕ) : Vec M :=
  𝒜.query n (𝒜.ans r A b n, gateVec r n b)

theorem ans_succ (r : ℕ) (A : Vec M → Vec M) (b : Vec M) (n : ℕ) :
    𝒜.ans r A b (n + 1) = Fin.snoc (𝒜.ans r A b n) (A (𝒜.pt r A b n)) := rfl

end MVAlg

/-- An equivariant family of matrix-vector instances. -/
structure EqInst (M : ℕ) (Ω : Type*) [MeasurableSpace Ω] [MulAction (Orth M) Ω] where
  /-- The operator. -/
  A : Ω → Vec M →L[ℝ] Vec M
  /-- The right-hand side. -/
  b : Ω → Vec M
  measA : Measurable fun p : Ω × Vec M => A p.1 p.2
  measb : Measurable b
  A_smul : ∀ (g : Orth M) (ω : Ω) (x : Vec M), A (g • ω) (g.app x) = g.app (A ω x)
  b_smul : ∀ (g : Orth M) (ω : Ω), b (g • ω) = g.app (b ω)

/-- The number of data vectors after `n` steps. -/
def ksz : ℕ → ℕ
  | 0 => 0
  | n + 1 => ksz n + 1 + 1 + 1

theorem ksz_eq (n : ℕ) : ksz n = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ksz, ih]; ring

section lift

variable (𝒜 : MVAlg M) (K : ℕ)

/-- The real query at step `n`, from the state (rotation, answers) and the disclosed vector. -/
noncomputable def lreal (n : ℕ) (st : Orth M × (Fin n → Vec M)) (β : Vec M) : Vec M :=
  𝒜.query n (st.2, st.1⁻¹.app β)

/-- The swap rotation of step `n`. -/
noncomputable def lrot (n : ℕ) (st : Orth M × (Fin n → Vec M)) {k : ℕ}
    (d1 : Fin (k + 1) → Vec M) : Orth M :=
  swapR K d1 (st.1.app (lreal 𝒜 n st (d1 (Fin.last k))))

/-- The virtual query of step `n`. -/
noncomputable def lvirt (n : ℕ) (st : Orth M × (Fin n → Vec M)) {k : ℕ}
    (d1 : Fin (k + 1) → Vec M) : Vec M :=
  (lrot 𝒜 K n st d1).app (st.1.app (lreal 𝒜 n st (d1 (Fin.last k))))

/-- The state after step `n`. -/
noncomputable def lstep (n : ℕ) (st : Orth M × (Fin n → Vec M)) {k : ℕ}
    (d1 : Fin (k + 1) → Vec M) (a : Vec M) : Orth M × (Fin (n + 1) → Vec M) :=
  (lrot 𝒜 K n st d1 * st.1, Fin.snoc st.2 ((lrot 𝒜 K n st d1 * st.1)⁻¹.app a))

/-- The state (accumulated rotation, real answers) as a function of the virtual data. -/
noncomputable def lstate : (n : ℕ) → (Fin (ksz n) → Vec M) → Orth M × (Fin n → Vec M)
  | 0, _ => (1, fun i => i.elim0)
  | n + 1, d =>
      lstep 𝒜 K n
        (lstate n (Fin.init (Fin.init (Fin.init (d : Fin (ksz n + 1 + 1 + 1) → Vec M)))))
        (Fin.init (Fin.init (d : Fin (ksz n + 1 + 1 + 1) → Vec M)))
        (d (Fin.last (ksz n + 1 + 1)))

/-- The swap rotation of step `n` as a function of the data extended by the disclosed vector. -/
noncomputable def rotF (n : ℕ) (d1 : Fin (ksz n + 1) → Vec M) : Orth M :=
  lrot 𝒜 K n (lstate 𝒜 K n (Fin.init d1)) d1

/-- The virtual query of step `n` as a function of the data extended by the disclosed vector. -/
noncomputable def xhF (n : ℕ) (d1 : Fin (ksz n + 1) → Vec M) : Vec M :=
  lvirt 𝒜 K n (lstate 𝒜 K n (Fin.init d1)) d1

/-- The data after step `n`. -/
noncomputable def dnext (n : ℕ) (d0 : Fin (ksz n) → Vec M) (β : Vec M) (A : Vec M → Vec M) :
    Fin (ksz n + 1 + 1 + 1) → Vec M :=
  Fin.snoc (Fin.snoc (Fin.snoc d0 β : Fin (ksz n + 1) → Vec M)
      (xhF 𝒜 K n (Fin.snoc d0 β)) : Fin (ksz n + 1 + 1) → Vec M)
    (A (xhF 𝒜 K n (Fin.snoc d0 β)))

theorem lstate_succ (n : ℕ) (d : Fin (ksz n + 1 + 1 + 1) → Vec M) :
    lstate 𝒜 K (n + 1) d =
      lstep 𝒜 K n (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))) (Fin.init (Fin.init d))
        (d (Fin.last (ksz n + 1 + 1))) := rfl

theorem lstate_dnext (n : ℕ) (d0 : Fin (ksz n) → Vec M) (β : Vec M) (A : Vec M → Vec M) :
    lstate 𝒜 K (n + 1) (dnext 𝒜 K n d0 β A) =
      lstep 𝒜 K n (lstate 𝒜 K n d0) (Fin.snoc d0 β : Fin (ksz n + 1) → Vec M)
        (A (xhF 𝒜 K n (Fin.snoc d0 β))) := by
  rw [lstate_succ]
  simp only [dnext, Fin.init_snoc, Fin.snoc_last]

theorem rotF_def (n : ℕ) (d1 : Fin (ksz n + 1) → Vec M) :
    rotF 𝒜 K n d1 = swapR K d1 ((lstate 𝒜 K n (Fin.init d1)).1.app
      (𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
        (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n)))))) := rfl

theorem xhF_def (n : ℕ) (d1 : Fin (ksz n + 1) → Vec M) :
    xhF 𝒜 K n d1 = (rotF 𝒜 K n d1).app ((lstate 𝒜 K n (Fin.init d1)).1.app
      (𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
        (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n)))))) := rfl

theorem measurable_lstate_aux (n : ℕ) (h : Measurable (lstate 𝒜 K n)) :
    Measurable (rotF 𝒜 K n) ∧ Measurable (xhF 𝒜 K n) := by
  have hst : Measurable fun d1 : Fin (ksz n + 1) → Vec M => lstate 𝒜 K n (Fin.init d1) :=
    h.comp measurable_init
  have hst1 : Measurable fun d1 : Fin (ksz n + 1) → Vec M => (lstate 𝒜 K n (Fin.init d1)).1 :=
    measurable_fst.comp hst
  have hst2 : Measurable fun d1 : Fin (ksz n + 1) → Vec M => (lstate 𝒜 K n (Fin.init d1)).2 :=
    measurable_snd.comp hst
  have hβ : Measurable fun d1 : Fin (ksz n + 1) → Vec M => d1 (Fin.last (ksz n)) :=
    measurable_pi_apply _
  have hib : Measurable fun d1 : Fin (ksz n + 1) → Vec M =>
      (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n))) :=
    Orth.measurable_app.comp (hst1.inv.prodMk hβ)
  have hx : Measurable fun d1 : Fin (ksz n + 1) → Vec M =>
      𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
        (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n)))) :=
    (𝒜.meas n).comp (hst2.prodMk hib)
  have hv : Measurable fun d1 : Fin (ksz n + 1) → Vec M =>
      (lstate 𝒜 K n (Fin.init d1)).1.app
        (𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
          (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n))))) :=
    Orth.measurable_app.comp (hst1.prodMk hx)
  have hR : Measurable (rotF 𝒜 K n) := by
    have e : rotF 𝒜 K n = fun d1 => swapR K d1 ((lstate 𝒜 K n (Fin.init d1)).1.app
        (𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
          (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n)))))) :=
      funext (rotF_def 𝒜 K n)
    rw [e]
    have hpair : Measurable fun d1 : Fin (ksz n + 1) → Vec M =>
        (d1, (lstate 𝒜 K n (Fin.init d1)).1.app
          (𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
            (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n)))))) :=
      measurable_id.prodMk hv
    have := (measurable_swapR K (ksz n + 1)).comp hpair
    exact this
  refine ⟨hR, ?_⟩
  have e : xhF 𝒜 K n = fun d1 => (rotF 𝒜 K n d1).app ((lstate 𝒜 K n (Fin.init d1)).1.app
      (𝒜.query n ((lstate 𝒜 K n (Fin.init d1)).2,
        (lstate 𝒜 K n (Fin.init d1)).1⁻¹.app (d1 (Fin.last (ksz n)))))) :=
    funext (xhF_def 𝒜 K n)
  rw [e]
  have := Orth.measurable_app.comp (hR.prodMk hv)
  exact this

theorem lstep_def (n : ℕ) (st : Orth M × (Fin n → Vec M)) {k : ℕ} (d1 : Fin (k + 1) → Vec M)
    (a : Vec M) :
    lstep 𝒜 K n st d1 a =
      (lrot 𝒜 K n st d1 * st.1, Fin.snoc st.2 ((lrot 𝒜 K n st d1 * st.1)⁻¹.app a)) := rfl

theorem lstate_succ' (n : ℕ) (d : Fin (ksz n + 1 + 1 + 1) → Vec M) :
    lstate 𝒜 K (n + 1) d =
      (rotF 𝒜 K n (Fin.init (Fin.init d)) * (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1,
        Fin.snoc (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).2
          ((rotF 𝒜 K n (Fin.init (Fin.init d)) *
            (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1)⁻¹.app
              (d (Fin.last (ksz n + 1 + 1))))) := rfl

theorem measurable_lstate : ∀ n : ℕ, Measurable (lstate 𝒜 K n)
  | 0 => measurable_const
  | n + 1 => by
    have ih := measurable_lstate n
    obtain ⟨hR, -⟩ := measurable_lstate_aux 𝒜 K n ih
    have hi2 : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        (Fin.init (Fin.init d) : Fin (ksz n + 1) → Vec M) := measurable_init.comp measurable_init
    have hi3 : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        (Fin.init (Fin.init (Fin.init d)) : Fin (ksz n) → Vec M) := measurable_init.comp hi2
    have hst : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d))) := ih.comp hi3
    have hW : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        rotF 𝒜 K n (Fin.init (Fin.init d)) * (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1 :=
      (hR.comp hi2).mul (measurable_fst.comp hst)
    have hlast : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        d (Fin.last (ksz n + 1 + 1)) := measurable_pi_apply _
    have ha : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        (rotF 𝒜 K n (Fin.init (Fin.init d)) *
          (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1)⁻¹.app
            (d (Fin.last (ksz n + 1 + 1))) :=
      Orth.measurable_app.comp (hW.inv.prodMk hlast)
    have hs : Measurable fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        (Fin.snoc (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).2
          ((rotF 𝒜 K n (Fin.init (Fin.init d)) *
            (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1)⁻¹.app
              (d (Fin.last (ksz n + 1 + 1)))) : Fin (n + 1) → Vec M) :=
      measurable_snoc.comp ((measurable_snd.comp hst).prodMk ha)
    have e : lstate 𝒜 K (n + 1) = fun d : Fin (ksz n + 1 + 1 + 1) → Vec M =>
        (rotF 𝒜 K n (Fin.init (Fin.init d)) * (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1,
          (Fin.snoc (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).2
            ((rotF 𝒜 K n (Fin.init (Fin.init d)) *
              (lstate 𝒜 K n (Fin.init (Fin.init (Fin.init d)))).1)⁻¹.app
                (d (Fin.last (ksz n + 1 + 1)))) : Fin (n + 1) → Vec M)) :=
      funext (lstate_succ' 𝒜 K n)
    rw [e]
    exact hW.prodMk hs

theorem measurable_rotF (n : ℕ) : Measurable (rotF 𝒜 K n) :=
  (measurable_lstate_aux 𝒜 K n (measurable_lstate 𝒜 K n)).1

theorem measurable_xhF (n : ℕ) : Measurable (xhF 𝒜 K n) :=
  (measurable_lstate_aux 𝒜 K n (measurable_lstate 𝒜 K n)).2

theorem rotF_fixes (n : ℕ) (d1 : Fin (ksz n + 1) → Vec M) : Fixes (rotF 𝒜 K n d1) d1 :=
  swapR_fixes K d1 _

end lift


theorem SI.law_unit {Ω : Type*} [MeasurableSpace Ω] [MulAction (Orth M) Ω]
    [MeasurableSMul₂ (Orth M) Ω] {P : Measure Ω} [SFinite P] {k : ℕ}
    {D : Ω × Unit → Fin k → Vec M} (h : SI P (Measure.dirac ()) D)
    (R : (Fin k → Vec M) → Orth M) (hR : Measurable R) (hfix : ∀ d, Fixes (R d) d)
    (f : Ω → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (R (D (ω, ())) • ω) ∂P = ∫⁻ ω, f ω ∂P := by
  have key := h.law (fun q => R q.1) (hR.comp measurable_fst) (fun d _ => hfix d)
    (fun p => f p.1) (hf.comp measurable_fst)
  have hm : Measurable fun p : Ω × Unit => f (R (D p) • p.1) :=
    hf.comp ((hR.comp h.meas).smul measurable_fst)
  have e1 : ∫⁻ p, f (R (D p) • p.1) ∂(P.prod (Measure.dirac ())) =
      ∫⁻ ω, f (R (D (ω, ())) • ω) ∂P := by
    rw [lintegral_prod (fun p : Ω × Unit => f (R (D p) • p.1)) hm.aemeasurable]
    simp
  have e2 : ∫⁻ p : Ω × Unit, f p.1 ∂(P.prod (Measure.dirac ())) = ∫⁻ ω, f ω ∂P := by
    rw [lintegral_prod (fun p : Ω × Unit => f p.1) (hf.comp measurable_fst).aemeasurable]
    simp
  rw [← e1, ← e2]
  exact key

section omega

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction (Orth M) Ω] [MeasurableSMul₂ (Orth M) Ω]
variable (𝒜 : MVAlg M) (K : ℕ) (I : EqInst M Ω) (r : ℕ)

/-- The virtual data after `n` steps. -/
noncomputable def ldata : (n : ℕ) → Ω → Fin (ksz n) → Vec M
  | 0, _ => fun i => i.elim0
  | n + 1, ω => dnext 𝒜 K n (ldata n ω) (gateVec r n (I.b ω)) (I.A ω)

/-- The virtual data extended by the disclosed vector. -/
noncomputable def ldata1 (n : ℕ) (ω : Ω) : Fin (ksz n + 1) → Vec M :=
  Fin.snoc (ldata 𝒜 K I r n ω) (gateVec r n (I.b ω))

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem ldata_succ (n : ℕ) (ω : Ω) :
    ldata 𝒜 K I r (n + 1) ω =
      Fin.snoc (Fin.snoc (ldata1 𝒜 K I r n ω) (xhF 𝒜 K n (ldata1 𝒜 K I r n ω)) :
          Fin (ksz n + 1 + 1) → Vec M)
        (I.A ω (xhF 𝒜 K n (ldata1 𝒜 K I r n ω))) := rfl

theorem lift_SI {P : Measure Ω} [SFinite P] (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) :
    ∀ n, SI P (Measure.dirac ()) (fun p : Ω × Unit => ldata 𝒜 K I r n p.1)
  | 0 => SI.base hP _
  | n + 1 => by
    have h0 := lift_SI hP n
    have h1 : SI P (Measure.dirac ()) (fun p : Ω × Unit => ldata1 𝒜 K I r n p.1) :=
      h0.step (haarR M) (fun p => gateVec r n (I.b p.1))
        ((measurable_gateVec r n).comp (I.measb.comp measurable_fst))
        (fun g ω _ _ => by simp only [I.b_smul, gateVec_app])
    have h2 : SI P (Measure.dirac ()) (fun p : Ω × Unit =>
        (Fin.snoc (ldata1 𝒜 K I r n p.1) (xhF 𝒜 K n (ldata1 𝒜 K I r n p.1)) :
          Fin (ksz n + 1 + 1) → Vec M)) :=
      h1.append_fn (fun q => xhF 𝒜 K n q.1) ((measurable_xhF 𝒜 K n).comp measurable_fst)
    have hv : Measurable fun p : Ω × Unit => I.A p.1 (xhF 𝒜 K n (ldata1 𝒜 K I r n p.1)) :=
      I.measA.comp (measurable_fst.prodMk ((measurable_xhF 𝒜 K n).comp h1.meas))
    have h3 := h2.step (haarR M)
      (fun p => I.A p.1 (xhF 𝒜 K n (ldata1 𝒜 K I r n p.1))) hv (by
        intro g ω ζ hg
        obtain ⟨hg1, hg2⟩ := fixes_snoc.1 hg
        have e : ldata1 𝒜 K I r n (g • ω) = ldata1 𝒜 K I r n ω := h1.inv g ω ζ hg1
        show I.A (g • ω) (xhF 𝒜 K n (ldata1 𝒜 K I r n (g • ω))) = _
        rw [e]
        conv_lhs => rw [← hg2]
        exact I.A_smul g ω _)
    exact h3

theorem measurable_ldata {P : Measure Ω} [SFinite P]
    (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) (n : ℕ) :
    Measurable (ldata 𝒜 K I r n) :=
  (lift_SI 𝒜 K I r hP n).meas.comp
    (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω => ()))

omit [MeasurableSMul₂ (Orth M) Ω] in
/-- The answers of the real run are measurable in the instance. -/
theorem measurable_run_ans : ∀ n : ℕ, Measurable fun ω : Ω => 𝒜.ans r (I.A ω) (I.b ω) n
  | 0 => measurable_pi_lambda _ fun i => i.elim0
  | n + 1 => by
    have ih := measurable_run_ans n
    have hpt : Measurable fun ω : Ω =>
        𝒜.query n (𝒜.ans r (I.A ω) (I.b ω) n, gateVec r n (I.b ω)) :=
      (𝒜.meas n).comp (ih.prodMk ((measurable_gateVec r n).comp I.measb))
    have hA : Measurable fun ω : Ω =>
        I.A ω (𝒜.query n (𝒜.ans r (I.A ω) (I.b ω) n, gateVec r n (I.b ω))) :=
      I.measA.comp (measurable_id.prodMk hpt)
    have := measurable_snoc.comp (ih.prodMk hA)
    exact this

omit [MeasurableSMul₂ (Orth M) Ω] in
/-- The points of the real run are measurable in the instance. -/
theorem measurable_run_pt (n : ℕ) : Measurable fun ω : Ω => 𝒜.pt r (I.A ω) (I.b ω) n :=
  (𝒜.meas n).comp ((measurable_run_ans 𝒜 I r n).prodMk ((measurable_gateVec r n).comp I.measb))

/-- The accumulated rotation after `n` steps. -/
noncomputable def lW (n : ℕ) (ω : Ω) : Orth M := (lstate 𝒜 K n (ldata 𝒜 K I r n ω)).1

/-- The real instance coupled with the virtual instance `ω`. -/
noncomputable def lLam (n : ℕ) (ω : Ω) : Ω := (lW 𝒜 K I r n ω)⁻¹ • ω

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem lW_succ (n : ℕ) (ω : Ω) :
    lW 𝒜 K I r (n + 1) ω = rotF 𝒜 K n (ldata1 𝒜 K I r n ω) * lW 𝒜 K I r n ω := by
  unfold lW
  rw [show ldata 𝒜 K I r (n + 1) ω =
    dnext 𝒜 K n (ldata 𝒜 K I r n ω) (gateVec r n (I.b ω)) (I.A ω) from rfl, lstate_dnext, lstep_def]
  simp only [rotF, ldata1, Fin.init_snoc]

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem lans_succ (n : ℕ) (ω : Ω) :
    (lstate 𝒜 K (n + 1) (ldata 𝒜 K I r (n + 1) ω)).2 =
      Fin.snoc (lstate 𝒜 K n (ldata 𝒜 K I r n ω)).2
        ((lW 𝒜 K I r (n + 1) ω)⁻¹.app (I.A ω (xhF 𝒜 K n (ldata1 𝒜 K I r n ω)))) := by
  rw [lW_succ]
  unfold lW
  rw [show ldata 𝒜 K I r (n + 1) ω =
    dnext 𝒜 K n (ldata 𝒜 K I r n ω) (gateVec r n (I.b ω)) (I.A ω) from rfl, lstate_dnext, lstep_def]
  simp only [rotF, ldata1, Fin.init_snoc]

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem xhF_ldata1 (n : ℕ) (ω : Ω) :
    xhF 𝒜 K n (ldata1 𝒜 K I r n ω) =
      (lW 𝒜 K I r (n + 1) ω).app
        (lreal 𝒜 n (lstate 𝒜 K n (ldata 𝒜 K I r n ω)) (gateVec r n (I.b ω))) := by
  rw [lW_succ, Orth.app_mul]
  simp only [xhF, lvirt, rotF, lW, ldata1, Fin.init_snoc, Fin.snoc_last]

theorem measurable_lW {P : Measure Ω} [SFinite P]
    (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) (n : ℕ) :
    Measurable (lW 𝒜 K I r n) :=
  measurable_fst.comp ((measurable_lstate 𝒜 K n).comp (measurable_ldata 𝒜 K I r hP n))

theorem measurable_lLam {P : Measure Ω} [SFinite P]
    (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) (n : ℕ) :
    Measurable (lLam 𝒜 K I r n) :=
  (measurable_lW 𝒜 K I r hP n).inv.smul measurable_id

theorem lLam_succ {P : Measure Ω} [SFinite P]
    (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) (n : ℕ) (ω : Ω) :
    ldata 𝒜 K I r n ((rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ • ω) = ldata 𝒜 K I r n ω ∧
      lLam 𝒜 K I r (n + 1) ω = lLam 𝒜 K I r n ((rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ • ω) := by
  have hfix : Fixes (rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ (ldata1 𝒜 K I r n ω) :=
    (rotF_fixes 𝒜 K n _).inv
  have hfix0 : Fixes (rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ (ldata 𝒜 K I r n ω) :=
    (fixes_snoc.1 hfix).1
  have e : ldata 𝒜 K I r n ((rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ • ω) = ldata 𝒜 K I r n ω :=
    (lift_SI 𝒜 K I r hP n).inv _ ω () hfix0
  refine ⟨e, ?_⟩
  unfold lLam
  rw [lW_succ, mul_inv_rev, mul_smul]
  congr 2
  unfold lW
  rw [e]

theorem lift_law {P : Measure Ω} [SFinite P]
    (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) :
    ∀ (n : ℕ) (f : Ω → ℝ≥0∞), Measurable f →
      ∫⁻ ω, f (lLam 𝒜 K I r n ω) ∂P = ∫⁻ ω, f ω ∂P
  | 0, f, _ => by
    have : ∀ ω, lLam 𝒜 K I r 0 ω = ω := by
      intro ω
      show ((1 : Orth M))⁻¹ • ω = ω
      rw [inv_one, one_smul]
    simp only [this]
  | n + 1, f, hf => by
    have ih := lift_law hP n f hf
    have hfl : Measurable fun ω => f (lLam 𝒜 K I r n ω) :=
      hf.comp (measurable_lLam 𝒜 K I r hP n)
    have h0 := lift_SI 𝒜 K I r hP n
    have h1 : SI P (Measure.dirac ()) (fun p : Ω × Unit => ldata1 𝒜 K I r n p.1) :=
      h0.step (haarR M) (fun p => gateVec r n (I.b p.1))
        ((measurable_gateVec r n).comp (I.measb.comp measurable_fst))
        (fun g ω _ _ => by simp only [I.b_smul, gateVec_app])
    have key := h1.law_unit (fun d1 => (rotF 𝒜 K n d1)⁻¹) (measurable_rotF 𝒜 K n).inv
      (fun d1 => (rotF_fixes 𝒜 K n d1).inv) (fun ω => f (lLam 𝒜 K I r n ω)) hfl
    rw [← ih, ← key]
    refine lintegral_congr fun ω => ?_
    rw [(lLam_succ 𝒜 K I r hP n ω).2]

theorem lift_ans {P : Measure Ω} [SFinite P]
    (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P) :
    ∀ (n : ℕ) (ω : Ω),
      𝒜.ans r (I.A (lLam 𝒜 K I r n ω)) (I.b (lLam 𝒜 K I r n ω)) n =
        (lstate 𝒜 K n (ldata 𝒜 K I r n ω)).2 ∧
      𝒜.pt r (I.A (lLam 𝒜 K I r (n + 1) ω)) (I.b (lLam 𝒜 K I r (n + 1) ω)) n =
        lreal 𝒜 n (lstate 𝒜 K n (ldata 𝒜 K I r n ω)) (gateVec r n (I.b ω)) := by
  have step : ∀ (n : ℕ), (∀ ω, 𝒜.ans r (I.A (lLam 𝒜 K I r n ω)) (I.b (lLam 𝒜 K I r n ω)) n =
        (lstate 𝒜 K n (ldata 𝒜 K I r n ω)).2) →
      ∀ ω, 𝒜.pt r (I.A (lLam 𝒜 K I r (n + 1) ω)) (I.b (lLam 𝒜 K I r (n + 1) ω)) n =
        lreal 𝒜 n (lstate 𝒜 K n (ldata 𝒜 K I r n ω)) (gateVec r n (I.b ω)) := by
    intro n ih ω
    obtain ⟨e, eΛ⟩ := lLam_succ 𝒜 K I r hP n ω
    have h1 := ih ((rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ • ω)
    rw [← eΛ, e] at h1
    have hb : gateVec r n (I.b (lLam 𝒜 K I r (n + 1) ω)) =
        (lW 𝒜 K I r n ω)⁻¹.app (gateVec r n (I.b ω)) := by
      have hfix : Fixes (rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ (ldata1 𝒜 K I r n ω) :=
        (rotF_fixes 𝒜 K n _).inv
      have hlast : (rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹.app (gateVec r n (I.b ω)) =
          gateVec r n (I.b ω) := (fixes_snoc.1 hfix).2
      unfold lLam
      rw [I.b_smul, gateVec_app, lW_succ, mul_inv_rev, Orth.app_mul, hlast]
    unfold MVAlg.pt
    rw [h1, hb]
    rfl
  intro n
  induction n with
  | zero =>
    intro ω
    refine ⟨?_, step 0 (fun ω => ?_) ω⟩
    · funext i; exact i.elim0
    · funext i; exact i.elim0
  | succ n ih =>
    have ihs : ∀ ω, 𝒜.ans r (I.A (lLam 𝒜 K I r (n + 1) ω)) (I.b (lLam 𝒜 K I r (n + 1) ω)) (n + 1) =
        (lstate 𝒜 K (n + 1) (ldata 𝒜 K I r (n + 1) ω)).2 := by
      intro ω
      obtain ⟨e, eΛ⟩ := lLam_succ 𝒜 K I r hP n ω
      have h1 := (ih ((rotF 𝒜 K n (ldata1 𝒜 K I r n ω))⁻¹ • ω)).1
      rw [← eΛ, e] at h1
      have h2 := (ih ω).2
      rw [MVAlg.ans_succ, h1, h2, lans_succ]
      congr 1
      -- the matrix-vector answer
      have hx := xhF_ldata1 𝒜 K I r n ω
      rw [hx]
      unfold lLam
      have := I.A_smul (lW 𝒜 K I r (n + 1) ω)⁻¹ ω
        ((lW 𝒜 K I r (n + 1) ω).app
          (lreal 𝒜 n (lstate 𝒜 K n (ldata 𝒜 K I r n ω)) (gateVec r n (I.b ω))))
      rw [Orth.inv_app_app] at this
      exact this
    intro ω
    exact ⟨ihs ω, step (n + 1) ihs ω⟩

end omega


section span

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction (Orth M) Ω] [MeasurableSMul₂ (Orth M) Ω]
variable (𝒜 : MVAlg M) (K : ℕ) (I : EqInst M Ω) (r : ℕ)

/-- The space that contains the virtual data after `n` steps: the Krylov space of the first `K`
coordinate vectors plus the powers `A^a b` with `a + r ≤ n`. -/
def Ksp (n : ℕ) (ω : Ω) : Submodule ℝ (Vec M) :=
  Submodule.span ℝ ({x | ∃ a j : ℕ, j < K ∧ x = ((I.A ω) ^ a) (ecoord j)} ∪
    {x | ∃ a : ℕ, a + r ≤ n ∧ x = ((I.A ω) ^ a) (I.b ω)})

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem Ksp_mono {n n' : ℕ} (h : n ≤ n') (ω : Ω) : Ksp K I r n ω ≤ Ksp K I r n' ω := by
  apply Submodule.span_mono
  rintro x (hx | ⟨a, ha, rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨a, le_trans ha h, rfl⟩

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem ecoord_mem_Ksp (n : ℕ) (ω : Ω) {j : ℕ} (hj : j < K) :
    (ecoord j : Vec M) ∈ Ksp K I r n ω :=
  Submodule.subset_span (Or.inl ⟨0, j, hj, by simp⟩)

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem gateVec_mem_Ksp (n : ℕ) (ω : Ω) : gateVec r n (I.b ω) ∈ Ksp K I r n ω := by
  unfold gateVec
  split_ifs with h
  · exact Submodule.subset_span (Or.inr ⟨0, by simpa using h, by simp⟩)
  · exact Submodule.zero_mem _

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem A_mem_Ksp (n : ℕ) (ω : Ω) {x : Vec M} (hx : x ∈ Ksp K I r n ω) :
    I.A ω x ∈ Ksp K I r (n + 1) ω := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨a, j, hj, rfl⟩ | ⟨a, ha, rfl⟩
    · refine Submodule.subset_span (Or.inl ⟨a + 1, j, hj, ?_⟩)
      rw [pow_succ']; rfl
    · refine Submodule.subset_span (Or.inr ⟨a + 1, by omega, ?_⟩)
      rw [pow_succ']; rfl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem spanWith_le_Ksp (n : ℕ) (ω : Ω) {k : ℕ} (d : Fin k → Vec M)
    (hd : ∀ j, d j ∈ Ksp K I r n ω) : spanWith K d ≤ Ksp K I r n ω := by
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩; exact hd j
  · rintro _ ⟨j, rfl⟩; exact ecoord_mem_Ksp K I r n ω j.2

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem ldata1_mem (n : ℕ) (ω : Ω)
    (ih : ∀ j, ldata 𝒜 K I r n ω j ∈ Ksp K I r n ω) (j : Fin (ksz n + 1)) :
    ldata1 𝒜 K I r n ω j ∈ Ksp K I r n ω := by
  unfold ldata1
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · rw [Fin.snoc_last]; exact gateVec_mem_Ksp K I r n ω
  · rw [Fin.snoc_castSucc]; exact ih j'

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem xhF_mem_of (hK : K ≤ M) (n : ℕ) (hn : ksz n + 1 < K) (ω : Ω)
    (ih : ∀ j, ldata 𝒜 K I r n ω j ∈ Ksp K I r n ω) :
    xhF 𝒜 K n (ldata1 𝒜 K I r n ω) ∈ Ksp K I r n ω := by
  have h1 : xhF 𝒜 K n (ldata1 𝒜 K I r n ω) ∈ spanWith K (ldata1 𝒜 K I r n ω) :=
    swapR_app_mem hn hK _ _
  exact spanWith_le_Ksp K I r n ω _ (ldata1_mem 𝒜 K I r n ω ih) h1

omit [MeasurableSMul₂ (Orth M) Ω] in
theorem ldata_mem (hK : K ≤ M) : ∀ (n : ℕ), ksz n ≤ K → ∀ (ω : Ω) (j : Fin (ksz n)),
    ldata 𝒜 K I r n ω j ∈ Ksp K I r n ω
  | 0, _, _, j => j.elim0
  | n + 1, hn, ω, j => by
    have hn' : ksz n + 1 + 1 + 1 ≤ K := hn
    have ih := ldata_mem hK n (by omega) ω
    have hx := xhF_mem_of 𝒜 K I r hK n (by omega) ω ih
    have hmono := Ksp_mono K I r (Nat.le_succ n) ω
    rw [ldata_succ]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · rw [Fin.snoc_last]; exact A_mem_Ksp K I r n ω hx
    · rw [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun j'' => ?_) j'
      · rw [Fin.snoc_last]; exact hmono hx
      · rw [Fin.snoc_castSucc]; exact hmono (ldata1_mem 𝒜 K I r n ω ih j'')

/-- **The lifting theorem.** The real run on the rotated instance `Λ ω` is the image under
`(W ω)⁻¹` of a virtual run whose `n`-th point lies in the Krylov-type space `Ksp`. -/
theorem lift_main {P : Measure Ω} [SFinite P] (hP : ∀ g : Orth M, P.map (fun ω => g • ω) = P)
    (hK : K ≤ M) (n : ℕ) (hn : ksz n + 1 < K) :
    ∃ (Λ : Ω → Ω) (W : Ω → Orth M) (yh : Ω → Vec M), Measurable Λ ∧
      (∀ f : Ω → ℝ≥0∞, Measurable f → ∫⁻ ω, f (Λ ω) ∂P = ∫⁻ ω, f ω ∂P) ∧
      (∀ ω, Λ ω = (W ω)⁻¹ • ω) ∧
      (∀ ω, 𝒜.pt r (I.A (Λ ω)) (I.b (Λ ω)) n = (W ω)⁻¹.app (yh ω)) ∧
      (∀ ω, yh ω ∈ Ksp K I r n ω) := by
  refine ⟨lLam 𝒜 K I r (n + 1), lW 𝒜 K I r (n + 1), fun ω => xhF 𝒜 K n (ldata1 𝒜 K I r n ω),
    measurable_lLam 𝒜 K I r hP (n + 1), lift_law 𝒜 K I r hP (n + 1), fun ω => rfl, fun ω => ?_,
    fun ω => ?_⟩
  · show 𝒜.pt r _ _ n = (lW 𝒜 K I r (n + 1) ω)⁻¹.app (xhF 𝒜 K n (ldata1 𝒜 K I r n ω))
    rw [(lift_ans 𝒜 K I r hP n ω).2, xhF_ldata1, Orth.inv_app_app]
  · exact xhF_mem_of 𝒜 K I r hK n hn ω (ldata_mem 𝒜 K I r hK n (by omega) ω)

end span

end HOTrap.DIC

/-!
# The hard spectrum: an elementary lower bound for polynomial approximation of `1/λ`

Part of the proof of `HOTrap.Supplement.delayed_information_chain`.
-/

namespace HOTrap.DIC

/-- The spectral nodes `1, 4, 16 (i+1)^2` (`i < t`). -/
noncomputable def node (t : ℕ) : Fin 2 ⊕ Fin t → ℝ
  | Sum.inl a => if a = 0 then 1 else 4
  | Sum.inr i => 16 * ((i : ℝ) + 1) ^ 2

theorem one_le_node (t : ℕ) (x : Fin 2 ⊕ Fin t) : 1 ≤ node t x := by
  rcases x with a | i
  · simp only [node]; split_ifs <;> norm_num
  · have : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    simp only [node]; nlinarith

theorem node_le (t : ℕ) (x : Fin 2 ⊕ Fin t) : node t x ≤ max 4 (16 * (t : ℝ) ^ 2) := by
  rcases x with a | i
  · refine le_max_of_le_left ?_
    simp only [node]; split_ifs <;> norm_num
  · refine le_max_of_le_right ?_
    have h1 : ((i:ℕ):ℝ) + 1 ≤ t := by exact_mod_cast i.2
    have h0 : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    simp only [node]; nlinarith

theorem node_injective (t : ℕ) : Function.Injective (node t) := by
  have hl : ∀ a : Fin 2, node t (Sum.inl a) ≤ 4 := fun a => by
    simp only [node]; split_ifs <;> norm_num
  have hr : ∀ i : Fin t, 16 ≤ node t (Sum.inr i) := fun i => by
    have : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    simp only [node]; nlinarith
  rintro (a | i) (b | j) h
  · have hab : a = b := by
      fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [node] at h)
    rw [hab]
  · linarith [hl a, hr j]
  · linarith [hl b, hr i]
  · simp only [node] at h
    have hi : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    have hj : (0:ℝ) ≤ (j:ℕ) := Nat.cast_nonneg _
    have h2 : (((i:ℕ):ℝ) - (j:ℕ)) * ((i:ℕ) + (j:ℕ) + 2) = 0 := by linear_combination h / 16
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have h4 : ((i:ℕ):ℝ) = (j:ℕ) := by linarith
      exact congrArg _ (Fin.ext (by exact_mod_cast h4))
    · linarith

/-! ### Auxiliary lemmas for `spectrum_lower_bound`

Write `ℓ_x` for the Lagrange basis polynomials of the `t + 2` nodes and `L x = ℓ_x(0)`.
A polynomial `p` of degree `≤ t + 1` satisfies `p(0) = ∑ x, p(λ_x) L x` (`spec_eval_zero`);
applied to `p = 1 - X q` and combined with Cauchy–Schwarz this reduces the lower bound to
`∑ x, (λ_x L x)^2 / w x ≤ 400` (`spec_S_le`), which follows from the explicit bounds
`|λ_x L x| ≤ 8/3` at the two small nodes (`spec_M_inl`) and `|λ_x L x| ≤ 1/(i+1)^2` at the node
`16 (i+1)^2` (`spec_M_inr`). -/

section spec

open Finset

/-- The value at `0` of the Lagrange basis polynomial of the node `x`. -/
noncomputable def spec_L (t : ℕ) (x : Fin 2 ⊕ Fin t) : ℝ :=
  ∏ y, if y = x then 1 else node t y / (node t y - node t x)

/-- Lagrange interpolation on the nodes, evaluated at `0`. -/
theorem spec_eval_zero (t : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ t + 1) :
    p.eval 0 = ∑ x, p.eval (node t x) * spec_L t x := by
  have hinj : Set.InjOn (node t) (univ : Finset (Fin 2 ⊕ Fin t)) := (node_injective t).injOn
  have hdeg : p.degree < (univ : Finset (Fin 2 ⊕ Fin t)).card := by
    rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast (by omega : p.natDegree < 2 + t))
  conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun x _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod, spec_L,
    ← prod_erase univ (a := x) (by simp)]
  congr 1
  refine prod_congr rfl fun y hy => ?_
  have hyx : y ≠ x := (mem_erase.1 hy).1
  have hne : node t y - node t x ≠ 0 := sub_ne_zero.2 fun h => hyx (node_injective t h)
  have hne' : node t x - node t y ≠ 0 := sub_ne_zero.2 fun h => hyx (node_injective t h).symm
  rw [if_neg hyx, Lagrange.basisDivisor]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  field_simp
  ring

/-- `∑_{j<t} 1/(j+1)^2 ≤ 2`, by telescoping. -/
theorem spec_sum_inv_sq (t : ℕ) :
    ∑ j ∈ range t, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 2 / (2 * (t : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have key : 1 / ((n:ℝ) + 1) ^ 2 ≤ 2 / (2 * (n:ℝ) + 1) - 2 / (2 * ((n:ℝ) + 1) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- A telescoping bound for the Wallis-type products attached to the two small nodes. -/
theorem spec_prod_small (a : ℝ) (ha : a ≤ 4) (t : ℕ) :
    0 ≤ ∏ j ∈ range t, 16 * ((j : ℝ) + 1) ^ 2 / (16 * ((j : ℝ) + 1) ^ 2 - a) ∧
      ∏ j ∈ range t, 16 * ((j : ℝ) + 1) ^ 2 / (16 * ((j : ℝ) + 1) ^ 2 - a) ≤
        (4 * (t : ℝ) + 1) / (2 * (t : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ]
    push_cast
    obtain ⟨h0, h1⟩ := ih
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hden : 0 < 16 * ((n:ℝ) + 1) ^ 2 - a := by nlinarith
    have hf : 0 ≤ 16 * ((n:ℝ) + 1) ^ 2 / (16 * ((n:ℝ) + 1) ^ 2 - a) :=
      div_nonneg (by positivity) hden.le
    refine ⟨mul_nonneg h0 hf, (mul_le_mul_of_nonneg_right h1 hf).trans ?_⟩
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 4 * ((n:ℝ) + 1) + 1)
      (by positivity : (0:ℝ) ≤ 2 * (n:ℝ) + 1)) (sub_nonneg.2 ha)]

/-- `((m+d)!)^2 ≤ d! (2m+d)!`. -/
theorem spec_fact_le (d m : ℕ) :
    (m + d).factorial ^ 2 ≤ d.factorial * (2 * m + d).factorial := by
  induction m with
  | zero => simp [sq]
  | succ m ih =>
    rw [show m + 1 + d = (m + d) + 1 by omega, show 2 * (m + 1) + d = (2 * m + d + 1) + 1 by omega]
    simp only [Nat.factorial_succ]
    calc ((m + d + 1) * (m + d).factorial) ^ 2
        = (m + d + 1) ^ 2 * (m + d).factorial ^ 2 := by ring
      _ ≤ ((2 * m + d + 1 + 1) * (2 * m + d + 1)) * (d.factorial * (2 * m + d).factorial) :=
          Nat.mul_le_mul (by nlinarith) ih
      _ = _ := by ring

/-- The part of the Lagrange weight of the node `16 (i+1)^2` coming from the nodes
`16 (j+1)^2`, `j < t`, `j ≠ i`. -/
noncomputable def spec_G (i t : ℕ) : ℝ :=
  ∏ j ∈ range t, if j = i then 1
    else 16 * ((j : ℝ) + 1) ^ 2 / (16 * ((j : ℝ) + 1) ^ 2 - 16 * ((i : ℝ) + 1) ^ 2)

/-- Closed form of `spec_G i t` for `t ≤ i` (here `i = t + d`). -/
theorem spec_G_lt (t d : ℕ) :
    spec_G (t + d) t * ((2 * t + d + 1).factorial : ℝ) =
      (-1) ^ t * (t.factorial : ℝ) ^ 2 * d.factorial * ((t : ℝ) + d + 1) := by
  induction t generalizing d with
  | zero =>
    simp [spec_G, Nat.factorial_succ]
    ring
  | succ t ih =>
    have ih' := ih (d + 1)
    rw [show t + 1 + d = t + (d + 1) by omega, spec_G, prod_range_succ, ← spec_G,
      if_neg (by omega), show 2 * (t + 1) + d + 1 = (2 * t + (d + 1) + 1) + 1 by omega,
      Nat.factorial_succ (2 * t + (d + 1) + 1), Nat.factorial_succ t]
    rw [Nat.factorial_succ d] at ih'
    push_cast at ih' ⊢
    have hden : (16 * ((t:ℝ) + 1) ^ 2 - 16 * ((t:ℝ) + ((d:ℝ) + 1) + 1) ^ 2) =
        -(16 * ((d:ℝ) + 1) * (2 * (t:ℝ) + ((d:ℝ) + 1) + 1 + 1)) := by ring
    have h1 : ((d:ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (t:ℝ) + ((d:ℝ) + 1) + 1 + 1) ≠ 0 := by positivity
    rw [hden]
    field_simp
    linear_combination (-1 : ℝ) * ih'

/-- Closed form of `spec_G i t` for `i < t` (here `t = i + 1 + d`):
`spec_G i t = (-1)^i · 2 (t!)^2 / ((t-i-1)! (t+i+1)!)`. -/
theorem spec_G_gt (i d : ℕ) :
    spec_G i (i + 1 + d) * ((d.factorial : ℝ) * ((2 * i + 2 + d).factorial : ℝ)) =
      (-1) ^ i * 2 * ((i + 1 + d).factorial : ℝ) ^ 2 := by
  induction d with
  | zero =>
    have h := spec_G_lt i 0
    rw [Nat.add_zero] at h ⊢
    rw [spec_G, prod_range_succ, ← spec_G, if_pos rfl,
      show 2 * i + 2 + 0 = (2 * i + 0 + 1) + 1 by omega, Nat.factorial_succ (2 * i + 0 + 1),
      Nat.factorial_succ i]
    push_cast at h ⊢
    simp only [Nat.factorial_zero, Nat.cast_one] at h ⊢
    linear_combination (2 * (i:ℝ) + 2) * h
  | succ d ih =>
    rw [show i + 1 + (d + 1) = (i + 1 + d) + 1 by omega, spec_G, prod_range_succ, ← spec_G,
      if_neg (by omega), show 2 * i + 2 + (d + 1) = (2 * i + 2 + d) + 1 by omega,
      Nat.factorial_succ (2 * i + 2 + d), Nat.factorial_succ d, Nat.factorial_succ (i + 1 + d)]
    push_cast at ih ⊢
    have hden : (16 * ((i:ℝ) + 1 + d + 1) ^ 2 - 16 * ((i:ℝ) + 1) ^ 2) =
        16 * ((d:ℝ) + 1) * (2 * (i:ℝ) + 2 + d + 1) := by ring
    have h1 : ((d:ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (i:ℝ) + 2 + d + 1) ≠ 0 := by positivity
    rw [hden]
    field_simp
    linear_combination ih

/-- `|spec_G i t| ≤ 2` for `i < t`. -/
theorem spec_G_sq_le {i t : ℕ} (hit : i < t) : spec_G i t ^ 2 ≤ 4 := by
  obtain ⟨d, rfl⟩ : ∃ d, t = i + 1 + d := ⟨t - (i + 1), by omega⟩
  have h := spec_G_gt i d
  have hf : (((i + 1 + d).factorial : ℕ) : ℝ) ^ 2 ≤
      (d.factorial : ℝ) * ((2 * i + 2 + d).factorial : ℝ) := by
    exact_mod_cast spec_fact_le d (i + 1)
  have hE : (0:ℝ) ≤ (((i + 1 + d).factorial : ℕ) : ℝ) ^ 2 := by positivity
  have h3 : (spec_G i (i + 1 + d) * ((d.factorial : ℝ) * ((2 * i + 2 + d).factorial : ℝ))) ^ 2 =
      4 * ((((i + 1 + d).factorial : ℕ) : ℝ) ^ 2) ^ 2 := by
    rw [h, mul_pow, mul_pow, ← pow_mul, mul_comm i 2, pow_mul, neg_one_sq, one_pow]; ring
  have h4 : spec_G i (i + 1 + d) ^ 2 *
      ((d.factorial : ℝ) * ((2 * i + 2 + d).factorial : ℝ)) ^ 2 ≤
      4 * ((d.factorial : ℝ) * ((2 * i + 2 + d).factorial : ℝ)) ^ 2 := by
    rw [← mul_pow, h3]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE hf 2) (by norm_num)
  exact le_of_mul_le_mul_right h4 (by positivity)

/-- `|λ_x L x| ≤ 8/3` at the two small nodes. -/
theorem spec_M_inl (t : ℕ) (a : Fin 2) :
    (node t (Sum.inl a) * spec_L t (Sum.inl a)) ^ 2 ≤ 64 / 9 := by
  obtain ⟨h0, h1⟩ := spec_prod_small (node t (Sum.inl a))
    (by simp only [node]; split_ifs <;> norm_num) t
  have h2 : (4 * (t:ℝ) + 1) / (2 * (t:ℝ) + 1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  have hL : spec_L t (Sum.inl a) = (∏ b : Fin 2, if b = a then 1
      else node t (Sum.inl b) / (node t (Sum.inl b) - node t (Sum.inl a))) *
      ∏ j ∈ range t, 16 * ((j : ℝ) + 1) ^ 2 / (16 * ((j : ℝ) + 1) ^ 2 - node t (Sum.inl a)) := by
    rw [spec_L, Fintype.prod_sum_type, ← Fin.prod_univ_eq_prod_range]
    simp [node]
  rw [hL]
  generalize (∏ j ∈ range t, 16 * ((j : ℝ) + 1) ^ 2 /
    (16 * ((j : ℝ) + 1) ^ 2 - node t (Sum.inl a))) = P at h0 h1 ⊢
  have hP : P ^ 2 ≤ 4 := by nlinarith
  fin_cases a
  · simp [node, Fin.prod_univ_two]
    nlinarith
  · simp [node, Fin.prod_univ_two]
    nlinarith

/-- `|λ_x L x| ≤ 1/(i+1)^2` at the node `16 (i+1)^2`. -/
theorem spec_M_inr (t : ℕ) (i : Fin t) :
    (node t (Sum.inr i) * spec_L t (Sum.inr i)) ^ 2 ≤ 1 / (((i : ℝ) + 1) ^ 2) ^ 2 := by
  have hL : spec_L t (Sum.inr i) = (∏ b : Fin 2,
      node t (Sum.inl b) / (node t (Sum.inl b) - node t (Sum.inr i))) * spec_G i t := by
    rw [spec_L, Fintype.prod_sum_type, spec_G, ← Fin.prod_univ_eq_prod_range]
    refine congrArg₂ _ (by simp) (prod_congr rfl fun j _ => ?_)
    by_cases h : j = i
    · simp [h]
    · have : (j:ℕ) ≠ i := fun h' => h (Fin.ext h')
      simp [h, this, node]
  have hG := spec_G_sq_le i.2
  have hu : (1:ℝ) ≤ ((i:ℝ) + 1) ^ 2 := by
    have : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
    nlinarith
  have e0 : node t (Sum.inl 0) = 1 := by simp [node]
  have e1 : node t (Sum.inl 1) = 4 := by simp [node]
  have e2 : node t (Sum.inr i) = 16 * ((i:ℝ) + 1) ^ 2 := rfl
  rw [hL, Fin.prod_univ_two, e0, e1, e2]
  generalize ((i:ℝ) + 1) ^ 2 = u at hu ⊢
  generalize spec_G i t = G at hG ⊢
  have h1 : 0 < 16 * u - 1 := by linarith
  have h4 : 0 < 16 * u - 4 := by linarith
  have e : 16 * u * (1 / (1 - 16 * u) * (4 / (4 - 16 * u)) * G) =
      64 * u / ((16 * u - 1) * (16 * u - 4)) * G := by
    have : (1 - 16 * u) ≠ 0 := by linarith
    have : (4 - 16 * u) ≠ 0 := by linarith
    field_simp
    ring
  have hc0 : 0 ≤ 64 * u / ((16 * u - 1) * (16 * u - 4)) :=
    div_nonneg (by linarith) (mul_pos h1 h4).le
  have hc : 64 * u / ((16 * u - 1) * (16 * u - 4)) ≤ 1 / (2 * u) := by
    rw [div_le_div_iff₀ (mul_pos h1 h4) (by linarith)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ u) (sub_nonneg.2 hu)]
  rw [e, mul_pow]
  calc _ ≤ (1 / (2 * u)) ^ 2 * 4 :=
        mul_le_mul (pow_le_pow_left₀ hc0 hc 2) hG (sq_nonneg _) (by positivity)
    _ = 1 / u ^ 2 := by field_simp; ring

/-- The dual quantity in the Cauchy–Schwarz step is bounded. -/
theorem spec_S_le (t : ℕ) (w : Fin 2 ⊕ Fin t → ℝ)
    (hw0 : ∀ a : Fin 2, 1 / 16 ≤ w (Sum.inl a))
    (hw1 : ∀ i : Fin t, 1 / (32 * ((i : ℝ) + 1) ^ 2) ≤ w (Sum.inr i)) :
    ∑ x, (node t x * spec_L t x) ^ 2 / w x ≤ 400 := by
  have hA : ∀ a : Fin 2, (node t (Sum.inl a) * spec_L t (Sum.inl a)) ^ 2 / w (Sum.inl a) ≤
      1024 / 9 := fun a => by
    have hw : (0:ℝ) < w (Sum.inl a) := lt_of_lt_of_le (by norm_num) (hw0 a)
    rw [div_le_iff₀ hw]
    nlinarith [spec_M_inl t a, hw0 a]
  have hB : ∑ i : Fin t, (node t (Sum.inr i) * spec_L t (Sum.inr i)) ^ 2 / w (Sum.inr i) ≤
      ∑ i : Fin t, 32 * (1 / ((i : ℝ) + 1) ^ 2) := by
    refine sum_le_sum fun i _ => ?_
    have hk : (0:ℝ) < ((i:ℝ) + 1) ^ 2 := by positivity
    have hw : (0:ℝ) < w (Sum.inr i) := lt_of_lt_of_le (by positivity) (hw1 i)
    rw [div_le_iff₀ hw]
    calc _ ≤ 1 / (((i : ℝ) + 1) ^ 2) ^ 2 := spec_M_inr t i
      _ = 32 * (1 / ((i : ℝ) + 1) ^ 2) * (1 / (32 * ((i : ℝ) + 1) ^ 2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw1 i) (by positivity)
  have hC : ∑ i : Fin t, 32 * (1 / ((i : ℝ) + 1) ^ 2) ≤ 64 := by
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => 1 / ((j : ℝ) + 1) ^ 2) t]
    have h1 := spec_sum_inv_sq t
    have h2 : (0:ℝ) ≤ 2 / (2 * (t:ℝ) + 1) := by positivity
    linarith
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  linarith [hA 0, hA 1]

end spec

/-- No polynomial of degree at most `t` approximates `1/λ` on the nodes in the weighted
`ℓ²` sense, when the weights are at least `1/16` on the two small nodes and at least
`1/(32 (i+1)^2)` on the node `16 (i+1)^2`. -/
theorem spectrum_lower_bound (t : ℕ) (w : Fin 2 ⊕ Fin t → ℝ)
    (hw0 : ∀ a : Fin 2, 1 / 16 ≤ w (Sum.inl a))
    (hw1 : ∀ i : Fin t, 1 / (32 * ((i : ℝ) + 1) ^ 2) ≤ w (Sum.inr i))
    (c : ℕ → ℝ) :
    1 / 400 ≤ ∑ x, w x *
      (∑ a ∈ Finset.range (t + 1), c a * node t x ^ a - 1 / node t x) ^ 2 := by
  -- the residual polynomial `p = 1 - X q` has degree `≤ t + 1` and `p(0) = 1`
  set p : Polynomial ℝ :=
    1 - Polynomial.X * ∑ a ∈ Finset.range (t + 1), Polynomial.C (c a) * Polynomial.X ^ a with hp
  have hdeg : p.natDegree ≤ t + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X, add_comm]
    exact Nat.succ_le_succ (Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
      (Polynomial.natDegree_C_mul_X_pow_le (c a) a).trans
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)))
  have hev : ∀ y : ℝ, p.eval y = 1 - y * ∑ a ∈ Finset.range (t + 1), c a * y ^ a := fun y => by
    simp [hp, Polynomial.eval_finsetSum]
  have h1 := spec_eval_zero t p hdeg
  simp only [hev, zero_mul, sub_zero] at h1
  have hw : ∀ x, 0 < w x := by
    rintro (a | i)
    · exact lt_of_lt_of_le (by norm_num) (hw0 a)
    · exact lt_of_lt_of_le (by positivity) (hw1 i)
  have h2 : (1:ℝ) = ∑ x, (∑ a ∈ Finset.range (t + 1), c a * node t x ^ a - 1 / node t x) *
      (-(node t x * spec_L t x)) := by
    refine h1.trans (Finset.sum_congr rfl fun x _ => ?_)
    have : node t x ≠ 0 := (lt_of_lt_of_le one_pos (one_le_node t x)).ne'
    field_simp
    ring
  -- Cauchy–Schwarz
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun x => (∑ a ∈ Finset.range (t + 1), c a * node t x ^ a - 1 / node t x) *
      (-(node t x * spec_L t x)))
    (f := fun x => w x * (∑ a ∈ Finset.range (t + 1), c a * node t x ^ a - 1 / node t x) ^ 2)
    (g := fun x => (node t x * spec_L t x) ^ 2 / w x)
    (fun x _ => mul_nonneg (hw x).le (sq_nonneg _))
    (fun x _ => div_nonneg (sq_nonneg _) (hw x).le)
    (fun x _ => le_of_eq (by have := (hw x).ne'; field_simp))
  rw [← h2] at hCS
  have hS := spec_S_le t w hw0 hw1
  have hA : 0 ≤ ∑ x, w x *
      (∑ a ∈ Finset.range (t + 1), c a * node t x ^ a - 1 / node t x) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw x).le (sq_nonneg _)
  nlinarith [mul_nonneg hA (sub_nonneg.2 hS)]

end HOTrap.DIC

/-!
# Chi-square tail bounds for the standard Gaussian measure

Part of the proof of `HOTrap.Supplement.delayed_information_chain`.
-/

namespace HOTrap.DIC

open MeasureTheory ProbabilityTheory

/-- One-dimensional Gaussian integral: `E[exp (t X²)] = (1 - 2t)^(-1/2)` for `t < 1/2`. -/
lemma gauss_integral_exp_mul_sq {t : ℝ} (ht : t < 1 / 2) :
    ∫ x, Real.exp (t * x ^ 2) ∂(gaussianReal 0 1) = (√(1 - 2 * t))⁻¹ := by
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (t * x ^ 2)
      = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * x ^ 2) := by
    intro x
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_inv]
  congr 1
  have h1 : (1 / 2 - t) ≠ 0 := by linarith
  have h2 : (1 - 2 * t) ≠ 0 := by linarith
  field_simp

/-- Chernoff bound for the sum of squares of a set `S` of coordinates (in an orthonormal basis) of a
standard Gaussian vector: for `t < 1/2`,
`P (a ≤ t * ∑ i ∈ S, ⟪b i, x⟫²) ≤ exp (-a) * (1 - 2t)^(-|S|/2)`. -/
lemma gauss_chernoff {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) (S : Finset ι) {t : ℝ} (ht : t < 1 / 2) (a : ℝ) :
    (stdGaussian E).real {x | a ≤ t * ∑ i ∈ S, (inner ℝ (b i) x) ^ 2}
      ≤ Real.exp (-a) * (√(1 - 2 * t))⁻¹ ^ S.card := by
  classical
  have hpos : 0 < √(1 - 2 * t) := Real.sqrt_pos.2 (by linarith)
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1 with hμ
  -- the exponential moment, written as a product over all coordinates
  set F : (ι → ℝ) → ℝ := fun c ↦ ∏ i, (if i ∈ S then Real.exp (t * c i ^ 2) else 1) with hF
  have hFint : ∫ c, F c ∂μ = (√(1 - 2 * t))⁻¹ ^ S.card := by
    rw [hF, hμ,
      integral_fintype_prod_eq_prod (fun i x ↦ if i ∈ S then Real.exp (t * x ^ 2) else 1)]
    have : ∀ i, ∫ x, (if i ∈ S then Real.exp (t * x ^ 2) else 1) ∂(gaussianReal 0 1)
        = if i ∈ S then (√(1 - 2 * t))⁻¹ else 1 := by
      intro i
      split_ifs
      · exact gauss_integral_exp_mul_sq ht
      · simp
    simp_rw [this]
    simp [Finset.prod_ite_mem]
  have hFS : ∀ c, F c = Real.exp (t * ∑ i ∈ S, c i ^ 2) := by
    intro c
    rw [Finset.mul_sum, Real.exp_sum, hF]
    simp [Finset.prod_ite_mem]
  -- transfer the event to the product measure through the basis `b`
  have hmeas : Measurable (fun c : ι → ℝ ↦ ∑ i, c i • b i) := by fun_prop
  have hset : MeasurableSet {x : E | a ≤ t * ∑ i ∈ S, (inner ℝ (b i) x) ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  have hpre : (fun c : ι → ℝ ↦ ∑ i, c i • b i) ⁻¹'
      {x : E | a ≤ t * ∑ i ∈ S, (inner ℝ (b i) x) ^ 2} = {c | Real.exp a ≤ F c} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hFS, Real.exp_le_exp,
      b.orthonormal.inner_right_fintype]
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, map_measureReal_apply hmeas hset, hpre]
  -- Markov's inequality
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := F)
    (ae_of_all _ fun c ↦ by rw [hFS]; positivity)
    (.of_integral_ne_zero (by rw [hFint]; exact (pow_pos (inv_pos.2 hpos) _).ne')) (Real.exp a)
  rw [hFint] at hmarkov
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' (Real.exp_pos a)]
  exact hmarkov

/-- Lower tail of the squared norm of the projection of a standard Gaussian vector onto the span of
an orthonormal family of `k` vectors. -/
theorem stdGaussian_orthonormal_lower_tail {M k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin M))
    (hu : Orthonormal ℝ u) :
    stdGaussian (EuclideanSpace ℝ (Fin M)) {x | ∑ l, (inner ℝ (u l) x) ^ 2 ≤ (k : ℝ) / 2}
      ≤ ENNReal.ofReal (Real.exp (-(k : ℝ) / 16)) := by
  have hkM : k ≤ M := by simpa using hu.linearIndependent.fintype_card_le_finrank
  -- extend `u` to an orthonormal basis indexed by `Fin M`
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin M) ℝ (EuclideanSpace ℝ (Fin M)),
      ∀ l : Fin k, b (Fin.castLE hkM l) = u l := by
    let v : Fin M → EuclideanSpace ℝ (Fin M) := fun i ↦ if h : (i : ℕ) < k then u ⟨i, h⟩ else 0
    have hv : Orthonormal ℝ (({i : Fin M | (i : ℕ) < k}).domRestrict v) := by
      have : ({i : Fin M | (i : ℕ) < k}).domRestrict v
          = u ∘ fun i : {i : Fin M | (i : ℕ) < k} ↦ ⟨(i : ℕ), i.2⟩ := by
        funext i
        exact dif_pos i.2
      rw [this]
      exact hu.comp _ fun i j hij ↦ by
        simpa [Subtype.ext_iff, Fin.ext_iff] using hij
    obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
      (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) = Fintype.card (Fin M))
    refine ⟨b, fun l ↦ ?_⟩
    rw [hb _ (by simp : (Fin.castLE hkM l) ∈ {i : Fin M | (i : ℕ) < k})]
    simp [v]
  -- Chernoff bound with `t = -1/2` on the first `k` coordinates
  have h := gauss_chernoff b (Finset.univ.map (Fin.castLEEmb hkM)) (t := -1 / 2) (by norm_num)
    (-(k : ℝ) / 4)
  simp only [Finset.sum_map, Fin.castLEEmb_apply, hb, Finset.card_map, Finset.card_univ,
    Fintype.card_fin] at h
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  have hset : {x : EuclideanSpace ℝ (Fin M) | ∑ l, (inner ℝ (u l) x) ^ 2 ≤ (k : ℝ) / 2}
      = {x | -(k : ℝ) / 4 ≤ -1 / 2 * ∑ l, (inner ℝ (u l) x) ^ 2} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hx <;> linarith
  rw [hset]
  refine h.trans ?_
  -- numerics: `exp (1/4) / √2 ≤ exp (-1/16)` since `5/8 ≤ log 2`
  have hr : (√(1 - 2 * (-1 / 2 : ℝ)))⁻¹ ≤ Real.exp (-5 / 16) := by
    rw [show (-5 / 16 : ℝ) = -(5 / 16) by ring, Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) (Real.le_sqrt_of_sq_le ?_)
    rw [← Real.exp_nat_mul, ← Real.le_log_iff_exp_le (by norm_num)]
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  calc Real.exp (-(-(k : ℝ) / 4)) * (√(1 - 2 * (-1 / 2 : ℝ)))⁻¹ ^ k
      ≤ Real.exp (-(-(k : ℝ) / 4)) * Real.exp (-5 / 16) ^ k := by gcongr
    _ = Real.exp (-(k : ℝ) / 16) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

/-- Upper tail of the squared norm of a standard Gaussian vector. -/
theorem stdGaussian_norm_upper_tail (M : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin M)) {x | 2 * (M : ℝ) < ‖x‖ ^ 2}
      ≤ ENNReal.ofReal (Real.exp (-(M : ℝ) / 8)) := by
  -- Chernoff bound with `t = 1/4` on all coordinates of the standard basis
  have h := gauss_chernoff (EuclideanSpace.basisFun (Fin M) ℝ) Finset.univ (t := 1 / 4)
    (by norm_num) ((M : ℝ) / 2)
  simp only [OrthonormalBasis.sum_sq_inner_right, Finset.card_univ, Fintype.card_fin] at h
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine (measureReal_mono (fun x hx ↦ ?_)).trans (h.trans ?_)
  · simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith
  -- numerics: `exp (-1/2) * √2 ≤ exp (-1/8)` since `log 2 ≤ 3/4`
  have hr : (√(1 - 2 * (1 / 4 : ℝ)))⁻¹ ≤ Real.exp (3 / 8) := by
    rw [← Real.sqrt_inv]
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (by norm_num)]
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  calc Real.exp (-((M : ℝ) / 2)) * (√(1 - 2 * (1 / 4 : ℝ)))⁻¹ ^ M
      ≤ Real.exp (-((M : ℝ) / 2)) * Real.exp (3 / 8) ^ M := by gcongr
    _ = Real.exp (-(M : ℝ) / 8) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

end HOTrap.DIC

/-!
# Cutoff, clipping, gate and forcing functions with uniform derivative bounds

Part of the proof of `HOTrap.Supplement.delayed_information_chain`.
-/

namespace HOTrap.DIC

open scoped Topology

/-- A smooth cutoff: `1` on `(-∞, 1]`, `0` on `[4, ∞)`, nonincreasing. -/
noncomputable def cut (τ : ℝ) : ℝ := Real.smoothTransition ((4 - τ) / 3)

theorem cut_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cut := by
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 3)

theorem cut_nonneg (τ : ℝ) : 0 ≤ cut τ := by
  exact Real.smoothTransition.nonneg _

theorem cut_le_one (τ : ℝ) : cut τ ≤ 1 := by
  exact Real.smoothTransition.le_one _

theorem cut_eq_one {τ : ℝ} (h : τ ≤ 1) : cut τ = 1 := by
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem cut_eq_zero {τ : ℝ} (h : 4 ≤ τ) : cut τ = 0 := by
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_antitone : Antitone cut := by
  intro a b h
  exact Real.smoothTransition.monotone (by linarith)

theorem deriv_cut_nonpos (τ : ℝ) : deriv cut τ ≤ 0 := by
  exact cut_antitone.deriv_nonpos

theorem deriv_cut_eq_zero {τ : ℝ} (h : 4 ≤ τ) : deriv cut τ = 0 := by
  -- `cut` attains its global minimum `0` at every `τ ≥ 4`.
  refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
  rw [cut_eq_zero h]
  exact cut_nonneg y

/-- A smooth function on the line that is constant on `(-∞, a)` and on `(b, ∞)` has bounded
derivatives of every positive order: they are continuous, and vanish outside `[a, b]`. -/
theorem k1_bound_of_const_outside {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {a b u v : ℝ} (hlo : ∀ τ < a, f τ = u) (hhi : ∀ τ, b < τ → f τ = v) {n : ℕ} (hn : n ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, ‖iteratedFDeriv ℝ n f τ‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.2 le_top)).continuousOn
    (s := Set.Icc a b)
  refine ⟨max C 0, le_max_right _ _, fun τ => ?_⟩
  have hz : ∀ w : ℝ, f =ᶠ[𝓝 τ] (fun _ => w) → ‖iteratedFDeriv ℝ n f τ‖ ≤ max C 0 := fun w hw => by
    rw [(hw.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_of_ne hn]
    simp
  rcases lt_or_ge τ a with h1 | h1
  · exact hz u (Filter.eventually_of_mem (Iio_mem_nhds h1) hlo)
  rcases lt_or_ge b τ with h2 | h2
  · exact hz v (Filter.eventually_of_mem (Ioi_mem_nhds h2) hhi)
  · exact (hC τ ⟨h1, h2⟩).trans (le_max_left _ _)

/-- Every derivative of the cutoff is bounded. -/
theorem cut_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, ‖iteratedFDeriv ℝ n cut τ‖ ≤ C := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨1, zero_le_one, fun τ => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg τ)]
    exact cut_le_one τ
  · exact k1_bound_of_const_outside cut_contDiff (fun τ h => cut_eq_one h.le)
      (fun τ h => cut_eq_zero h.le) hn

/-- The clipped identity: `τ` for `|τ| ≤ L`, `0` for `|τ| ≥ 2 L`. -/
noncomputable def clip (L τ : ℝ) : ℝ := τ * cut (τ ^ 2 / L ^ 2)

theorem clip_contDiff (L : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (clip L) := by
  exact contDiff_id.mul (cut_contDiff.comp ((contDiff_id.pow 2).div_const _))

theorem clip_eq_self {L τ : ℝ} (hL : 0 < L) (h : |τ| ≤ L) : clip L τ = τ := by
  have h2 : τ ^ 2 / L ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  rw [clip, cut_eq_one h2, mul_one]

theorem k1_clip_eq_zero {L τ : ℝ} (hL : 0 < L) (h : 2 * L ≤ |τ|) : clip L τ = 0 := by
  have h2 : 4 ≤ τ ^ 2 / L ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← sq_abs τ]
    nlinarith
  rw [clip, cut_eq_zero h2, mul_zero]

theorem abs_clip_le {L : ℝ} (hL : 0 < L) (τ : ℝ) : |clip L τ| ≤ 2 * L := by
  rcases le_total (2 * L) |τ| with h | h
  · rw [k1_clip_eq_zero hL h, abs_zero]
    positivity
  · rw [clip, abs_mul, abs_of_nonneg (cut_nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg τ) (cut_le_one _)).trans h

theorem deriv_clip_eq_one {L τ : ℝ} (hL : 0 < L) (h : |τ| < L) : deriv (clip L) τ = 1 := by
  have hev : clip L =ᶠ[𝓝 τ] id :=
    Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds h)
      fun y hy => clip_eq_self hL (le_of_lt hy)
  rw [hev.deriv_eq, deriv_id]

theorem k1_cut_hasDerivAt (s : ℝ) : HasDerivAt cut (deriv cut s) s :=
  (cut_contDiff.differentiable (by simp) s).hasDerivAt

/-- The derivative of `clip L` at `τ` is `cut s + 2 s cut' s` with `s = τ ^ 2 / L ^ 2`. -/
theorem k1_clip_hasDerivAt (L τ : ℝ) : HasDerivAt (clip L)
    (cut (τ ^ 2 / L ^ 2) + 2 * (τ ^ 2 / L ^ 2) * deriv cut (τ ^ 2 / L ^ 2)) τ := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / L ^ 2) (2 * τ / L ^ 2) τ := by
    simpa using ((hasDerivAt_id τ).pow 2).div_const (L ^ 2)
  have h : HasDerivAt (clip L) _ τ := (hasDerivAt_id τ).mul ((k1_cut_hasDerivAt _).comp τ h1)
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring

/-- The first derivative of the clipped identity is bounded by a constant that does not depend on
the clipping level. -/
theorem exists_deriv_clip_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ τ, |deriv (clip L) τ| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := cut_bound 1
  refine ⟨1 + 8 * C, by linarith, fun L hL τ => ?_⟩
  rw [(k1_clip_hasDerivAt L τ).deriv]
  have hs0 : 0 ≤ τ ^ 2 / L ^ 2 := by positivity
  generalize τ ^ 2 / L ^ 2 = s at hs0 ⊢
  have hd : |deriv cut s| ≤ C := by
    have := hC s
    rwa [norm_iteratedFDeriv_one, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs] at this
  have h2 : |s * deriv cut s| ≤ 4 * C := by
    rcases le_total 4 s with h4 | h4
    · rw [deriv_cut_eq_zero h4, mul_zero, abs_zero]
      positivity
    · rw [abs_mul, abs_of_nonneg hs0]
      exact mul_le_mul h4 hd (abs_nonneg _) (by norm_num)
  calc |cut s + 2 * s * deriv cut s| ≤ |cut s| + |2 * s * deriv cut s| := abs_add_le _ _
    _ = cut s + 2 * |s * deriv cut s| := by
        rw [abs_of_nonneg (cut_nonneg s), mul_assoc, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    _ ≤ 1 + 8 * C := by linarith [cut_le_one s]

theorem clip_bound {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, ‖iteratedFDeriv ℝ n (clip L) τ‖ ≤ C := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨2 * L, by positivity, fun τ => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact abs_clip_le hL τ
  · exact k1_bound_of_const_outside (clip_contDiff L) (a := -(2 * L)) (b := 2 * L)
      (fun τ h => k1_clip_eq_zero hL (by rw [abs_of_neg (by linarith)]; linarith))
      (fun τ h => k1_clip_eq_zero hL (by rw [abs_of_pos (by linarith)]; linarith)) hn

section

variable {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Composing with a continuous linear map of norm at most one does not increase the norms of the
iterated derivatives. -/
theorem k1_norm_iteratedFDeriv_comp_clm_le (g : G →L[ℝ] F) (hg : ‖g‖ ≤ 1) {f : F → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (x : G) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (f ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ i f (g x)‖ := by
  rw [g.iteratedFDeriv_comp_right hf x (WithTop.coe_le_coe.2 le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hg

/-- Iterated derivatives of `a + s * f`. -/
theorem k1_norm_iteratedFDeriv_const_add_mul_le {f : G → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (a s : ℝ) (x : G) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y => a + s * f y) x‖ ≤ |a| + |s| * ‖iteratedFDeriv ℝ i f x‖ := by
  have h2 : ContDiffAt ℝ i f x := (hf.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have h3 : ContDiffAt ℝ i (s • f) x := h2.const_smul s
  have e : (fun y => a + s * f y) = (fun _ => a) + s • f := by ext y; simp
  rw [e, iteratedFDeriv_add_apply contDiffAt_const h3, iteratedFDeriv_const_smul_apply h2]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_smul, Real.norm_eq_abs]))
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · simp [iteratedFDeriv_const_of_ne hi0]

/-- A continuous linear map has vanishing iterated derivatives of order at least two. -/
theorem k1_norm_iteratedFDeriv_clm (A : G →L[ℝ] F) (x : G) (k : ℕ) :
    ‖iteratedFDeriv ℝ (k + 2) A x‖ = 0 := by
  rw [← norm_iteratedFDeriv_fderiv]
  have : fderiv ℝ ⇑A = fun _ => A := funext fun y => A.fderiv
  rw [this, iteratedFDeriv_succ_const]
  simp

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- `gate` only uses the norm of `E`; the statements about it below keep the inner product
-- instance of this section in their signatures, exactly as in the original statement file.
set_option linter.unusedSectionVars false

/-- The gate centred at `c`: `1` on the closed unit ball around `c`, `0` outside the ball of
radius `2`. -/
noncomputable def gate (c w : E) : ℝ := cut (‖w - c‖ ^ 2)

theorem gate_contDiff (c : E) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gate c) := by
  exact cut_contDiff.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ)

theorem gate_nonneg (c w : E) : 0 ≤ gate c w := by
  exact cut_nonneg _

theorem gate_le_one (c w : E) : gate c w ≤ 1 := by
  exact cut_le_one _

theorem gate_eq_one {c w : E} (h : ‖w - c‖ ≤ 1) : gate c w = 1 := by
  exact cut_eq_one (pow_le_one₀ (norm_nonneg _) h)

theorem gate_eq_zero {c w : E} (h : 2 ≤ ‖w - c‖) : gate c w = 0 := by
  exact cut_eq_zero (by nlinarith)

theorem gate_eventuallyEq_zero {c w : E} (h : 2 < ‖w - c‖) : gate c =ᶠ[𝓝 w] fun _ => 0 := by
  exact Filter.eventually_of_mem
    ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds h)
    fun _ hy => gate_eq_zero (le_of_lt hy)

theorem gate_hasFDerivAt (c w : E) :
    HasFDerivAt (gate c) ((2 * deriv cut (‖w - c‖ ^ 2)) • innerSL ℝ (w - c)) w := by
  have h : HasFDerivAt (gate c) _ w := (k1_cut_hasDerivAt (‖w - c‖ ^ 2)).comp_hasFDerivAt w
    ((hasFDerivAt_id w).sub_const c).norm_sq
  refine h.congr_fderiv ?_
  ext y
  simp only [id_eq, map_sub, ContinuousLinearMap.comp_id, smul_apply, sub_apply,
    coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

theorem k1_fderiv_norm_sq :
    fderiv ℝ (fun y : E => ‖y‖ ^ 2) = ⇑((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) := by
  funext y
  rw [fderiv_norm_sq_apply]
  ext z
  simp

/-- On the ball of radius `2`, the `i`-th derivative of the squared norm is at most `4 ^ i`
(`i ≥ 1`): the first derivative is `2 ⟪x, ·⟫`, the second is `2 ⟪·, ·⟫`, the others vanish. -/
theorem k1_norm_iteratedFDeriv_norm_sq_le {x : E} (hx : ‖x‖ ≤ 2) :
    ∀ i : ℕ, 1 ≤ i → ‖iteratedFDeriv ℝ i (fun y : E => ‖y‖ ^ 2) x‖ ≤ 4 ^ i
  | 0, h => absurd h (by norm_num)
  | 1, _ => by
    rw [norm_iteratedFDeriv_one, fderiv_norm_sq_apply, RCLike.norm_nsmul ℝ, innerSL_apply_norm]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, pow_one]
    linarith
  | 2, _ => by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, k1_fderiv_norm_sq,
      ContinuousLinearMap.fderiv, norm_smul]
    have := norm_innerSL_le ℝ (E := E)
    simp only [Real.norm_ofNat]
    linarith
  | (k + 3), _ => by
    rw [← norm_iteratedFDeriv_fderiv, k1_fderiv_norm_sq, k1_norm_iteratedFDeriv_clm]
    positivity

/-- The Faà di Bruno bound for the gate, in terms of a bound for the derivatives of `cut`. -/
theorem k1_norm_iteratedFDeriv_gate_le {n : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i ≤ n, ∀ τ, ‖iteratedFDeriv ℝ i cut τ‖ ≤ C) (c w : E) :
    ‖iteratedFDeriv ℝ n (gate c) w‖ ≤ n.factorial * C * 4 ^ n := by
  rcases lt_or_ge 2 ‖w - c‖ with h | h
  · rw [((gate_eventuallyEq_zero h).iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero,
      Pi.zero_apply, norm_zero]
    positivity
  · have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : E => ‖y - c‖ ^ 2) :=
      (contDiff_id.sub contDiff_const).norm_sq ℝ
    exact norm_iteratedFDeriv_comp_le cut_contDiff hf (WithTop.coe_le_coe.2 le_top) w
      (fun i hi => hC i hi _) fun i h1 _ => by
        rw [iteratedFDeriv_comp_sub (f := fun y : E => ‖y‖ ^ 2)]
        exact k1_norm_iteratedFDeriv_norm_sq_le h i h1

/-- The forcing potential with clipped linear part. -/
noncomputable def forcing (L : ℝ) (b z : E) : ℝ := 2 * L + clip L (inner ℝ b z)

theorem forcing_contDiff (L : ℝ) (b : E) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (forcing L b) := by
  exact contDiff_const.add ((clip_contDiff L).comp (innerSL ℝ b).contDiff)

theorem forcing_nonneg {L : ℝ} (hL : 0 < L) (b z : E) : 0 ≤ forcing L b z := by
  have := neg_le_of_abs_le (abs_clip_le hL (inner ℝ b z))
  unfold forcing
  linarith

theorem forcing_le {L : ℝ} (hL : 0 < L) (b z : E) : forcing L b z ≤ 4 * L := by
  have := le_of_abs_le (abs_clip_le hL (inner ℝ b z))
  unfold forcing
  linarith

theorem forcing_hasFDerivAt (L : ℝ) (b z : E) :
    HasFDerivAt (forcing L b) (deriv (clip L) (inner ℝ b z) • innerSL ℝ b) z := by
  exact (((clip_contDiff L).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z
    (innerSL ℝ b).hasFDerivAt).const_add (2 * L)

/-- Bound for the derivatives of the forcing potential in terms of those of `clip L`. -/
theorem k1_norm_iteratedFDeriv_forcing_le {L B C : ℝ} (hL : 0 < L) {n : ℕ} (hC0 : 0 ≤ C)
    (hC : ∀ τ, ‖iteratedFDeriv ℝ n (clip L) τ‖ ≤ C) {b : E} (hb : ‖b‖ ≤ B) (z : E) :
    ‖iteratedFDeriv ℝ n (forcing L b) z‖ ≤ 2 * L + C * B ^ n := by
  have h := k1_norm_iteratedFDeriv_const_add_mul_le
    ((clip_contDiff L).comp (innerSL ℝ b).contDiff) (2 * L) 1 z n
  simp only [one_mul, abs_one] at h
  refine h.trans (add_le_add (le_of_eq (abs_of_pos (by positivity))) ?_)
  rw [(innerSL ℝ b).iteratedFDeriv_comp_right (clip_contDiff L) z (WithTop.coe_le_coe.2 le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, innerSL_apply_norm]
  exact mul_le_mul (hC _) (pow_le_pow_left₀ (norm_nonneg b) hb n) (by positivity) hC0

/-- One link of the chain, as a function of the pair (previous block, current block). -/
noncomputable def linkFn (ϑ σ L : ℝ) (c b : E) (p : E × E) : ℝ :=
  (ϑ + σ * gate c p.1) * forcing L b p.2

theorem linkFn_contDiff (ϑ σ L : ℝ) (c b : E) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (linkFn ϑ σ L c b) := by
  exact (contDiff_const.add (contDiff_const.mul ((gate_contDiff c).comp contDiff_fst))).mul
    ((forcing_contDiff L b).comp contDiff_snd)

theorem linkFn_hasFDerivAt (ϑ σ L : ℝ) (c b : E) (p : E × E) :
    HasFDerivAt (linkFn ϑ σ L c b)
      ((forcing L b p.2 * (σ * (2 * deriv cut (‖p.1 - c‖ ^ 2)))) •
          (innerSL ℝ (p.1 - c)).comp (ContinuousLinearMap.fst ℝ E E) +
        ((ϑ + σ * gate c p.1) * deriv (clip L) (inner ℝ b p.2)) •
          (innerSL ℝ b).comp (ContinuousLinearMap.snd ℝ E E)) p := by
  have h1 : HasFDerivAt (fun q : E × E => ϑ + σ * gate c q.1)
      (σ • ((2 * deriv cut (‖p.1 - c‖ ^ 2)) • innerSL ℝ (p.1 - c)).comp
        (ContinuousLinearMap.fst ℝ E E)) p :=
    (((gate_hasFDerivAt c p.1).comp p hasFDerivAt_fst).const_mul σ).const_add ϑ
  have h2 : HasFDerivAt (fun q : E × E => forcing L b q.2)
      ((deriv (clip L) (inner ℝ b p.2) • innerSL ℝ b).comp (ContinuousLinearMap.snd ℝ E E)) p :=
    (forcing_hasFDerivAt L b p.2).comp p hasFDerivAt_snd
  refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  simp only [ContinuousLinearMap.smul_comp, map_sub, ContinuousLinearMap.sub_comp, add_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', coe_innerSL_apply,
    smul_eq_mul, sub_apply, ContinuousLinearMap.coe_fst']
  ring

/-- Leibniz bound for a link in terms of bounds for the gate and the forcing potential. -/
theorem k1_norm_iteratedFDeriv_linkFn_le {ϑ σ L : ℝ} {c b : E} {Cg Cf : ℕ → ℝ} {n : ℕ}
    (hϑ : |ϑ| ≤ 1) (hσ : |σ| ≤ 1) (hCg0 : ∀ i, 0 ≤ Cg i)
    (hCg : ∀ i w, ‖iteratedFDeriv ℝ i (gate c) w‖ ≤ Cg i)
    (hCf : ∀ i z, ‖iteratedFDeriv ℝ i (forcing L b) z‖ ≤ Cf i) (p : E × E) :
    ‖iteratedFDeriv ℝ n (linkFn ϑ σ L c b) p‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (1 + Cg i) * Cf (n - i) := by
  have hF := (gate_contDiff c).comp (ContinuousLinearMap.fst ℝ E E).contDiff
  have hG := (forcing_contDiff L b).comp (ContinuousLinearMap.snd ℝ E E).contDiff
  have hF' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : E × E => ϑ + σ * (gate c ∘ ContinuousLinearMap.fst ℝ E E) q) :=
    contDiff_const.add (contDiff_const.mul hF)
  refine (norm_iteratedFDeriv_mul_le hF' hG p (n := n) (WithTop.coe_le_coe.2 le_top)).trans
    (Finset.sum_le_sum fun i _ => ?_)
  have h0 := (k1_norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.fst ℝ E E)
    (ContinuousLinearMap.norm_fst_le ℝ E E) (gate_contDiff c) p i).trans (hCg i _)
  have h1 := (k1_norm_iteratedFDeriv_const_add_mul_le hF ϑ σ p i).trans
    (add_le_add hϑ (mul_le_mul hσ h0 (norm_nonneg _) zero_le_one))
  have h2 := (k1_norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.snd ℝ E E)
    (ContinuousLinearMap.norm_snd_le ℝ E E) (forcing_contDiff L b) p (n - i)).trans (hCf (n - i) _)
  rw [one_mul] at h1
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (hCg0 i)))

end

/-- Uniform bounds for the derivatives of the gate. -/
theorem gate_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) (c w : EuclideanSpace ℝ (Fin M)),
      ‖iteratedFDeriv ℝ n (gate c) w‖ ≤ C := by
  choose Cc hCc0 hCc using cut_bound
  have hS : 0 ≤ ∑ i ∈ Finset.range (n + 1), Cc i := Finset.sum_nonneg fun i _ => hCc0 i
  refine ⟨n.factorial * (∑ i ∈ Finset.range (n + 1), Cc i) * 4 ^ n, by positivity,
    fun M c w => k1_norm_iteratedFDeriv_gate_le hS (fun i hi τ => (hCc i τ).trans ?_) c w⟩
  exact Finset.single_le_sum (f := Cc) (fun j _ => hCc0 j)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- Uniform bounds for the derivatives of the forcing potential. -/
theorem forcing_bound {L : ℝ} (hL : 0 < L) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) (b z : EuclideanSpace ℝ (Fin M)), ‖b‖ ≤ B →
      ‖iteratedFDeriv ℝ n (forcing L b) z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := clip_bound hL n
  exact ⟨2 * L + C * B ^ n, by positivity, fun M b z hb =>
    k1_norm_iteratedFDeriv_forcing_le hL hC0 hC hb z⟩

/-- Uniform bounds for the derivatives of a link. -/
theorem linkFn_bound {L : ℝ} (hL : 0 < L) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) (ϑ σ : ℝ) (c b : EuclideanSpace ℝ (Fin M))
      (p : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin M)),
      |ϑ| ≤ 1 → |σ| ≤ 1 → ‖b‖ ≤ B →
      ‖iteratedFDeriv ℝ n (linkFn ϑ σ L c b) p‖ ≤ C := by
  choose Cg hCg0 hCg using gate_bound
  choose Cf hCf0 hCf using forcing_bound hL hB
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (1 + Cg i) * Cf (n - i),
    Finset.sum_nonneg fun i _ => ?_, fun M ϑ σ c b p hϑ hσ hb =>
      k1_norm_iteratedFDeriv_linkFn_le hϑ hσ hCg0 (fun i w => hCg i M c w)
        (fun i z => hCf i M b z hb) p⟩
  have := hCg0 i
  have := hCf0 (n - i)
  positivity

end HOTrap.DIC

/-!
# Generic lemmas on iterated derivatives: Lipschitz bounds, block sums, quadratic forms, scaling

Part of the proof of `HOTrap.Supplement.delayed_information_chain`.
-/

namespace HOTrap.DIC

section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A bound on the `(p+1)`-st derivative gives a Lipschitz bound on the `p`-th derivative. -/
theorem lipschitz_iteratedFDeriv_of_bound {f : X → ℝ} {p : ℕ} {L : ℝ}
    (hf : ContDiff ℝ (p + 1) f) (hb : ∀ x, ‖iteratedFDeriv ℝ (p + 1) f x‖ ≤ L) (x y : X) :
    ‖iteratedFDeriv ℝ p f x - iteratedFDeriv ℝ p f y‖ ≤ L * ‖x - y‖ := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ p f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self p)
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z)
    (fun z _ => by rw [norm_fderiv_iteratedFDeriv]; exact hb z) (Set.mem_univ y) (Set.mem_univ x)

/-- Cauchy–Schwarz in the form used for the block sum: if `∑ f² ≤ 2a²` and `∑ g² ≤ 2b²`
then `∑ f g ≤ 2ab`. -/
theorem k2_sum_mul_le {ι : Type*} [Fintype ι] (f g : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ s, f s ^ 2 ≤ 2 * a ^ 2) (hg : ∑ s, g s ^ 2 ≤ 2 * b ^ 2) :
    ∑ s, f s * g s ≤ 2 * a * b := by
  have h2 : (∑ s, f s * g s) ^ 2 ≤ (2 * a * b) ^ 2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans (by
      calc (∑ s, f s ^ 2) * ∑ s, g s ^ 2 ≤ (2 * a ^ 2) * (2 * b ^ 2) :=
            mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (2 * a * b) ^ 2 := by ring)
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-- A sum of functions each of which depends on `x` through a linear map `P s`, where the maps
`P s` are contractions that overlap at most twice, has `n`-th derivative (`n ≥ 2`) bounded by
twice the common bound of the summands. -/
theorem norm_iteratedFDeriv_sum_comp_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι : Type*} [Fintype ι] (P : ι → X →L[ℝ] Y) (h : ι → Y → ℝ) {n : ℕ} (hn : 2 ≤ n) {C : ℝ}
    (hC : 0 ≤ C) (hh : ∀ s, ContDiff ℝ n (h s))
    (hb : ∀ s y, ‖iteratedFDeriv ℝ n (h s) y‖ ≤ C)
    (hP1 : ∀ s v, ‖P s v‖ ≤ ‖v‖) (hP2 : ∀ v, ∑ s, ‖P s v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2) (x : X) :
    ‖iteratedFDeriv ℝ n (fun x => ∑ s, h s (P s x)) x‖ ≤ 2 * C := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  -- the derivative of the sum is the sum of the derivatives of the blocks, precomposed with `P s`
  have h1 : iteratedFDeriv ℝ (m + 2) (fun x => ∑ s, h s (P s x)) x
      = ∑ s, (iteratedFDeriv ℝ (m + 2) (h s) (P s x)).compContinuousLinearMap fun _ => P s := by
    refine (iteratedFDeriv_fun_sum_apply (f := fun s => h s ∘ P s) (u := Finset.univ)
      (fun s _ => ((hh s).comp_continuousLinearMap (g := P s)).contDiffAt)).trans ?_
    exact Finset.sum_congr rfl fun s _ => (P s).iteratedFDeriv_comp_right (hh s) x le_rfl
  rw [h1]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [sum_apply]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hprod : ∀ w : Fin (m + 2) → ℝ, ∏ i, w i = w 0 * w 1 * ∏ i : Fin m, w i.succ.succ := by
    intro w
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_assoc]
    rfl
  calc ‖∑ s, iteratedFDeriv ℝ (m + 2) (h s) (P s x) (fun i => P s (v i))‖
      ≤ ∑ s, ‖iteratedFDeriv ℝ (m + 2) (h s) (P s x) (fun i => P s (v i))‖ := norm_sum_le _ _
    _ ≤ ∑ s, C * ∏ i, ‖P s (v i)‖ :=
        Finset.sum_le_sum fun s _ => ContinuousMultilinearMap.le_of_opNorm_le (hb s _) _
    _ ≤ ∑ s, C * (‖P s (v 0)‖ * ‖P s (v 1)‖ * ∏ i : Fin m, ‖v i.succ.succ‖) := by
        refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ hC
        rw [hprod fun i => ‖P s (v i)‖]
        exact mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hP1 s _) (by positivity)
    _ = C * (∑ s, ‖P s (v 0)‖ * ‖P s (v 1)‖) * ∏ i : Fin m, ‖v i.succ.succ‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ C * (2 * ‖v 0‖ * ‖v 1‖) * ∏ i : Fin m, ‖v i.succ.succ‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        exact k2_sum_mul_le _ _ (norm_nonneg _) (norm_nonneg _) (hP2 _) (hP2 _)
    _ = 2 * C * ∏ i, ‖v i‖ := by
        rw [hprod fun i => ‖v i‖]; ring

theorem quad_contDiff (B : X →L[ℝ] X →L[ℝ] ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => B x x) := by
  exact B.contDiff.clm_apply contDiff_id

theorem quad_hasFDerivAt (B : X →L[ℝ] X →L[ℝ] ℝ) (x : X) :
    HasFDerivAt (fun x => B x x) (B x + B.flip x) x := by
  simpa using (B.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)

/-- The derivative of the quadratic form `x ↦ B x x` is the continuous linear map `B + B.flip`. -/
theorem k2_quad_fderiv (B : X →L[ℝ] X →L[ℝ] ℝ) :
    fderiv ℝ (fun x => B x x) = ⇑(B + B.flip) :=
  funext fun x => (quad_hasFDerivAt B x).fderiv

theorem quad_iteratedFDeriv_two_le (B : X →L[ℝ] X →L[ℝ] ℝ) (x : X) :
    ‖iteratedFDeriv ℝ 2 (fun x => B x x) x‖ ≤ 2 * ‖B‖ := by
  rw [← norm_iteratedFDeriv_fderiv, k2_quad_fderiv, norm_iteratedFDeriv_one,
    ContinuousLinearMap.fderiv]
  calc ‖B + B.flip‖ ≤ ‖B‖ + ‖B.flip‖ := ContinuousLinearMap.opNorm_add_le _ _
    _ = 2 * ‖B‖ := by rw [ContinuousLinearMap.opNorm_flip]; ring

theorem quad_iteratedFDeriv_eq_zero (B : X →L[ℝ] X →L[ℝ] ℝ) {n : ℕ} (hn : 3 ≤ n) (x : X) :
    iteratedFDeriv ℝ n (fun x => B x x) x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  have hT : fderiv ℝ ⇑(B + B.flip) = fun _ => B + B.flip :=
    funext fun y => (B + B.flip).fderiv
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, k2_quad_fderiv, ← norm_iteratedFDeriv_fderiv,
    hT, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
  simp

/-- Iterated derivatives of `x ↦ a * g (c • x)`. -/
theorem iteratedFDeriv_scale {g : X → ℝ} (a c : ℝ) {n : ℕ} (hg : ContDiff ℝ n g) (x : X) :
    iteratedFDeriv ℝ n (fun x => a * g (c • x)) x = (a * c ^ n) • iteratedFDeriv ℝ n g (c • x) := by
  have h1 : ContDiff ℝ n (fun x => g (c • x)) := hg.comp (contDiff_const_smul c)
  have h2 := iteratedFDeriv_const_smul_apply' (a := a) (h1.contDiffAt (x := x))
  simp only [smul_eq_mul] at h2
  rw [h2, iteratedFDeriv_comp_const_smul c hg, smul_smul]

end

/-- Scaling of the Hölder class with exponent one. -/
theorem holderClass_scale {d p : ℕ} {L a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : HOTrap.HolderClass p 1 L g) :
    HOTrap.HolderClass p 1 (a * c ^ (p + 1) * L) (fun x => a * g (c • x)) := by
  obtain ⟨hg1, hg2⟩ := hg
  refine ⟨contDiff_const.mul (hg1.comp (contDiff_const_smul c)), fun x y => ?_⟩
  have h := hg2 (c • x) (c • y)
  rw [Real.rpow_one, ← smul_sub, norm_smul, Real.norm_of_nonneg hc] at h
  rw [iteratedFDeriv_scale a c hg1, iteratedFDeriv_scale a c hg1, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.rpow_one]
  calc a * c ^ p * ‖iteratedFDeriv ℝ p g (c • x) - iteratedFDeriv ℝ p g (c • y)‖
      ≤ a * c ^ p * (L * (c * ‖x - y‖)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = a * c ^ (p + 1) * L * ‖x - y‖ := by ring

/-- The Hölder class with exponent one from a bound on the next derivative. -/
theorem holderClass_of_bound {d p : ℕ} {L : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContDiff ℝ (p + 1) g) (hb : ∀ x, ‖iteratedFDeriv ℝ (p + 1) g x‖ ≤ L) :
    HOTrap.HolderClass p 1 L g := by
  refine ⟨hg.of_le (by exact_mod_cast Nat.le_succ p), fun x y => ?_⟩
  rw [Real.rpow_one]
  exact lipschitz_iteratedFDeriv_of_bound hg hb x y

/-- Gradient of `x ↦ a * g (c • x)`. -/
theorem gradient_scale {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ} (a c : ℝ)
    (hg : Differentiable ℝ g) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun x => a * g (c • x)) x = (a * c) • gradient g (c • x) := by
  have h1 : HasFDerivAt (fun x => a * g (c • x))
      (a • (fderiv ℝ g (c • x)).comp (c • ContinuousLinearMap.id ℝ _)) x :=
    (((hg (c • x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul c)).const_mul a
  have h2 : fderiv ℝ (fun x => a * g (c • x)) x = (a * c) • fderiv ℝ g (c • x) := by
    rw [h1.fderiv]
    ext v
    simp [mul_assoc]
  rw [gradient, h2, map_smul, gradient]

end HOTrap.DIC

/-!
# Block sizes and the numerical dimension conditions

Pure combinatorics and real-number estimates used in the final assembly of the delayed-information
chain.
-/

namespace HOTrap.DIC

/-- Distributing `M` coordinates over a finite index type: if the target sizes `nn x` sum to at
most `M`, there is an assignment `blk : Fin M → ι` whose fibres have at least the target sizes. -/
theorem dn_exists_blk {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : ℕ} (nn : ι → ℕ)
    (h : ∑ x, nn x ≤ M) :
    ∃ blk : Fin M → ι, ∀ x, nn x ≤ Fintype.card {i : Fin M // blk i = x} := by
  have hcard : Fintype.card (Σ x, Fin (nn x)) ≤ Fintype.card (Fin M) := by
    rw [Fintype.card_sigma]
    simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨d⟩ := ‹Nonempty ι›
  have hblk : ∀ p : (Σ x, Fin (nn x)),
      Function.extend e Sigma.fst (fun _ => d) (e p) = p.1 :=
    fun p => e.injective.extend_apply _ _ p
  refine ⟨Function.extend e Sigma.fst (fun _ => d), fun x => ?_⟩
  have hle : Fintype.card (Fin (nn x)) ≤
      Fintype.card {i : Fin M // Function.extend e Sigma.fst (fun _ => d) i = x} :=
    Fintype.card_le_of_injective (fun l => ⟨e ⟨x, l⟩, hblk ⟨x, l⟩⟩) (by
      intro l l' hll
      have h1 : e ⟨x, l⟩ = e ⟨x, l'⟩ := congrArg Subtype.val hll
      have h2 := e.injective h1
      simpa using h2)
  simpa using hle

/-- Telescoping bound for the partial sums of `∑ 1 / (i + 1)²`. -/
theorem dn_sum_inv_sq (t : ℕ) :
    ∑ i ∈ Finset.range (t + 1), 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((t : ℝ) + 1) := by
  induction t with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
        1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- The partial sums of `∑ 1 / (i + 1)²` are at most `2`. -/
theorem dn_sum_inv_sq_le_two (t : ℕ) :
    ∑ i ∈ Finset.range t, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 := by
  rcases t with _ | n
  · simp
  · have h := dn_sum_inv_sq n
    have hn : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- The target sizes `M / (16 (i+1)²)` sum to at most `M / 8`. -/
theorem dn_sum_div_le (M t : ℕ) :
    8 * ∑ i ∈ Finset.range t, M / (16 * (i + 1) ^ 2) ≤ M := by
  have h1 : ((∑ i ∈ Finset.range t, M / (16 * (i + 1) ^ 2) : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range t, (M : ℝ) / 16 * (1 / ((i : ℝ) + 1) ^ 2) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ((M / (16 * (i + 1) ^ 2) : ℕ) : ℝ)
        ≤ (M : ℝ) / ((16 * (i + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (M : ℝ) / 16 * (1 / ((i : ℝ) + 1) ^ 2) := by
        push_cast
        field_simp
  have h2 : ∑ i ∈ Finset.range t, (M : ℝ) / 16 * (1 / ((i : ℝ) + 1) ^ 2) ≤ (M : ℝ) / 16 * 2 := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (dn_sum_inv_sq_le_two t) (by positivity)
  have h3 : ((8 * ∑ i ∈ Finset.range t, M / (16 * (i + 1) ^ 2) : ℕ) : ℝ) ≤ (M : ℝ) := by
    rw [Nat.cast_mul]
    push_cast at h1 ⊢
    linarith
  exact_mod_cast h3

/-- The size bounds for the node `inr i`: with `q = M / (16 (i+1)²)` we have `2 (K + 1) ≤ q` and
`M ≤ 32 (i+1)² (q - K)`. -/
theorem dn_inr_bound {t M K : ℕ} (hM : 32 * t ^ 2 * (K + 1) ≤ M) (i : ℕ) (hi : i < t) :
    2 * (K + 1) ≤ M / (16 * (i + 1) ^ 2) ∧
      M ≤ 16 * (i + 1) ^ 2 * (2 * (M / (16 * (i + 1) ^ 2) - K)) := by
  have hc : 0 < 16 * (i + 1) ^ 2 := by positivity
  have hsq : (i + 1) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hi 2
  have h1 : 2 * (K + 1) ≤ M / (16 * (i + 1) ^ 2) := by
    rw [Nat.le_div_iff_mul_le hc]
    calc 2 * (K + 1) * (16 * (i + 1) ^ 2) = 32 * (i + 1) ^ 2 * (K + 1) := by ring
      _ ≤ 32 * t ^ 2 * (K + 1) := by gcongr
      _ ≤ M := hM
  refine ⟨h1, ?_⟩
  have h2 : M < 16 * (i + 1) ^ 2 * (M / (16 * (i + 1) ^ 2) + 1) := Nat.lt_mul_div_succ M hc
  have h3 : M / (16 * (i + 1) ^ 2) + 1 ≤ 2 * (M / (16 * (i + 1) ^ 2) - K) := by omega
  exact h2.le.trans (Nat.mul_le_mul_left _ h3)

/-- **Block assignment.** If `M ≥ 32 t² (K + 1)`, the `M` coordinates can be distributed over the
`t + 2` nodes so that node `inl a` gets at least `M / 16 + K` coordinates and node `inr i` at least
`M / (32 (i+1)²) + K` coordinates. -/
theorem exists_blocks {t M K : ℕ} (ht : 1 ≤ t) (hM : 32 * t ^ 2 * (K + 1) ≤ M) :
    ∃ (blk : Fin M → Fin 2 ⊕ Fin t) (dd : Fin 2 ⊕ Fin t → ℕ),
      (∀ x, dd x + K ≤ Fintype.card {i : Fin M // blk i = x}) ∧
      (∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a)) ∧
      (∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i)) := by
  have hne : Nonempty (Fin 2 ⊕ Fin t) := ⟨Sum.inl 0⟩
  have hM1 : 32 * (K + 1) ≤ M := by
    have ht2 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ ht
    calc 32 * (K + 1) = 32 * 1 * (K + 1) := by ring
      _ ≤ 32 * t ^ 2 * (K + 1) := by gcongr
      _ ≤ M := hM
  -- the target sizes
  obtain ⟨nn, hnl, hnr⟩ : ∃ nn : Fin 2 ⊕ Fin t → ℕ, (∀ a, nn (Sum.inl a) = M / 8) ∧
      ∀ i : Fin t, nn (Sum.inr i) = M / (16 * ((i : ℕ) + 1) ^ 2) :=
    ⟨Sum.elim (fun _ => M / 8) (fun i => M / (16 * ((i : ℕ) + 1) ^ 2)), fun _ => rfl, fun _ => rfl⟩
  have hK : ∀ x, K ≤ nn x := by
    rintro (a | i)
    · rw [hnl]
      omega
    · rw [hnr]
      have h := (dn_inr_bound hM i i.2).1
      omega
  have hsum : ∑ x, nn x ≤ M := by
    rw [Fintype.sum_sum_type]
    simp only [hnl, hnr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h := dn_sum_div_le M t
    rw [Fin.sum_univ_eq_sum_range (fun i => M / (16 * (i + 1) ^ 2)) t]
    omega
  obtain ⟨blk, hblk⟩ := dn_exists_blk nn hsum
  refine ⟨blk, fun x => nn x - K, fun x => ?_, fun a => ?_, fun i => ?_⟩
  · have hx := hblk x
    have hKx := hK x
    change nn x - K + K ≤ _
    omega
  · change (M : ℝ) / 16 ≤ ((nn (Sum.inl a) - K : ℕ) : ℝ)
    rw [hnl]
    have h : M ≤ 16 * (M / 8 - K) := by omega
    have h' : (M : ℝ) ≤ 16 * ((M / 8 - K : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · change (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ ((nn (Sum.inr i) - K : ℕ) : ℝ)
    rw [hnr]
    have h := (dn_inr_bound hM i i.2).2
    have h' : (M : ℝ) ≤ 16 * ((i : ℝ) + 1) ^ 2 *
        (2 * ((M / (16 * ((i : ℕ) + 1) ^ 2) - K : ℕ) : ℝ)) := by exact_mod_cast h
    rw [div_le_iff₀ (by positivity)]
    linarith

/-- The delay `t = ⌊√κ / 4⌋` satisfies `16 t² ≤ κ`. -/
theorem delay_sq_le {κ : ℝ} (hκ : 0 ≤ κ) {t : ℕ} (ht : t = ⌊(1 / 4 : ℝ) * Real.sqrt κ⌋₊) :
    16 * (t : ℝ) ^ 2 ≤ κ := by
  have h1 : (t : ℝ) ≤ (1 / 4 : ℝ) * Real.sqrt κ := by
    rw [ht]
    exact Nat.floor_le (by positivity)
  have h2 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h3 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ
  nlinarith [Real.sqrt_nonneg κ]

/-- Elementary facts about `T = N t` and `Q = 12 N T (T + 2)`: `1 ≤ T`, `t ≤ T` and
`t + 3 ≤ Q`. -/
theorem dn_NT {N t : ℕ} (hN : 1 ≤ N) (ht : 1 ≤ t) :
    (1 : ℝ) ≤ ((N * t : ℕ) : ℝ) ∧ (t : ℝ) ≤ ((N * t : ℕ) : ℝ) ∧
      (t : ℝ) + 3 ≤ 12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hT : (t : ℝ) ≤ ((N * t : ℕ) : ℝ) := by
    push_cast
    nlinarith
  refine ⟨le_trans ht' hT, hT, ?_⟩
  have h1 : (t : ℝ) * 3 ≤ ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2) :=
    mul_le_mul hT (by linarith) (by norm_num) (by linarith)
  have h2 : 12 * 1 * (((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2)) ≤
      12 * (N : ℝ) * (((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2)) := by
    have h0 : (0 : ℝ) ≤ ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2) := by nlinarith
    exact mul_le_mul_of_nonneg_right (by linarith) h0
  nlinarith

/-- The dimension condition gives room for the blocks with `K = 3 N t`. -/
theorem dim_blocks {κ : ℝ} {N t M : ℕ} (hN : 1 ≤ N) (ht : 1 ≤ t) (hκ : 16 * (t : ℝ) ^ 2 ≤ κ)
    (hM : 64 * (κ * (((N * t : ℕ) : ℝ) +
      Real.log (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2)))) ≤ (M : ℝ)) :
    32 * t ^ 2 * (3 * (N * t) + 1) ≤ M := by
  obtain ⟨hT1, hTt, hQ⟩ := dn_NT hN ht
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hlog : 0 ≤ Real.log (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2)) :=
    Real.log_nonneg (by linarith)
  have key : (32 : ℝ) * (t : ℝ) ^ 2 * (3 * ((N * t : ℕ) : ℝ) + 1) ≤ (M : ℝ) := by
    generalize ((N * t : ℕ) : ℝ) = T at *
    generalize Real.log (12 * (N : ℝ) * T * (T + 2)) = L at *
    have ht2 : (0 : ℝ) ≤ (t : ℝ) ^ 2 := by positivity
    have hκ0 : 0 ≤ κ := by linarith
    have h1 : 16 * (t : ℝ) ^ 2 * T ≤ κ * T := mul_le_mul_of_nonneg_right hκ (by linarith)
    have h2 : 0 ≤ κ * L := mul_nonneg hκ0 hlog
    have h3 : (t : ℝ) ^ 2 * 1 ≤ (t : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hT1 ht2
    nlinarith
  exact_mod_cast key

/-- The common exponential bound: `exp (-M / (512 t²)) ≤ 1 / Q²` under the dimension condition. -/
theorem dn_exp_le {κ T Q M s : ℝ} (hs : 1 ≤ s) (hκ : 16 * s ^ 2 ≤ κ) (hT : 0 ≤ T) (hQ : 1 ≤ Q)
    (hM : 64 * (κ * (T + Real.log Q)) ≤ M) :
    Real.exp (-(M / (512 * s ^ 2))) ≤ 1 / Q ^ 2 := by
  have hlog : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hs2 : 0 < s ^ 2 := by positivity
  have hκ0 : 0 ≤ κ := by linarith
  have h1 : 1024 * s ^ 2 * Real.log Q ≤ M := by
    have h1a : 16 * s ^ 2 * Real.log Q ≤ κ * Real.log Q := mul_le_mul_of_nonneg_right hκ hlog
    have h1b : 0 ≤ κ * T := mul_nonneg hκ0 hT
    nlinarith
  have h2 : 2 * Real.log Q ≤ M / (512 * s ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hQpos : 0 < Q := by linarith
  calc Real.exp (-(M / (512 * s ^ 2))) ≤ Real.exp (-(2 * Real.log Q)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = 1 / Q ^ 2 := by
        rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hQpos, one_div, sq]

/-- The dimension condition makes the Gaussian failure probability of one phase at most
`1 / (12 N T (T + 2))` with `T = N t`. -/
theorem dim_tail {κ : ℝ} {N t M : ℕ} (hN : 1 ≤ N) (ht : 1 ≤ t) (hκ : 16 * (t : ℝ) ^ 2 ≤ κ)
    (hM : 64 * (κ * (((N * t : ℕ) : ℝ) +
      Real.log (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2)))) ≤ (M : ℝ))
    (dd : Fin 2 ⊕ Fin t → ℕ) (hw0 : ∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a))
    (hw1 : ∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i)) :
    Real.exp (-(M : ℝ) / 8) + ∑ x, Real.exp (-(dd x : ℝ) / 16) ≤
      1 / (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2)) := by
  obtain ⟨hT1, hTt, hQ⟩ := dn_NT hN ht
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have ht2 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
  have hQ1 : (1 : ℝ) ≤ 12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2) := by linarith
  have hE := dn_exp_le ht' hκ (by linarith) hQ1 hM
  generalize 12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2) = Q at *
  have hQpos : 0 < Q := by linarith
  -- every exponential is at most `E = exp (-M / (512 t²))`
  have hE0 : Real.exp (-(M : ℝ) / 8) ≤ Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2))) := by
    apply Real.exp_le_exp.mpr
    have h : (M : ℝ) / (512 * (t : ℝ) ^ 2) ≤ (M : ℝ) / 8 :=
      div_le_div_of_nonneg_left hM0 (by norm_num) (by linarith)
    linarith
  have hEx : ∀ x, Real.exp (-(dd x : ℝ) / 16) ≤ Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2))) := by
    intro x
    apply Real.exp_le_exp.mpr
    rcases x with a | i
    · have h : (M : ℝ) / (512 * (t : ℝ) ^ 2) ≤ (M : ℝ) / 256 :=
        div_le_div_of_nonneg_left hM0 (by norm_num) (by linarith)
      have := hw0 a
      linarith
    · have hi : ((i : ℕ) : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast i.2
      have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have hsq : (((i : ℕ) : ℝ) + 1) ^ 2 ≤ (t : ℝ) ^ 2 := by nlinarith
      have h : (M : ℝ) / (32 * (t : ℝ) ^ 2) ≤ (M : ℝ) / (32 * (((i : ℕ) : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_left hM0 (by positivity) (by linarith)
      have h' : (M : ℝ) / (512 * (t : ℝ) ^ 2) = (M : ℝ) / (32 * (t : ℝ) ^ 2) / 16 := by
        field_simp
        ring
      have := hw1 i
      linarith
  have hsum : ∑ x, Real.exp (-(dd x : ℝ) / 16) ≤
      ((2 : ℝ) + t) * Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2))) := by
    calc ∑ x, Real.exp (-(dd x : ℝ) / 16)
        ≤ ∑ _x : Fin 2 ⊕ Fin t, Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2))) :=
          Finset.sum_le_sum fun x _ => hEx x
      _ = ((2 : ℝ) + t) * Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2))) := by
          simp
  generalize Real.exp (-((M : ℝ) / (512 * (t : ℝ) ^ 2))) = E at *
  have hQ2 : 0 < Q ^ 2 := by positivity
  have h1 : ((t : ℝ) + 3) * E ≤ ((t : ℝ) + 3) * (1 / Q ^ 2) :=
    mul_le_mul_of_nonneg_left hE (by linarith)
  have h2 : ((t : ℝ) + 3) * (1 / Q ^ 2) ≤ Q * (1 / Q ^ 2) :=
    mul_le_mul_of_nonneg_right hQ (by positivity)
  have h3 : Q * (1 / Q ^ 2) = 1 / Q := by
    field_simp
  linarith

end HOTrap.DIC

/-!
# Rescaling a first-order algorithm

An algorithm run on `x ↦ a * g (c • x)` is the same as a rescaled algorithm run on `g`.
-/

namespace HOTrap.DIC

open HOTrap.Supplement

/-- Rescaling of a transcript of value-and-gradient responses: the values are multiplied by `a`
and the gradients by `a * c`.  This turns the responses of the oracle of `g` at the points `c • x`
into the responses of the oracle of `x ↦ a * g (c • x)` at the points `x`. -/
noncomputable def z0_T {d : ℕ} (a c : ℝ) {j : ℕ} (h : Fin j → ℝ × EuclideanSpace ℝ (Fin d)) :
    Fin j → ℝ × EuclideanSpace ℝ (Fin d) :=
  fun i => (a * (h i).1, (a * c) • (h i).2)

theorem z0_T_measurable {d : ℕ} (a c : ℝ) (j : ℕ) :
    Measurable (z0_T (d := d) a c (j := j)) :=
  measurable_pi_lambda _ fun i =>
    ((measurable_pi_apply i).fst.const_mul a).prodMk
      ((measurable_pi_apply i).snd.const_smul (a * c))

/-- The rescaled algorithm: it rescales the transcript it has received, asks `A` for its next
point, and queries (or outputs) `c` times that point. -/
noncomputable def z0_alg {d : ℕ} (a c : ℝ) (A : RandomFOAlg d Unit) : RandomFOAlg d Unit where
  budget := A.budget
  query j p := c • A.query j (p.1, z0_T a c p.2)
  output p := c • A.output (p.1, z0_T a c p.2)
  query_measurable j :=
    ((A.query_measurable j).comp
      (measurable_fst.prodMk ((z0_T_measurable a c j).comp measurable_snd))).const_smul c
  output_measurable :=
    (A.output_measurable.comp
      (measurable_fst.prodMk ((z0_T_measurable a c A.budget).comp measurable_snd))).const_smul c

/-- One step of the transcript recursion. -/
theorem z0_answers_succ {d : ℕ} (A : RandomFOAlg d Unit) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ℕ) :
    A.answers f () (n + 1) =
      Fin.lastCases (f (A.query n ((), A.answers f () n)),
        gradient f (A.query n ((), A.answers f () n))) (A.answers f () n) :=
  rfl

/-- The rescaled transcript of the rescaled algorithm on `g` is the transcript of `A` on
`x ↦ a * g (c • x)`. -/
theorem z0_answers {d : ℕ} (a c : ℝ) (A : RandomFOAlg d Unit)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Differentiable ℝ g) (n : ℕ) :
    z0_T a c ((z0_alg a c A).answers g () n) = A.answers (fun x => a * g (c • x)) () n := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    have hq : (z0_alg a c A).query n ((), (z0_alg a c A).answers g () n)
        = c • A.query n ((), A.answers (fun x => a * g (c • x)) () n) := by
      rw [← ih]
      rfl
    rw [z0_answers_succ, z0_answers_succ, hq]
    funext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [z0_T, Fin.lastCases_last]
      rw [gradient_scale a c hg]
    · simp only [z0_T, Fin.lastCases_castSucc]
      exact congrFun ih i'

/-- For every deterministic first-order algorithm `A` there is an algorithm `A'` with the same
budget whose run on `g` is `c` times the run of `A` on the rescaled function
`x ↦ a * g (c • x)`. -/
theorem exists_scaled_alg {d : ℕ} (a c : ℝ) (A : RandomFOAlg d Unit) :
    ∃ A' : RandomFOAlg d Unit, A'.budget = A.budget ∧
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, Differentiable ℝ g →
        A'.run g () = c • A.run (fun x => a * g (c • x)) () := by
  refine ⟨z0_alg a c A, rfl, fun g hg => ?_⟩
  change c • A.output ((), z0_T a c ((z0_alg a c A).answers g () A.budget)) = _
  rw [z0_answers a c A hg]
  rfl

end HOTrap.DIC

/-!
# The one-phase instance and the exclusion argument

The instance is `A = U D U⁻¹` with a diagonal `D` whose entries are the spectral nodes, and
`b = B γ / ‖γ‖`.  Any vector of the Krylov-type space `Ksp` is far from `A⁻¹ b` with high
probability over the Gaussian direction `γ`.
-/

namespace HOTrap.DIC

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {M : ℕ}

/-- The diagonal operator with entries `lam`. -/
noncomputable def diagOp (lam : Fin M → ℝ) : Vec M →L[ℝ] Vec M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => lam i * x i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm] }

theorem diagOp_apply (lam : Fin M → ℝ) (x : Vec M) (i : Fin M) :
    diagOp lam x i = lam i * x i := rfl

theorem vec_inner_eq (x y : Vec M) : inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem vec_norm_sq_eq (x : Vec M) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, vec_inner_eq]
  exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm

theorem inner_diagOp (lam : Fin M → ℝ) (x y : Vec M) :
    inner ℝ (diagOp lam x) y = inner ℝ x (diagOp lam y) := by
  rw [vec_inner_eq, vec_inner_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagOp_apply, diagOp_apply]; ring

theorem diagOp_inv_cancel {lam : Fin M → ℝ} (h : ∀ i, lam i ≠ 0) (x : Vec M) :
    diagOp lam (diagOp (fun i => (lam i)⁻¹) x) = x := by
  ext i
  rw [diagOp_apply, diagOp_apply, mul_inv_cancel_left₀ (h i)]

theorem norm_sq_le_inner_diagOp {lam : Fin M → ℝ} (h : ∀ i, 1 ≤ lam i) (z : Vec M) :
    ‖z‖ ^ 2 ≤ inner ℝ z (diagOp lam z) := by
  rw [vec_norm_sq_eq, vec_inner_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [diagOp_apply]
  nlinarith [h i, sq_nonneg (z i)]

theorem norm_diagOp_le {lam : Fin M → ℝ} {κ : ℝ} (h0 : ∀ i, 0 ≤ lam i) (hκ : ∀ i, lam i ≤ κ)
    (hκ0 : 0 ≤ κ) (z : Vec M) : ‖diagOp lam z‖ ≤ κ * ‖z‖ := by
  have hsq : ‖diagOp lam z‖ ^ 2 ≤ (κ * ‖z‖) ^ 2 := by
    rw [mul_pow, vec_norm_sq_eq, vec_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [diagOp_apply, mul_pow]
    have : lam i ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (h0 i) (hκ i) 2
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hκ0 (norm_nonneg _))).1 hsq

/-- The standard coordinate vectors. -/
noncomputable def ecF (i : Fin M) : Vec M := EuclideanSpace.single i (1 : ℝ)

theorem ecF_apply (i j : Fin M) : (ecF i : Vec M) j = if j = i then 1 else 0 := by
  simp [ecF]

theorem diagOp_ecF (lam : Fin M → ℝ) (i : Fin M) : diagOp lam (ecF i) = lam i • ecF i := by
  ext j
  rw [diagOp_apply, PiLp.smul_apply, ecF_apply, smul_eq_mul]
  by_cases h : j = i
  · rw [if_pos h, h]
  · rw [if_neg h, mul_zero, mul_zero]

theorem inner_ecF (i j : Fin M) : inner ℝ (ecF i : Vec M) (ecF j) = if i = j then 1 else 0 := by
  rw [vec_inner_eq]
  simp only [ecF_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · rw [if_pos hk, if_neg (by rw [hk]; exact h), mul_zero]
    · rw [if_neg hk, zero_mul]

theorem ecoord_eq_ecF (j : Fin M) : (ecoord (j : ℕ) : Vec M) = ecF j := by
  simp [ecoord, ecF]

/-- The operator with frame `U`: `U D U⁻¹`. -/
noncomputable def opU (lam : Fin M → ℝ) (U : Orth M) : Vec M →L[ℝ] Vec M :=
  (U : Vec M →L[ℝ] Vec M) * diagOp lam * ((U⁻¹ : Orth M) : Vec M →L[ℝ] Vec M)

theorem opU_apply (lam : Fin M → ℝ) (U : Orth M) (x : Vec M) :
    opU lam U x = U.app (diagOp lam (U⁻¹.app x)) := rfl

theorem opU_symm (lam : Fin M → ℝ) (U : Orth M) (x y : Vec M) :
    inner ℝ (opU lam U x) y = inner ℝ x (opU lam U y) := by
  rw [opU_apply, opU_apply]
  calc inner ℝ (U.app (diagOp lam (U⁻¹.app x))) y
      = inner ℝ (U.app (diagOp lam (U⁻¹.app x))) (U.app (U⁻¹.app y)) := by
        rw [Orth.app_inv_app]
    _ = inner ℝ (diagOp lam (U⁻¹.app x)) (U⁻¹.app y) := Orth.inner_app _ _ _
    _ = inner ℝ (U⁻¹.app x) (diagOp lam (U⁻¹.app y)) := inner_diagOp _ _ _
    _ = inner ℝ (U.app (U⁻¹.app x)) (U.app (diagOp lam (U⁻¹.app y))) :=
        (Orth.inner_app _ _ _).symm
    _ = inner ℝ x (U.app (diagOp lam (U⁻¹.app y))) := by rw [Orth.app_inv_app]

theorem opU_eig (lam : Fin M → ℝ) (U : Orth M) (i : Fin M) :
    opU lam U (U.app (ecF i)) = lam i • U.app (ecF i) := by
  rw [opU_apply, Orth.inv_app_app, diagOp_ecF]
  exact map_smul (U : Vec M →L[ℝ] Vec M) (lam i) (ecF i)

theorem norm_sq_le_inner_opU {lam : Fin M → ℝ} (h : ∀ i, 1 ≤ lam i) (U : Orth M) (z : Vec M) :
    ‖z‖ ^ 2 ≤ inner ℝ z (opU lam U z) := by
  have h1 := norm_sq_le_inner_diagOp h (U⁻¹.app z)
  rw [Orth.norm_app] at h1
  calc ‖z‖ ^ 2 ≤ inner ℝ (U⁻¹.app z) (diagOp lam (U⁻¹.app z)) := h1
    _ = inner ℝ (U.app (U⁻¹.app z)) (U.app (diagOp lam (U⁻¹.app z))) :=
        (Orth.inner_app _ _ _).symm
    _ = inner ℝ z (opU lam U z) := by rw [Orth.app_inv_app]; rfl

theorem norm_opU_le {lam : Fin M → ℝ} {κ : ℝ} (h0 : ∀ i, 0 ≤ lam i) (hκ : ∀ i, lam i ≤ κ)
    (hκ0 : 0 ≤ κ) (U : Orth M) (z : Vec M) : ‖opU lam U z‖ ≤ κ * ‖z‖ := by
  rw [opU_apply, Orth.norm_app]
  have := norm_diagOp_le h0 hκ hκ0 (U⁻¹.app z)
  rwa [Orth.norm_app] at this

/-- Build an instance from a frame and a direction. -/
def PInst.mk (U : Orth M) (γ : Vec M) : PInst M := (U, γ)

@[simp] theorem PInst.mk_frame (U : Orth M) (γ : Vec M) : (PInst.mk U γ).frame = U := rfl

@[simp] theorem PInst.mk_dir (U : Orth M) (γ : Vec M) : (PInst.mk U γ).dir = γ := rfl

/-- The operator of an instance. -/
noncomputable def instA (lam : Fin M → ℝ) (ω : PInst M) : Vec M →L[ℝ] Vec M := opU lam ω.frame

/-- The right-hand side of an instance: the direction normalised to length `B`. -/
noncomputable def instb (B : ℝ) (ω : PInst M) : Vec M := (B / ‖ω.dir‖) • ω.dir

/-- The solution `A⁻¹ b` of an instance. -/
noncomputable def instx (lam : Fin M → ℝ) (B : ℝ) (ω : PInst M) : Vec M :=
  ω.frame.app (diagOp (fun i => (lam i)⁻¹) (ω.frame⁻¹.app (instb B ω)))

theorem instA_instx {lam : Fin M → ℝ} (h : ∀ i, lam i ≠ 0) (B : ℝ) (ω : PInst M) :
    instA lam ω (instx lam B ω) = instb B ω := by
  unfold instA instx
  rw [opU_apply, Orth.inv_app_app, diagOp_inv_cancel h, Orth.app_inv_app]

theorem instA_smul (lam : Fin M → ℝ) (g : Orth M) (ω : PInst M) (x : Vec M) :
    instA lam (g • ω) (g.app x) = g.app (instA lam ω x) := by
  unfold instA
  rw [opU_apply, opU_apply, PInst.smul_frame, mul_inv_rev, Orth.app_mul, Orth.app_mul,
    Orth.inv_app_app]

theorem instb_smul (B : ℝ) (g : Orth M) (ω : PInst M) :
    instb B (g • ω) = g.app (instb B ω) := by
  unfold instb
  rw [PInst.smul_dir, Orth.norm_app]
  exact (map_smul (g : Vec M →L[ℝ] Vec M) _ _).symm

theorem instx_smul (lam : Fin M → ℝ) (B : ℝ) (g : Orth M) (ω : PInst M) :
    instx lam B (g • ω) = g.app (instx lam B ω) := by
  unfold instx
  rw [instb_smul, PInst.smul_frame, mul_inv_rev, Orth.app_mul, Orth.app_mul, Orth.inv_app_app]

theorem norm_instb_le {B : ℝ} (hB : 0 ≤ B) (ω : PInst M) : ‖instb B ω‖ ≤ B := by
  unfold instb
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hB (norm_nonneg _))]
  by_cases h : ‖ω.dir‖ = 0
  · rw [h, mul_zero]; exact hB
  · rw [div_mul_cancel₀ _ h]

theorem measurable_instA (lam : Fin M → ℝ) :
    Measurable fun p : PInst M × Vec M => instA lam p.1 p.2 := by
  have hU : Measurable fun p : PInst M × Vec M => p.1.frame :=
    PInst.measurable_frame.comp measurable_fst
  have h1 : Measurable fun p : PInst M × Vec M => (p.1.frame)⁻¹.app p.2 :=
    Orth.measurable_app.comp (hU.inv.prodMk measurable_snd)
  have h2 : Measurable fun p : PInst M × Vec M => diagOp lam ((p.1.frame)⁻¹.app p.2) :=
    (diagOp lam).continuous.measurable.comp h1
  have := Orth.measurable_app.comp (hU.prodMk h2)
  exact this

theorem measurable_instb (B : ℝ) : Measurable (instb B : PInst M → Vec M) := by
  have hc : Measurable fun ω : PInst M => B / ‖ω.dir‖ :=
    measurable_const.div (measurable_norm.comp PInst.measurable_dir)
  have hv : Measurable fun ω : PInst M => ω.dir := PInst.measurable_dir
  exact hc.smul hv

theorem measurable_instx (lam : Fin M → ℝ) (B : ℝ) :
    Measurable (instx lam B : PInst M → Vec M) := by
  have hU : Measurable fun ω : PInst M => ω.frame := PInst.measurable_frame
  have h1 : Measurable fun ω : PInst M => (ω.frame)⁻¹.app (instb B ω) :=
    Orth.measurable_app.comp (hU.inv.prodMk (measurable_instb B))
  have h2 : Measurable fun ω : PInst M =>
      diagOp (fun i => (lam i)⁻¹) ((ω.frame)⁻¹.app (instb B ω)) :=
    (diagOp _).continuous.measurable.comp h1
  have := Orth.measurable_app.comp (hU.prodMk h2)
  exact this

/-- The operator as a measurable map into the space of operators. -/
theorem measurable_instA_op (lam : Fin M → ℝ) :
    Measurable fun ω : PInst M => instA lam ω := by
  have hc : Continuous fun U : Orth M => opU lam U := by
    unfold opU
    exact (continuous_subtype_val.mul continuous_const).mul
      (continuous_subtype_val.comp continuous_inv)
  exact hc.measurable.comp PInst.measurable_frame

/-- The one-phase instance as an equivariant family. -/
noncomputable def phaseInst (lam : Fin M → ℝ) (B : ℝ) : EqInst M (PInst M) where
  A := instA lam
  b := instb B
  measA := measurable_instA lam
  measb := measurable_instb B
  A_smul := instA_smul lam
  b_smul := instb_smul B


/-! ### Exclusion -/

theorem inner_pow_eig {A : Vec M →L[ℝ] Vec M}
    (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) {u : Vec M} {μ : ℝ} (hu : A u = μ • u)
    (a : ℕ) (v : Vec M) : inner ℝ u ((A ^ a) v) = μ ^ a * inner ℝ u v := by
  induction a generalizing v with
  | zero => simp
  | succ a ih =>
    rw [pow_succ']
    show inner ℝ u (A ((A ^ a) v)) = _
    rw [← hA, hu, real_inner_smul_left, ih, pow_succ]
    ring

/-- Inner products of eigenvectors orthogonal to the coordinate vectors with a member of the
Krylov-type space are a polynomial in the eigenvalue times the inner product with `b`. -/
theorem Ksp_inner {Ω : Type*} [MeasurableSpace Ω] [MulAction (Orth M) Ω] (K : ℕ)
    (I : EqInst M Ω) (r n t : ℕ) (hn : n ≤ r + t) (ω : Ω)
    (hA : ∀ x y, inner ℝ (I.A ω x) y = inner ℝ x (I.A ω y)) {y : Vec M}
    (hy : y ∈ Ksp K I r n ω) :
    ∃ c : ℕ → ℝ, ∀ (μ : ℝ) (u : Vec M), I.A ω u = μ • u →
      (∀ j, j < K → inner ℝ u (ecoord j : Vec M) = 0) →
      inner ℝ u y = (∑ a ∈ Finset.range (t + 1), c a * μ ^ a) * inner ℝ u (I.b ω) := by
  unfold Ksp at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨a, j, hj, rfl⟩ | ⟨a, ha, rfl⟩
    · refine ⟨fun _ => 0, fun μ u hu hperp => ?_⟩
      rw [inner_pow_eig hA hu, hperp j hj]
      simp
    · refine ⟨fun a' => if a' = a then 1 else 0, fun μ u hu hperp => ?_⟩
      rw [inner_pow_eig hA hu]
      congr 1
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range]
      rw [if_pos (by omega)]
  | zero => exact ⟨fun _ => 0, fun μ u _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, h1⟩ := hx
    obtain ⟨c2, h2⟩ := hy
    refine ⟨fun a => c1 a + c2 a, fun μ u hu hperp => ?_⟩
    rw [inner_add_right, h1 μ u hu hperp, h2 μ u hu hperp, ← add_mul, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  | smul k x _ hx =>
    obtain ⟨c1, h1⟩ := hx
    refine ⟨fun a => k * c1 a, fun μ u hu hperp => ?_⟩
    rw [real_inner_smul_right, h1 μ u hu hperp, ← mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring

/-- The deterministic exclusion estimate. -/
theorem exclusion_abstract {t : ℕ} (dd : Fin 2 ⊕ Fin t → ℕ) (hM : 0 < M)
    (hw0 : ∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a))
    (hw1 : ∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i))
    {A : Vec M →L[ℝ] Vec M} (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y))
    {γ xs y : Vec M} {cb : ℝ} (hsol : A xs = cb • γ)
    {w : (Σ x : Fin 2 ⊕ Fin t, Fin (dd x)) → Vec M} (hw : Orthonormal ℝ w)
    (heig : ∀ p, A (w p) = node t p.1 • w p) (c : ℕ → ℝ)
    (hy : ∀ p, inner ℝ (w p) y =
      (∑ a ∈ Finset.range (t + 1), c a * node t p.1 ^ a) * inner ℝ (w p) (cb • γ))
    (hS : ∀ x, (dd x : ℝ) / 2 ≤ ∑ l, inner ℝ (w ⟨x, l⟩) γ ^ 2)
    (hcb : 14400 ≤ cb ^ 2 * (2 * M)) :
    9 ≤ ‖y - xs‖ ^ 2 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hnode : ∀ x, 0 < node t x := fun x => lt_of_lt_of_le one_pos (one_le_node t x)
  set q : Fin 2 ⊕ Fin t → ℝ := fun x =>
    (∑ a ∈ Finset.range (t + 1), c a * node t x ^ a) - 1 / node t x with hq
  have h1 : ∀ p, inner ℝ (w p) (y - xs) = q p.1 * (cb * inner ℝ (w p) γ) := by
    intro p
    have hx : node t p.1 * inner ℝ (w p) xs = cb * inner ℝ (w p) γ := by
      rw [← real_inner_smul_left, ← heig p, hA, hsol, real_inner_smul_right]
    have hx' : inner ℝ (w p) xs = 1 / node t p.1 * (cb * inner ℝ (w p) γ) := by
      rw [← hx]
      field_simp [(hnode p.1).ne']
    rw [inner_sub_right, hy p, real_inner_smul_right, hx', hq]
    ring
  have hB : ∑ p, ‖inner ℝ (w p) (y - xs)‖ ^ 2 ≤ ‖y - xs‖ ^ 2 :=
    Orthonormal.sum_inner_products_le (y - xs) hw (s := Finset.univ)
  have h2 : ∑ p, ‖inner ℝ (w p) (y - xs)‖ ^ 2 =
      ∑ x, (q x ^ 2 * cb ^ 2) * ∑ l, inner ℝ (w ⟨x, l⟩) γ ^ 2 := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.norm_eq_abs, sq_abs, h1]
    ring
  have h3 : ∑ x, (q x ^ 2 * cb ^ 2) * ((dd x : ℝ) / 2) ≤ ‖y - xs‖ ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hS x) (by positivity)) ?_
    rw [← h2]
    exact hB
  have h4 := spectrum_lower_bound t (fun x => (dd x : ℝ) / M)
    (fun a => by rw [le_div_iff₀ hMr]; linarith [hw0 a])
    (fun i => by
      rw [le_div_iff₀ hMr]
      have := hw1 i
      have hpos : (0 : ℝ) < 32 * ((i : ℝ) + 1) ^ 2 := by positivity
      rw [div_le_iff₀ hpos] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      linarith) c
  have h5 : ∑ x, (q x ^ 2 * cb ^ 2) * ((dd x : ℝ) / 2) =
      cb ^ 2 * M / 2 * ∑ x, (dd x : ℝ) / M * q x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp
  have h6 : (0 : ℝ) ≤ cb ^ 2 * M / 2 := by positivity
  have h7 := mul_le_mul_of_nonneg_left h4 h6
  rw [h5] at h3
  nlinarith


/-! ### Eigenvector families orthogonal to the coordinate vectors -/

theorem orthonormal_frame (U : Orth M) : Orthonormal ℝ fun i : Fin M => U.app (ecF i) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [Orth.inner_app, inner_ecF]

/-- The eigenspace of the node `x`. -/
def Efib {t : ℕ} (U : Orth M) (blk : Fin M → Fin 2 ⊕ Fin t) (x : Fin 2 ⊕ Fin t) :
    Submodule ℝ (Vec M) :=
  Submodule.span ℝ (Set.range fun i : {i : Fin M // blk i = x} => U.app (ecF (i : Fin M)))

/-- The span of the first `K` coordinate vectors. -/
def Sk (M K : ℕ) : Submodule ℝ (Vec M) :=
  Submodule.span ℝ (Set.range fun j : Fin K => (ecoord (j : ℕ) : Vec M))

theorem finrank_Efib {t : ℕ} (U : Orth M) (blk : Fin M → Fin 2 ⊕ Fin t) (x : Fin 2 ⊕ Fin t) :
    Module.finrank ℝ (Efib U blk x) = Fintype.card {i : Fin M // blk i = x} := by
  unfold Efib
  exact finrank_span_eq_card
    ((orthonormal_frame U).comp (fun i : {i : Fin M // blk i = x} => (i : Fin M))
      Subtype.val_injective).linearIndependent

theorem finrank_Sk_le (M K : ℕ) : Module.finrank ℝ (Sk M K) ≤ K := by
  have h : Module.finrank ℝ
      (Submodule.span ℝ (Set.range fun j : Fin K => (ecoord (j : ℕ) : Vec M))) ≤
      Fintype.card (Fin K) := finrank_range_le_card _
  exact h.trans_eq (Fintype.card_fin K)

theorem finrank_inf_orth (E S : Submodule ℝ (Vec M)) :
    Module.finrank ℝ E ≤ Module.finrank ℝ ↥(E ⊓ Sᗮ) + Module.finrank ℝ S := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq E Sᗮ
  have h2 := Submodule.finrank_add_finrank_orthogonal S
  have h3 := Submodule.finrank_le (E ⊔ Sᗮ)
  omega

theorem opU_eig_of_mem {t : ℕ} (blk : Fin M → Fin 2 ⊕ Fin t) (U : Orth M) (x : Fin 2 ⊕ Fin t)
    {u : Vec M} (hu : u ∈ Efib U blk x) :
    opU (fun i => node t (blk i)) U u = node t x • u := by
  unfold Efib at hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    rw [opU_eig]
    show node t (blk (i : Fin M)) • _ = _
    rw [i.2]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul c a _ ha => rw [map_smul, ha, smul_comm]

/-- An orthonormal family of eigenvectors, `dd x` of them for the node `x`, all orthogonal to the
first `K` coordinate vectors. -/
theorem exists_eigen_family {t : ℕ} (blk : Fin M → Fin 2 ⊕ Fin t) (dd : Fin 2 ⊕ Fin t → ℕ)
    (K : ℕ) (hdd : ∀ x, dd x + K ≤ Fintype.card {i : Fin M // blk i = x}) (U : Orth M) :
    ∃ w : (Σ x : Fin 2 ⊕ Fin t, Fin (dd x)) → Vec M, Orthonormal ℝ w ∧
      (∀ p, opU (fun i => node t (blk i)) U (w p) = node t p.1 • w p) ∧
      (∀ p (j : ℕ), j < K → inner ℝ (w p) (ecoord j : Vec M) = 0) := by
  classical
  let V : Fin 2 ⊕ Fin t → Submodule ℝ (Vec M) := fun x => Efib U blk x ⊓ (Sk M K)ᗮ
  have hfr : ∀ x, dd x ≤ Module.finrank ℝ (V x) := by
    intro x
    have h1 := finrank_inf_orth (Efib U blk x) (Sk M K)
    have h2 := finrank_Efib U blk x
    have h3 := finrank_Sk_le M K
    have h4 := hdd x
    show dd x ≤ Module.finrank ℝ ↥(Efib U blk x ⊓ (Sk M K)ᗮ)
    omega
  let bs : ∀ x, OrthonormalBasis (Fin (Module.finrank ℝ (V x))) ℝ (V x) :=
    fun x => stdOrthonormalBasis ℝ (V x)
  let w : (Σ x : Fin 2 ⊕ Fin t, Fin (dd x)) → Vec M :=
    fun p => ((bs p.1 (Fin.castLE (hfr p.1) p.2) : V p.1) : Vec M)
  have hmem : ∀ p, w p ∈ V p.1 := fun p => (bs p.1 (Fin.castLE (hfr p.1) p.2)).2
  have heig : ∀ p, opU (fun i => node t (blk i)) U (w p) = node t p.1 • w p := by
    intro p
    have hm : w p ∈ Efib U blk p.1 ⊓ (Sk M K)ᗮ := hmem p
    exact opU_eig_of_mem blk U p.1 (Submodule.mem_inf.1 hm).1
  refine ⟨w, ⟨fun p => ?_, fun p q hpq => ?_⟩, heig, fun p j hj => ?_⟩
  · exact (bs p.1).orthonormal.1 (Fin.castLE (hfr p.1) p.2)
  · obtain ⟨x, l⟩ := p
    obtain ⟨x', l'⟩ := q
    by_cases hx : x = x'
    · subst hx
      have hl : l ≠ l' := fun h => hpq (by rw [h])
      have hne : Fin.castLE (hfr x) l ≠ Fin.castLE (hfr x) l' :=
        fun h => hl (Fin.castLE_injective _ h)
      exact (bs x).orthonormal.2 hne
    · have h1 := heig ⟨x, l⟩
      have h2 := heig ⟨x', l'⟩
      have hsym := opU_symm (fun i => node t (blk i)) U (w ⟨x, l⟩) (w ⟨x', l'⟩)
      rw [h1, h2, real_inner_smul_left, real_inner_smul_right] at hsym
      have hne : node t x ≠ node t x' := fun h => hx (node_injective t h)
      have h0 : (node t x - node t x') * inner ℝ (w ⟨x, l⟩) (w ⟨x', l'⟩) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (sub_eq_zero.1 h) hne
      · exact h
  · have hm : w p ∈ Efib U blk p.1 ⊓ (Sk M K)ᗮ := hmem p
    have h2 := (Submodule.mem_inf.1 hm).2
    rw [Submodule.mem_orthogonal'] at h2
    exact h2 _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)

/-! ### The probability of approaching the solution -/

/-- For a fixed frame, the Gaussian direction rarely allows a member of the Krylov-type space to
be within distance `3` of the solution. -/
theorem gauss_bad {t : ℕ} (blk : Fin M → Fin 2 ⊕ Fin t) (dd : Fin 2 ⊕ Fin t → ℕ) {K : ℕ}
    (hM : 0 < M) (hdd : ∀ x, dd x + K ≤ Fintype.card {i : Fin M // blk i = x})
    (hw0 : ∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a))
    (hw1 : ∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i))
    {r n : ℕ} (hn : n ≤ r + t) (U : Orth M) (yh : PInst M → Vec M)
    (hyh : ∀ ω, yh ω ∈ Ksp K (phaseInst (fun i => node t (blk i)) 120) r n ω) :
    stdGaussian (Vec M)
        {γ | ‖yh (PInst.mk U γ) - instx (fun i => node t (blk i)) 120 (PInst.mk U γ)‖ < 3} ≤
      ENNReal.ofReal (Real.exp (-(M : ℝ) / 8)) +
        ∑ x, ENNReal.ofReal (Real.exp (-(dd x : ℝ) / 16)) := by
  obtain ⟨w, hw, heig, hperp⟩ := exists_eigen_family blk dd K hdd U
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hsub : {γ | ‖yh (PInst.mk U γ) -
        instx (fun i => node t (blk i)) 120 (PInst.mk U γ)‖ < 3} ⊆
      {γ : Vec M | 2 * (M : ℝ) < ‖γ‖ ^ 2} ∪
        ⋃ x, {γ : Vec M | ∑ l, inner ℝ (w ⟨x, l⟩) γ ^ 2 ≤ (dd x : ℝ) / 2} := by
    intro γ hγ
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨h0, hx⟩ := hnot
    have h0' : ‖γ‖ ^ 2 ≤ 2 * (M : ℝ) := not_lt.1 h0
    have hx' : ∀ x, (dd x : ℝ) / 2 < ∑ l, inner ℝ (w ⟨x, l⟩) γ ^ 2 := by
      intro x
      by_contra hc
      exact hx (Set.mem_iUnion.2 ⟨x, not_lt.1 hc⟩)
    have hγ0 : γ ≠ 0 := by
      rintro rfl
      have h1 := hx' (Sum.inl 0)
      have h2 := hw0 0
      simp only [inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero] at h1
      linarith [div_pos hMr (by norm_num : (0 : ℝ) < 16)]
    have hsymm := opU_symm (fun i => node t (blk i)) U
    obtain ⟨c, hc⟩ := Ksp_inner K (phaseInst (fun i => node t (blk i)) 120) r n t hn
      (PInst.mk U γ) hsymm (hyh (PInst.mk U γ))
    have hnz : ∀ i : Fin M, node t (blk i) ≠ 0 :=
      fun i => (lt_of_lt_of_le one_pos (one_le_node t (blk i))).ne'
    have hcb : (14400 : ℝ) ≤ (120 / ‖γ‖) ^ 2 * (2 * M) := by
      have hpos : 0 < ‖γ‖ ^ 2 := by positivity
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
      nlinarith
    have key := exclusion_abstract dd hM hw0 hw1 hsymm
      (γ := γ) (xs := instx (fun i => node t (blk i)) 120 (PInst.mk U γ))
      (y := yh (PInst.mk U γ)) (cb := 120 / ‖γ‖)
      (instA_instx hnz 120 (PInst.mk U γ)) hw heig c
      (fun p => hc _ _ (heig p) (hperp p)) (fun x => (hx' x).le) hcb
    have h3 : ‖yh (PInst.mk U γ) - instx (fun i => node t (blk i)) 120 (PInst.mk U γ)‖ < 3 := hγ
    nlinarith [norm_nonneg (yh (PInst.mk U γ) - instx (fun i => node t (blk i)) 120 (PInst.mk U γ))]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (stdGaussian_norm_upper_tail M)
      ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))))
  exact stdGaussian_orthonormal_lower_tail (fun l => w ⟨x, l⟩)
    (hw.comp (Sigma.mk x) sigma_mk_injective)

/-- **The single-phase bound.** A matrix-vector algorithm that learns `b` at step `r` is, at step
`n ≤ r + t`, within distance `3` of the solution only with small probability. -/
theorem single_phase {t : ℕ} (blk : Fin M → Fin 2 ⊕ Fin t) (dd : Fin 2 ⊕ Fin t → ℕ) {K : ℕ}
    (hM : 0 < M) (hKM : K ≤ M)
    (hdd : ∀ x, dd x + K ≤ Fintype.card {i : Fin M // blk i = x})
    (hw0 : ∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a))
    (hw1 : ∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i))
    (𝒜 : MVAlg M) (r n : ℕ) (hn : n ≤ r + t) (hK : 3 * n + 2 ≤ K) :
    phaseLaw M {ω | ‖𝒜.pt r (instA (fun i => node t (blk i)) ω) (instb 120 ω) n -
        instx (fun i => node t (blk i)) 120 ω‖ < 3} ≤
      ENNReal.ofReal (Real.exp (-(M : ℝ) / 8)) +
        ∑ x, ENNReal.ofReal (Real.exp (-(dd x : ℝ) / 16)) := by
  obtain ⟨Λ, W, yh, hΛ, hlaw, hΛW, hpt, hyh⟩ :=
    lift_main 𝒜 K (phaseInst (fun i => node t (blk i)) 120) r phaseLaw_map_smul hKM n
      (by rw [ksz_eq]; omega)
  have hSm : MeasurableSet {ω : PInst M |
      ‖𝒜.pt r (instA (fun i => node t (blk i)) ω) (instb 120 ω) n -
        instx (fun i => node t (blk i)) 120 ω‖ < 3} :=
    measurableSet_lt (measurable_norm.comp
      ((measurable_run_pt 𝒜 (phaseInst (fun i => node t (blk i)) 120) r n).sub
        (measurable_instx _ 120))) measurable_const
  have h1 : phaseLaw M {ω : PInst M |
      ‖𝒜.pt r (instA (fun i => node t (blk i)) ω) (instb 120 ω) n -
        instx (fun i => node t (blk i)) 120 ω‖ < 3} =
      phaseLaw M (Λ ⁻¹' {ω : PInst M |
        ‖𝒜.pt r (instA (fun i => node t (blk i)) ω) (instb 120 ω) n -
          instx (fun i => node t (blk i)) 120 ω‖ < 3}) := by
    have := hlaw (Set.indicator {ω : PInst M |
      ‖𝒜.pt r (instA (fun i => node t (blk i)) ω) (instb 120 ω) n -
        instx (fun i => node t (blk i)) 120 ω‖ < 3} 1) (measurable_one.indicator hSm)
    rw [lintegral_indicator_one hSm] at this
    rw [← this, ← lintegral_indicator_one (hΛ hSm)]
    rfl
  have h2 : Λ ⁻¹' {ω : PInst M |
      ‖𝒜.pt r (instA (fun i => node t (blk i)) ω) (instb 120 ω) n -
        instx (fun i => node t (blk i)) 120 ω‖ < 3} =
      {ω | ‖yh ω - instx (fun i => node t (blk i)) 120 ω‖ < 3} := by
    ext ω
    have e1 : 𝒜.pt r (instA (fun i => node t (blk i)) (Λ ω)) (instb 120 (Λ ω)) n =
        (W ω)⁻¹.app (yh ω) := hpt ω
    have e2 : instx (fun i => node t (blk i)) 120 (Λ ω) =
        (W ω)⁻¹.app (instx (fun i => node t (blk i)) 120 ω) := by
      rw [hΛW ω, instx_smul]
    have e3 : (W ω)⁻¹.app (yh ω) - (W ω)⁻¹.app (instx (fun i => node t (blk i)) 120 ω) =
        (W ω)⁻¹.app (yh ω - instx (fun i => node t (blk i)) 120 ω) :=
      (map_sub (((W ω)⁻¹ : Orth M) : Vec M →L[ℝ] Vec M) _ _).symm
    show ‖𝒜.pt r (instA (fun i => node t (blk i)) (Λ ω)) (instb 120 (Λ ω)) n -
        instx (fun i => node t (blk i)) 120 (Λ ω)‖ < 3 ↔ _
    rw [e1, e2, e3, Orth.norm_app]
    rfl
  have hS'm : MeasurableSet {ω : PInst M |
      ‖yh ω - instx (fun i => node t (blk i)) 120 ω‖ < 3} := h2 ▸ hΛ hSm
  rw [h1, h2]
  have h3 : phaseLaw M {ω : PInst M | ‖yh ω - instx (fun i => node t (blk i)) 120 ω‖ < 3} =
      ∫⁻ U, stdGaussian (Vec M) (Prod.mk U ⁻¹' {ω : PInst M |
        ‖yh ω - instx (fun i => node t (blk i)) 120 ω‖ < 3}) ∂haarO M :=
    Measure.prod_apply hS'm
  rw [h3]
  calc ∫⁻ U, stdGaussian (Vec M) (Prod.mk U ⁻¹' {ω : PInst M |
        ‖yh ω - instx (fun i => node t (blk i)) 120 ω‖ < 3}) ∂haarO M
      ≤ ∫⁻ _U, (ENNReal.ofReal (Real.exp (-(M : ℝ) / 8)) +
          ∑ x, ENNReal.ofReal (Real.exp (-(dd x : ℝ) / 16))) ∂haarO M :=
        lintegral_mono fun U => gauss_bad blk dd hM hdd hw0 hw1 hn U yh hyh
    _ = ENNReal.ofReal (Real.exp (-(M : ℝ) / 8)) +
          ∑ x, ENNReal.ofReal (Real.exp (-(dd x : ℝ) / 16)) := by
        rw [lintegral_const, measure_univ, mul_one]

end HOTrap.DIC

/-!
# The delayed-information chain: definitions and block calculus

`N` phases live on disjoint coordinate blocks of size `M` of `ℝ^d`.  Phase `s` carries a quadratic
with operator `A_s`, a forcing along `b_s` which is switched on by the gate of the previous phase
(centred at `c_{s-1}`), and the constant `4 L N` makes the function nonnegative.
-/

namespace HOTrap.DIC

open scoped Topology

variable {N M d : ℕ}

/-- Phase data: the operator `A`, the right-hand side `b`, the centre `c` of the outgoing gate and
the switch `σ` of the outgoing gate. -/
abbrev PD (M : ℕ) : Type := (Vec M →L[ℝ] Vec M) × Vec M × Vec M × ℝ

/-- The coordinate of entry `i` of block `s`. -/
def bidx (h : N * M ≤ d) (s : Fin N) (i : Fin M) : Fin d :=
  Fin.castLE h (finProdFinEquiv (s, i))

theorem bidx_inj (h : N * M ≤ d) {s s' : Fin N} {i i' : Fin M}
    (e : bidx h s i = bidx h s' i') : s = s' ∧ i = i' := by
  exact Prod.mk.inj (finProdFinEquiv.injective (Fin.castLE_injective h e))

/-- The projection of `ℝ^d` to block `s`. -/
noncomputable def bproj (h : N * M ≤ d) (s : Fin N) : EuclideanSpace ℝ (Fin d) →L[ℝ] Vec M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => x (bidx h s i)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }

theorem bproj_apply (h : N * M ≤ d) (s : Fin N) (x : EuclideanSpace ℝ (Fin d)) (i : Fin M) :
    bproj h s x i = x (bidx h s i) := rfl

/-- The embedding of block `s` into `ℝ^d` (the adjoint of the projection). -/
noncomputable def binj (h : N * M ≤ d) (s : Fin N) : Vec M →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.adjoint (bproj h s)

theorem inner_binj_left (h : N * M ≤ d) (s : Fin N) (z : Vec M) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (binj h s z) x = inner ℝ z (bproj h s x) := by
  exact ContinuousLinearMap.adjoint_inner_left (bproj h s) x z

theorem inner_binj_right (h : N * M ≤ d) (s : Fin N) (z : Vec M) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ x (binj h s z) = inner ℝ (bproj h s x) z := by
  exact ContinuousLinearMap.adjoint_inner_right (bproj h s) x z

/-- The coordinates of an embedded block vector. -/
theorem c0_binj_apply (h : N * M ≤ d) (s : Fin N) (z : Vec M) (j : Fin d) :
    binj h s z j = ∑ i, if bidx h s i = j then z i else 0 := by
  have h1 : binj h s z j = inner ℝ (EuclideanSpace.single j (1 : ℝ)) (binj h s z) := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [h1, inner_binj_right, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bproj_apply, PiLp.single_apply]
  split_ifs <;> simp

theorem bproj_binj (h : N * M ≤ d) (s s' : Fin N) (z : Vec M) :
    bproj h s' (binj h s z) = if s' = s then z else 0 := by
  ext i'
  rw [bproj_apply, c0_binj_apply]
  split_ifs with hs
  · subst hs
    rw [Finset.sum_eq_single i']
    · rw [if_pos rfl]
    · intro i _ hne
      exact if_neg fun e => hne (bidx_inj h e).2
    · intro hni
      exact absurd (Finset.mem_univ i') hni
  · rw [PiLp.zero_apply]
    exact Finset.sum_eq_zero fun i _ => if_neg fun e => hs (bidx_inj h e).1.symm

theorem norm_binj (h : N * M ≤ d) (s : Fin N) (z : Vec M) : ‖binj h s z‖ = ‖z‖ := by
  have h1 : ‖binj h s z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_binj_left, bproj_binj, if_pos rfl,
      real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

theorem norm_bproj_le (h : N * M ≤ d) (s : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    ‖bproj h s x‖ ≤ ‖x‖ := by
  have h1 : ‖bproj h s x‖ ^ 2 ≤ ‖bproj h s x‖ * ‖x‖ := by
    calc ‖bproj h s x‖ ^ 2 = inner ℝ (binj h s (bproj h s x)) x := by
          rw [inner_binj_left, real_inner_self_eq_norm_sq]
      _ ≤ ‖binj h s (bproj h s x)‖ * ‖x‖ := real_inner_le_norm _ _
      _ = ‖bproj h s x‖ * ‖x‖ := by rw [norm_binj]
  rcases (norm_nonneg (bproj h s x)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg x
  · rw [sq] at h1
    exact le_of_mul_le_mul_left h1 h0

/-- Distinct (block, entry) pairs have distinct coordinates. -/
theorem c0_bidx_pair_inj (h : N * M ≤ d) :
    Function.Injective fun p : Fin N × Fin M => bidx h p.1 p.2 := by
  rintro ⟨s, i⟩ ⟨s', i'⟩ e
  exact Prod.ext (bidx_inj h e).1 (bidx_inj h e).2

theorem sum_norm_bproj_sq_le (h : N * M ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ s, ‖bproj h s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  calc ∑ s, ‖bproj h s x‖ ^ 2 = ∑ s, ∑ i, x (bidx h s i) ^ 2 :=
        Finset.sum_congr rfl fun s _ => EuclideanSpace.real_norm_sq_eq _
    _ = ∑ p : Fin N × Fin M, x (bidx h p.1 p.2) ^ 2 :=
        (Fintype.sum_prod_type' fun s i => x (bidx h s i) ^ 2).symm
    _ = ∑ j ∈ Finset.univ.image (fun p : Fin N × Fin M => bidx h p.1 p.2), x j ^ 2 :=
        (Finset.sum_image (f := fun j => x j ^ 2) (c0_bidx_pair_inj h).injOn).symm
    _ ≤ ∑ j, x j ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
    _ = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm

/-- The previous phase (phase `0` is its own predecessor; it is never used for `s = 0`). -/
def predF (s : Fin N) : Fin N := ⟨(s : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.2⟩

theorem predF_val (s : Fin N) : ((predF s : Fin N) : ℕ) = (s : ℕ) - 1 := rfl

/-- The constant part of the incoming switch: `1` for the first phase, `0` otherwise. -/
noncomputable def inTh (s : Fin N) : ℝ := if (s : ℕ) = 0 then 1 else 0

/-- The gate part of the incoming switch: the outgoing switch of the previous phase. -/
noncomputable def inSig (dat : Fin N → PD M) (s : Fin N) : ℝ :=
  if (s : ℕ) = 0 then 0 else (dat (predF s)).2.2.2

/-- The centre of the incoming gate: the centre of the previous phase. -/
noncomputable def inCen (dat : Fin N → PD M) (s : Fin N) : Vec M :=
  if (s : ℕ) = 0 then 0 else (dat (predF s)).2.2.1

/-- The projection to the previous block (zero for the first phase). -/
noncomputable def bprev (h : N * M ≤ d) (s : Fin N) : EuclideanSpace ℝ (Fin d) →L[ℝ] Vec M :=
  if (s : ℕ) = 0 then 0 else bproj h (predF s)

/-- The projection to the pair (previous block, own block). -/
noncomputable def bpair (h : N * M ≤ d) (s : Fin N) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] Vec M × Vec M :=
  (bprev h s).prod (bproj h s)

theorem bpair_apply (h : N * M ≤ d) (s : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    bpair h s x = (bprev h s x, bproj h s x) := rfl

theorem bprev_binj (h : N * M ≤ d) (s s' : Fin N) (z : Vec M) :
    bprev h s' (binj h s z) = if (s' : ℕ) = (s : ℕ) + 1 then z else 0 := by
  unfold bprev
  by_cases h0 : (s' : ℕ) = 0
  · rw [if_pos h0, if_neg (by omega)]
    rfl
  · rw [if_neg h0, bproj_binj]
    by_cases h1 : (s' : ℕ) = (s : ℕ) + 1
    · rw [if_pos h1, if_pos]
      exact Fin.ext (by rw [predF_val]; omega)
    · rw [if_neg h1, if_neg]
      intro e
      apply h1
      rw [← e, predF_val]
      omega

theorem norm_bprev_le (h : N * M ≤ d) (s : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    ‖bprev h s x‖ ≤ ‖x‖ := by
  unfold bprev
  split_ifs
  · simp
  · exact norm_bproj_le h _ x

theorem norm_bpair_le (h : N * M ≤ d) (s : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    ‖bpair h s x‖ ≤ ‖x‖ := by
  rw [bpair_apply, Prod.norm_mk]
  exact max_le (norm_bprev_le h s x) (norm_bproj_le h s x)

/-- The projections to the previous blocks also have square-summable norms. -/
theorem c0_sum_norm_bprev_sq_le (h : N * M ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ s, ‖bprev h s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 : ∀ s : Fin N, ‖bprev h s x‖ ^ 2 =
      if (s : ℕ) ≠ 0 then ‖bproj h (predF s) x‖ ^ 2 else 0 := by
    intro s
    unfold bprev
    by_cases h0 : (s : ℕ) = 0
    · simp [h0]
    · simp [h0]
  have hinj : Set.InjOn (predF : Fin N → Fin N)
      ↑(Finset.univ.filter fun s : Fin N => (s : ℕ) ≠ 0) := by
    intro a ha b hb e
    have ha' : (a : ℕ) ≠ 0 := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
    have hb' : (b : ℕ) ≠ 0 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
    have e' : ((predF a : Fin N) : ℕ) = ((predF b : Fin N) : ℕ) := by rw [e]
    rw [predF_val, predF_val] at e'
    exact Fin.ext (by omega)
  calc ∑ s, ‖bprev h s x‖ ^ 2
      = ∑ s : Fin N, if (s : ℕ) ≠ 0 then ‖bproj h (predF s) x‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun s _ => h1 s
    _ = ∑ s ∈ Finset.univ.filter (fun s : Fin N => (s : ℕ) ≠ 0), ‖bproj h (predF s) x‖ ^ 2 :=
        (Finset.sum_filter _ _).symm
    _ = ∑ t ∈ (Finset.univ.filter (fun s : Fin N => (s : ℕ) ≠ 0)).image predF,
          ‖bproj h t x‖ ^ 2 :=
        (Finset.sum_image (f := fun t => ‖bproj h t x‖ ^ 2) hinj).symm
    _ ≤ ∑ t, ‖bproj h t x‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun t => sq_nonneg _
    _ ≤ ‖x‖ ^ 2 := sum_norm_bproj_sq_le h x

theorem sum_norm_bpair_sq_le (h : N * M ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ s, ‖bpair h s x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
  have h1 : ∀ s : Fin N, ‖bpair h s x‖ ^ 2 ≤ ‖bprev h s x‖ ^ 2 + ‖bproj h s x‖ ^ 2 := by
    intro s
    rw [bpair_apply, Prod.norm_mk]
    rcases max_cases ‖bprev h s x‖ ‖bproj h s x‖ with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [e]
      exact le_add_of_nonneg_left (sq_nonneg _)
  calc ∑ s, ‖bpair h s x‖ ^ 2 ≤ ∑ s, (‖bprev h s x‖ ^ 2 + ‖bproj h s x‖ ^ 2) :=
        Finset.sum_le_sum fun s _ => h1 s
    _ = ∑ s, ‖bprev h s x‖ ^ 2 + ∑ s, ‖bproj h s x‖ ^ 2 := Finset.sum_add_distrib
    _ ≤ 2 * ‖x‖ ^ 2 := by
        linarith [c0_sum_norm_bprev_sq_le h x, sum_norm_bproj_sq_le h x]

/-- **The chain.** -/
noncomputable def chain (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / 2 * ‖x‖ ^ 2 +
    ∑ s, (1 / 2 * inner ℝ (bproj h s x) ((dat s).1 (bproj h s x) - bproj h s x) -
      linkFn (inTh s) (inSig dat s) L (inCen dat s) (dat s).2.1 (bpair h s x)) +
    4 * L * N

theorem chain_contDiff (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chain h L dat) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin d) => 1 / 2 * ‖x‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have h2 : ∀ s : Fin N, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin d) =>
        1 / 2 * inner ℝ (bproj h s x) ((dat s).1 (bproj h s x) - bproj h s x) -
          linkFn (inTh s) (inSig dat s) L (inCen dat s) (dat s).2.1 (bpair h s x)) := by
    intro s
    have hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin d) => bproj h s x) := (bproj h s).contDiff
    have hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : EuclideanSpace ℝ (Fin d) => (dat s).1 (bproj h s x)) :=
      (dat s).1.contDiff.comp hp
    exact (contDiff_const.mul (hp.inner ℝ (hq.sub hp))).sub
      ((linkFn_contDiff _ _ _ _ _).comp (bpair h s).contDiff)
  exact (h1.add (ContDiff.sum fun s _ => h2 s)).add contDiff_const

/-- The derivative of the quadratic part of one phase. -/
theorem c0_quad_hasFDerivAt (h : N * M ≤ d) (s : Fin N) (A : Vec M →L[ℝ] Vec M)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) =>
        1 / 2 * inner ℝ (bproj h s y) (A (bproj h s y) - bproj h s y))
      ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (bproj h s x, A (bproj h s x) - bproj h s x)).comp
        ((bproj h s).prod (A.comp (bproj h s) - bproj h s))) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => A (bproj h s y) - bproj h s y)
      (A.comp (bproj h s) - bproj h s) x :=
    (A.comp (bproj h s)).hasFDerivAt.fun_sub (bproj h s).hasFDerivAt
  exact ((bproj h s).hasFDerivAt.inner ℝ h1).const_mul (1 / 2)

/-- The derivative of the chain as a continuous linear functional. -/
theorem c0_chain_hasFDerivAt (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (chain h L dat)
      (innerSL ℝ x + ∑ s : Fin N,
        ((1 / 2 : ℝ) •
            (fderivInnerCLM ℝ (bproj h s x, (dat s).1 (bproj h s x) - bproj h s x)).comp
              ((bproj h s).prod ((dat s).1.comp (bproj h s) - bproj h s)) -
          ((forcing L (dat s).2.1 (bpair h s x).2 *
                (inSig dat s * (2 * deriv cut (‖(bpair h s x).1 - inCen dat s‖ ^ 2)))) •
              (innerSL ℝ ((bpair h s x).1 - inCen dat s)).comp
                (ContinuousLinearMap.fst ℝ (Vec M) (Vec M)) +
            ((inTh s + inSig dat s * gate (inCen dat s) (bpair h s x).1) *
                deriv (clip L) (inner ℝ (dat s).2.1 (bpair h s x).2)) •
              (innerSL ℝ (dat s).2.1).comp (ContinuousLinearMap.snd ℝ (Vec M) (Vec M))).comp
            (bpair h s))) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => 1 / 2 * ‖y‖ ^ 2)
      (innerSL ℝ x) x := by
    have h0 := ((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)
    refine h0.congr_fderiv ?_
    ext v
    simp
  exact (h1.fun_add (HasFDerivAt.fun_sum fun s _ =>
    (c0_quad_hasFDerivAt h s (dat s).1 x).fun_sub
      ((linkFn_hasFDerivAt (inTh s) (inSig dat s) L (inCen dat s) (dat s).2.1
        (bpair h s x)).comp x (bpair h s).hasFDerivAt))).add_const (4 * L * N)

/-- The derivative of the chain. -/
theorem chain_fderiv_apply (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M)
    (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (chain h L dat) x v = inner ℝ x v + ∑ s,
      (1 / 2 * (inner ℝ (bproj h s v) ((dat s).1 (bproj h s x) - bproj h s x) +
          inner ℝ (bproj h s x) ((dat s).1 (bproj h s v) - bproj h s v)) -
        (forcing L (dat s).2.1 (bproj h s x) *
            (inSig dat s * (2 * deriv cut (‖bprev h s x - inCen dat s‖ ^ 2))) *
            inner ℝ (bprev h s x - inCen dat s) (bprev h s v) +
          (inTh s + inSig dat s * gate (inCen dat s) (bprev h s x)) *
            deriv (clip L) (inner ℝ (dat s).2.1 (bproj h s x)) *
            inner ℝ (dat s).2.1 (bproj h s v))) := by
  rw [(c0_chain_hasFDerivAt h L dat x).fderiv]
  simp only [add_apply, sum_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, innerSL_apply_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', bpair_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- The gradient pairs with a vector as the derivative. -/
theorem inner_gradient_chain (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M)
    (x v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gradient (chain h L dat) x) v = fderiv ℝ (chain h L dat) x v := by
  exact inner_gradient_left

/-- Admissible phase data: `A` symmetric with spectrum in `[1, κ]`, `‖b‖ ≤ B`, the centre solves
`A c = b`, and the outgoing gate is switched on. -/
def Adm (κ B : ℝ) (q : PD M) : Prop :=
  (∀ x y, inner ℝ (q.1 x) y = inner ℝ x (q.1 y)) ∧ (∀ z, ‖z‖ ^ 2 ≤ inner ℝ z (q.1 z)) ∧
    (∀ z, ‖q.1 z‖ ≤ κ * ‖z‖) ∧ ‖q.2.1‖ ≤ B ∧ q.1 q.2.2.1 = q.2.1 ∧ q.2.2.2 = 1

end HOTrap.DIC

/-!
# The chain: lower bound, initial value and Hölder classes
-/

namespace HOTrap.DIC

variable {N M d : ℕ}

/-! ### The switch factor and the size of one link -/

/-- The constant part of the incoming switch is `0` or `1`. -/
theorem c1_abs_inTh_le (s : Fin N) : |inTh s| ≤ 1 := by
  unfold inTh
  split_ifs
  · rw [abs_one]
  · rw [abs_zero]
    exact zero_le_one

/-- For admissible data the gate part of the incoming switch is `0` or `1`. -/
theorem c1_abs_inSig_le {κ B : ℝ} {dat : Fin N → PD M} (hadm : ∀ s, Adm κ B (dat s))
    (s : Fin N) : |inSig dat s| ≤ 1 := by
  unfold inSig
  split_ifs
  · rw [abs_zero]
    exact zero_le_one
  · rw [(hadm (predF s)).2.2.2.2.2, abs_one]

/-- The switch factor `ϑ + σ g` is nonnegative when `0 ≤ g`. -/
theorem c1_switch_nonneg {κ B : ℝ} {dat : Fin N → PD M} (hadm : ∀ s, Adm κ B (dat s))
    (s : Fin N) {g : ℝ} (hg : 0 ≤ g) : 0 ≤ inTh s + inSig dat s * g := by
  unfold inTh inSig
  split_ifs
  · rw [zero_mul, add_zero]
    exact zero_le_one
  · rw [(hadm (predF s)).2.2.2.2.2, one_mul, zero_add]
    exact hg

/-- The switch factor `ϑ + σ g` is at most one when `g ≤ 1`. -/
theorem c1_switch_le_one {κ B : ℝ} {dat : Fin N → PD M} (hadm : ∀ s, Adm κ B (dat s))
    (s : Fin N) {g : ℝ} (hg : g ≤ 1) : inTh s + inSig dat s * g ≤ 1 := by
  unfold inTh inSig
  split_ifs
  · rw [zero_mul, add_zero]
  · rw [(hadm (predF s)).2.2.2.2.2, one_mul, zero_add]
    exact hg

/-- Every link of the chain is nonnegative. -/
theorem c1_link_nonneg {L : ℝ} (hL : 0 < L) {κ B : ℝ} {dat : Fin N → PD M}
    (hadm : ∀ s, Adm κ B (dat s)) (s : Fin N) (p : Vec M × Vec M) :
    0 ≤ linkFn (inTh s) (inSig dat s) L (inCen dat s) (dat s).2.1 p := by
  unfold linkFn
  exact mul_nonneg (c1_switch_nonneg hadm s (gate_nonneg _ _)) (forcing_nonneg hL _ _)

/-- Every link of the chain is at most `4 L`. -/
theorem c1_link_le {L : ℝ} (hL : 0 < L) {κ B : ℝ} {dat : Fin N → PD M}
    (hadm : ∀ s, Adm κ B (dat s)) (s : Fin N) (p : Vec M × Vec M) :
    linkFn (inTh s) (inSig dat s) L (inCen dat s) (dat s).2.1 p ≤ 4 * L := by
  unfold linkFn
  calc (inTh s + inSig dat s * gate (inCen dat s) p.1) * forcing L (dat s).2.1 p.2
      ≤ 1 * (4 * L) :=
        mul_le_mul (c1_switch_le_one hadm s (gate_le_one _ _)) (forcing_le hL _ _)
          (forcing_nonneg hL _ _) zero_le_one
    _ = 4 * L := one_mul _

/-- The chain dominates `½‖x‖²`. -/
theorem chain_ge (h : N * M ≤ d) {L : ℝ} (hL : 0 < L) {κ B : ℝ} {dat : Fin N → PD M}
    (hadm : ∀ s, Adm κ B (dat s)) (x : EuclideanSpace ℝ (Fin d)) :
    1 / 2 * ‖x‖ ^ 2 ≤ chain h L dat x := by
  have hsum : ∑ _s : Fin N, (-(4 * L)) ≤
      ∑ s, (1 / 2 * inner ℝ (bproj h s x) ((dat s).1 (bproj h s x) - bproj h s x) -
        linkFn (inTh s) (inSig dat s) L (inCen dat s) (dat s).2.1 (bpair h s x)) := by
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 := (hadm s).2.1 (bproj h s x)
    have h2 := c1_link_le hL hadm s (bpair h s x)
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold chain
  linarith

/-- The value at the origin is at most the shift `4 L N`. -/
theorem chain_zero_le (h : N * M ≤ d) {L : ℝ} (hL : 0 < L) {κ B : ℝ} {dat : Fin N → PD M}
    (hadm : ∀ s, Adm κ B (dat s)) : chain h L dat 0 ≤ 4 * L * N := by
  have hsum : ∑ s, (1 / 2 * inner ℝ (bproj h s (0 : EuclideanSpace ℝ (Fin d)))
        ((dat s).1 (bproj h s 0) - bproj h s 0) -
      linkFn (inTh s) (inSig dat s) L (inCen dat s) (dat s).2.1 (bpair h s 0)) ≤ 0 := by
    refine Finset.sum_nonpos fun s _ => ?_
    have h2 := c1_link_nonneg hL hadm s (bpair h s 0)
    have h3 : inner ℝ (bproj h s (0 : EuclideanSpace ℝ (Fin d)))
        ((dat s).1 (bproj h s 0) - bproj h s 0) = 0 := by
      rw [map_zero, inner_zero_left]
    rw [h3]
    linarith
  unfold chain
  rw [norm_zero]
  linarith

/-! ### The decomposition `chain = quadratic form − links + constant` -/

/-- The real inner product as an honest continuous bilinear map. -/
noncomputable def c1_inner (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ :=
  innerSL ℝ

theorem c1_inner_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    c1_inner E x y = inner ℝ x y :=
  rfl

/-- The bilinear form of the quadratic part of the chain. -/
noncomputable def c1_Bil (h : N * M ≤ d) (dat : Fin N → PD M) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • c1_inner (EuclideanSpace ℝ (Fin d)) +
    (1 / 2 : ℝ) • ∑ s, (c1_inner (Vec M)).bilinearComp (bproj h s)
      (((dat s).1 - 1).comp (bproj h s))

theorem c1_Bil_apply (h : N * M ≤ d) (dat : Fin N → PD M) (x y : EuclideanSpace ℝ (Fin d)) :
    c1_Bil h dat x y = 1 / 2 * inner ℝ x y +
      1 / 2 * ∑ s, inner ℝ (bproj h s x) ((dat s).1 (bproj h s y) - bproj h s y) := by
  simp only [c1_Bil, add_apply, smul_apply, sum_apply, ContinuousLinearMap.bilinearComp_apply,
    c1_inner_apply, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, smul_eq_mul]

/-- The link part of the chain. -/
noncomputable def c1_S (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ s, linkFn (inTh s) (inSig dat s) L (inCen dat s) (dat s).2.1 (bpair h s x)

/-- The chain is the quadratic form minus the link part, plus the shift `4 L N`. -/
theorem c1_chain_eq (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M) :
    chain h L dat = fun x => c1_Bil h dat x x - c1_S h L dat x + 4 * L * N := by
  funext x
  unfold chain c1_S
  rw [c1_Bil_apply, real_inner_self_eq_norm_sq, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

theorem c1_S_contDiff (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (c1_S h L dat) := by
  unfold c1_S
  exact ContDiff.sum fun s _ => (linkFn_contDiff _ _ _ _ _).comp (bpair h s).contDiff

/-! ### Derivative bounds -/

/-- Cauchy–Schwarz: if `∑ f² ≤ a²` and `∑ g² ≤ b²` then `∑ f g ≤ a b`. -/
theorem c1_sum_mul_le {ι : Type*} [Fintype ι] (f g : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ s, f s ^ 2 ≤ a ^ 2) (hg : ∑ s, g s ^ 2 ≤ b ^ 2) :
    ∑ s, f s * g s ≤ a * b := by
  have h2 : (∑ s, f s * g s) ^ 2 ≤ (a * b) ^ 2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans (by
      calc (∑ s, f s ^ 2) * ∑ s, g s ^ 2 ≤ a ^ 2 * b ^ 2 :=
            mul_le_mul hf hg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (a * b) ^ 2 := by ring)
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-- One block of the quadratic form: `|⟪z, A w − w⟫| ≤ (κ + 1) ‖z‖ ‖w‖`. -/
theorem c1_abs_inner_block_le {κ B : ℝ} {q : PD M} (hq : Adm κ B q) (z w : Vec M) :
    |inner ℝ z (q.1 w - w)| ≤ (κ + 1) * (‖z‖ * ‖w‖) := by
  have h3 : ‖q.1 w - w‖ ≤ (κ + 1) * ‖w‖ := by
    calc ‖q.1 w - w‖ ≤ ‖q.1 w‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ κ * ‖w‖ + ‖w‖ := by linarith [hq.2.2.1 w]
      _ = (κ + 1) * ‖w‖ := by ring
  calc |inner ℝ z (q.1 w - w)| ≤ ‖z‖ * ‖q.1 w - w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖z‖ * ((κ + 1) * ‖w‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    _ = (κ + 1) * (‖z‖ * ‖w‖) := by ring

/-- The block sum of the quadratic form is bounded by `(κ + 1) ‖x‖ ‖y‖`. -/
theorem c1_abs_sum_block_le (h : N * M ≤ d) {κ B : ℝ} (hκ : 0 ≤ κ) {dat : Fin N → PD M}
    (hadm : ∀ s, Adm κ B (dat s)) (x y : EuclideanSpace ℝ (Fin d)) :
    |∑ s, inner ℝ (bproj h s x) ((dat s).1 (bproj h s y) - bproj h s y)| ≤
      (κ + 1) * (‖x‖ * ‖y‖) := by
  calc |∑ s, inner ℝ (bproj h s x) ((dat s).1 (bproj h s y) - bproj h s y)|
      ≤ ∑ s, |inner ℝ (bproj h s x) ((dat s).1 (bproj h s y) - bproj h s y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, (κ + 1) * (‖bproj h s x‖ * ‖bproj h s y‖) :=
        Finset.sum_le_sum fun s _ => c1_abs_inner_block_le (hadm s) _ _
    _ = (κ + 1) * ∑ s, ‖bproj h s x‖ * ‖bproj h s y‖ := by rw [Finset.mul_sum]
    _ ≤ (κ + 1) * (‖x‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left
          (c1_sum_mul_le _ _ (norm_nonneg _) (norm_nonneg _) (sum_norm_bproj_sq_le h x)
            (sum_norm_bproj_sq_le h y)) (by linarith)

/-- The operator norm of the bilinear form of the quadratic part. -/
theorem c1_norm_Bil_le (h : N * M ≤ d) {κ B : ℝ} (hκ : 0 ≤ κ) {dat : Fin N → PD M}
    (hadm : ∀ s, Adm κ B (dat s)) : ‖c1_Bil h dat‖ ≤ (κ + 2) / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun x y => ?_
  have h1 : |inner ℝ x y| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
  have h2 := c1_abs_sum_block_le h hκ hadm x y
  rw [c1_Bil_apply, Real.norm_eq_abs]
  calc |1 / 2 * inner ℝ x y +
        1 / 2 * ∑ s, inner ℝ (bproj h s x) ((dat s).1 (bproj h s y) - bproj h s y)|
      ≤ |1 / 2 * inner ℝ x y| +
        |1 / 2 * ∑ s, inner ℝ (bproj h s x) ((dat s).1 (bproj h s y) - bproj h s y)| :=
        abs_add_le _ _
    _ = 1 / 2 * |inner ℝ x y| +
        1 / 2 * |∑ s, inner ℝ (bproj h s x) ((dat s).1 (bproj h s y) - bproj h s y)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (κ + 2) / 2 * ‖x‖ * ‖y‖ := by linarith

/-- Iterated derivatives of `f − g + c`. -/
theorem c1_norm_iteratedFDeriv_sub_add_const_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f g : X → ℝ} (c : ℝ) {n : ℕ} (hn : n ≠ 0) (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) (x : X) :
    ‖iteratedFDeriv ℝ n (fun x => f x - g x + c) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n g x‖ := by
  have e : (fun x => f x - g x + c) = (f - g) + fun _ => c := rfl
  have hfg : ContDiffAt ℝ n (f - g) x := (hf.sub hg).contDiffAt
  rw [e, iteratedFDeriv_add_apply hfg contDiffAt_const,
    iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt, iteratedFDeriv_const_of_ne hn,
    Pi.zero_apply, add_zero]
  exact norm_sub_le _ _

/-- The derivatives of the chain are controlled by those of the quadratic and the link part. -/
theorem c1_norm_iteratedFDeriv_chain_le (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M) {n : ℕ}
    (hn : n ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ n (chain h L dat) x‖ ≤
      ‖iteratedFDeriv ℝ n (fun x => c1_Bil h dat x x) x‖ +
        ‖iteratedFDeriv ℝ n (c1_S h L dat) x‖ := by
  rw [c1_chain_eq]
  exact c1_norm_iteratedFDeriv_sub_add_const_le _ hn
    ((quad_contDiff (c1_Bil h dat)).of_le (WithTop.coe_le_coe.2 le_top))
    ((c1_S_contDiff h L dat).of_le (WithTop.coe_le_coe.2 le_top)) x

/-- The derivatives of order at least two of the link part are bounded by twice the bound for
one link. -/
theorem c1_norm_iteratedFDeriv_S_le (h : N * M ≤ d) {L κ B : ℝ} {dat : Fin N → PD M}
    (hadm : ∀ s, Adm κ B (dat s)) {n : ℕ} (hn : 2 ≤ n) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (ϑ σ : ℝ) (c b : Vec M) (p : Vec M × Vec M), |ϑ| ≤ 1 → |σ| ≤ 1 → ‖b‖ ≤ B →
      ‖iteratedFDeriv ℝ n (linkFn ϑ σ L c b) p‖ ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ n (c1_S h L dat) x‖ ≤ 2 * C :=
  norm_iteratedFDeriv_sum_comp_le (fun s => bpair h s)
    (fun s => linkFn (inTh s) (inSig dat s) L (inCen dat s) (dat s).2.1) hn hC0
    (fun _ => (linkFn_contDiff _ _ _ _ _).of_le (WithTop.coe_le_coe.2 le_top))
    (fun s y => hC _ _ _ _ y (c1_abs_inTh_le s) (c1_abs_inSig_le hadm s) (hadm s).2.2.2.1)
    (fun s v => norm_bpair_le h s v) (fun v => sum_norm_bpair_sq_le h v) x

/-- The chain is smooth of every finite order. -/
theorem c1_chain_contDiff_succ (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M) (p : ℕ) :
    ContDiff ℝ (p + 1) (chain h L dat) := by
  have h1 : ContDiff ℝ ((p + 1 : ℕ) : WithTop ℕ∞) (chain h L dat) :=
    (chain_contDiff h L dat).of_le (WithTop.coe_le_coe.2 le_top)
  exact_mod_cast h1

/-- The gradient of the chain is `(κ + C)`-Lipschitz, with `C` independent of `N, M, d, κ` and
of the data. -/
theorem chain_holder_one {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N M d : ℕ) (h : N * M ≤ d) (κ : ℝ) (dat : Fin N → PD M), 0 ≤ κ →
      (∀ s, Adm κ B (dat s)) → HOTrap.HolderClass 1 1 (κ + C) (chain h L dat) := by
  obtain ⟨C, hC0, hC⟩ := linkFn_bound hL hB 2
  refine ⟨2 + 2 * C + 1, by positivity, fun N M d h κ dat hκ hadm => ?_⟩
  refine holderClass_of_bound (c1_chain_contDiff_succ h L dat 1) fun x => ?_
  have h1 : ‖iteratedFDeriv ℝ 2 (chain h L dat) x‖ ≤ _ :=
    c1_norm_iteratedFDeriv_chain_le h L dat (by norm_num) x
  have h2 := quad_iteratedFDeriv_two_le (c1_Bil h dat) x
  have h3 := c1_norm_Bil_le h hκ hadm
  have h4 := c1_norm_iteratedFDeriv_S_le h hadm le_rfl hC0 (hC M) x
  show ‖iteratedFDeriv ℝ 2 (chain h L dat) x‖ ≤ κ + (2 + 2 * C + 1)
  linarith

/-- For `p ≥ 2` the `p`-th derivative of the chain is `C`-Lipschitz, with `C` independent of
`N, M, d, κ` and of the data. -/
theorem chain_holder_high {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) (p : ℕ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N M d : ℕ) (h : N * M ≤ d) (κ : ℝ) (dat : Fin N → PD M),
      (∀ s, Adm κ B (dat s)) → HOTrap.HolderClass p 1 C (chain h L dat) := by
  obtain ⟨C, hC0, hC⟩ := linkFn_bound hL hB (p + 1)
  refine ⟨2 * C + 1, by positivity, fun N M d h κ dat hadm => ?_⟩
  refine holderClass_of_bound (c1_chain_contDiff_succ h L dat p) fun x => ?_
  have h1 := c1_norm_iteratedFDeriv_chain_le h L dat (n := p + 1) (Nat.succ_ne_zero p) x
  have h2 := quad_iteratedFDeriv_eq_zero (c1_Bil h dat) (n := p + 1) (by omega) x
  have h4 := c1_norm_iteratedFDeriv_S_le h hadm (n := p + 1) (by omega) hC0 (hC M) x
  rw [h2, norm_zero, zero_add] at h1
  linarith

end HOTrap.DIC

/-!
# The chain: certification

A point with gradient norm at most `1` is within distance `1` of the centre in every block.
-/

namespace HOTrap.DIC

variable {N M d : ℕ}

/-- A real number with `t ^ 2 ≤ t` is at most `1`. -/
theorem c2_le_one_of_sq_le {t : ℝ} (h : t ^ 2 ≤ t) : t ≤ 1 := by
  nlinarith [sq_nonneg (t - 1)]

/-- **The single-phase argument.** Let `A` be coercive (`‖u‖² ≤ ⟪u, A u⟫`), `A c = b`, `‖b‖ ≤ B`,
and let `ψ` be a bounded number which equals `1` as soon as `|⟪b, z⟫| < L`, where `L` exceeds
`B (C B + 1)` and `B (B + 2)`.  If `ρ ≥ 0` vanishes for `‖z - c‖ ≥ 2` and
`‖A z - ψ b + ρ (z - c)‖ ≤ 1`, then `‖z - c‖ ≤ 1`. -/
theorem c2_phase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (hA : ∀ u, ‖u‖ ^ 2 ≤ inner ℝ u (A u))
    {B C L : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hL1 : B * (C * B + 1) < L) (hL2 : B * (B + 2) < L)
    {b c z : E} (hb : ‖b‖ ≤ B) (hc : A c = b) {ψ ρ : ℝ} (hψ : |ψ| ≤ C)
    (hψ1 : |inner ℝ b z| < L → ψ = 1) (hρ : 0 ≤ ρ) (hρ0 : 2 ≤ ‖z - c‖ → ρ = 0)
    (hv : ‖A z - ψ • b + ρ • (z - c)‖ ≤ 1) : ‖z - c‖ ≤ 1 := by
  -- coercivity gives `‖u‖ ≤ ‖A u‖`
  have hA' : ∀ u, ‖u‖ ≤ ‖A u‖ := by
    intro u
    have h1 := hA u
    have h2 : inner ℝ u (A u) ≤ ‖u‖ * ‖A u‖ := real_inner_le_norm _ _
    by_contra hcon
    have hcon' := not_le.mp hcon
    nlinarith [norm_nonneg u, norm_nonneg (A u)]
  have hbz : ∀ R, ‖z‖ ≤ R → |inner ℝ b z| ≤ B * R := by
    intro R hR
    calc |inner ℝ b z| ≤ ‖b‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ B * R := mul_le_mul hb hR (norm_nonneg _) hB
  -- once `ψ = 1`, the vector is `A (z - c) + ρ (z - c)` and pairing with `z - c` concludes
  have key : ψ = 1 → ‖z - c‖ ≤ 1 := by
    intro h1
    have e : A z - ψ • b + ρ • (z - c) = A (z - c) + ρ • (z - c) := by
      rw [h1, one_smul, map_sub, hc]
    rw [e] at hv
    have h2 : ‖z - c‖ ^ 2 ≤ inner ℝ (z - c) (A (z - c) + ρ • (z - c)) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith [hA (z - c), sq_nonneg ‖z - c‖]
    have h3 : inner ℝ (z - c) (A (z - c) + ρ • (z - c)) ≤ ‖z - c‖ * 1 :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    exact c2_le_one_of_sq_le (by linarith)
  rcases le_or_gt 2 ‖z - c‖ with h2 | h2
  · -- far from the centre: `ρ = 0`, so `‖A z‖` and hence `‖z‖` is bounded
    have hv' := hv
    rw [hρ0 h2, zero_smul, add_zero] at hv'
    have h3 : ‖A z‖ ≤ ‖A z - ψ • b‖ + ‖ψ • b‖ := by
      simpa using norm_add_le (A z - ψ • b) (ψ • b)
    have h4 : ‖ψ • b‖ ≤ C * B := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hψ hb (norm_nonneg _) hC
    have h5 : ‖z‖ ≤ C * B + 1 := (hA' z).trans (by linarith)
    exact key (hψ1 ((hbz _ h5).trans_lt hL1))
  · -- close to the centre: `‖z‖ ≤ ‖c‖ + 2 ≤ B + 2`
    have hcB : ‖c‖ ≤ B := by
      have := hA' c
      rw [hc] at this
      exact this.trans hb
    have h3 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
      simpa using norm_add_le (z - c) c
    have h4 : ‖z‖ ≤ B + 2 := by linarith
    exact key (hψ1 ((hbz _ h4).trans_lt hL2))

/-- **The block derivative.** The derivative of the chain in a direction of block `s` is the
pairing with `A_s z_s - (G_s ψ_s) b_s + ρ (z_s - c_s)`, where `ρ ≥ 0` comes from the gate of the
next phase and vanishes when `‖z_s - c_s‖ ≥ 2`. -/
theorem c2_block_fderiv {L : ℝ} (hL : 0 < L) (h : N * M ≤ d) (dat : Fin N → PD M)
    (hsym : ∀ (s : Fin N) (u v : Vec M), inner ℝ ((dat s).1 u) v = inner ℝ u ((dat s).1 v))
    (hsw : ∀ s : Fin N, (dat s).2.2.2 = 1)
    (x : EuclideanSpace ℝ (Fin d)) (s : Fin N) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ (2 ≤ ‖bproj h s x - (dat s).2.2.1‖ → ρ = 0) ∧
      ∀ w : Vec M, fderiv ℝ (chain h L dat) x (binj h s w) =
        inner ℝ ((dat s).1 (bproj h s x) -
          ((inTh s + inSig dat s * gate (inCen dat s) (bprev h s x)) *
            deriv (clip L) (inner ℝ (dat s).2.1 (bproj h s x))) • (dat s).2.1 +
          ρ • (bproj h s x - (dat s).2.2.1)) w := by
  refine ⟨∑ s' : Fin N, if (s' : ℕ) = (s : ℕ) + 1 then
      -(forcing L (dat s').2.1 (bproj h s' x) *
        (2 * deriv cut (‖bproj h s x - (dat s).2.2.1‖ ^ 2))) else 0, ?_, ?_, ?_⟩
  · refine Finset.sum_nonneg fun s' _ => ?_
    split_ifs
    · have h1 := forcing_nonneg hL (dat s').2.1 (bproj h s' x)
      have h2 := deriv_cut_nonpos (‖bproj h s x - (dat s).2.2.1‖ ^ 2)
      nlinarith
    · exact le_rfl
  · intro h2
    refine Finset.sum_eq_zero fun s' _ => ?_
    rw [deriv_cut_eq_zero (by nlinarith)]
    simp
  · intro w
    -- the summand of phase `s'` in the derivative formula
    have hterm : ∀ s' : Fin N,
        (1 / 2 * (inner ℝ (bproj h s' (binj h s w)) ((dat s').1 (bproj h s' x) - bproj h s' x) +
            inner ℝ (bproj h s' x)
              ((dat s').1 (bproj h s' (binj h s w)) - bproj h s' (binj h s w))) -
          (forcing L (dat s').2.1 (bproj h s' x) *
              (inSig dat s' * (2 * deriv cut (‖bprev h s' x - inCen dat s'‖ ^ 2))) *
              inner ℝ (bprev h s' x - inCen dat s') (bprev h s' (binj h s w)) +
            (inTh s' + inSig dat s' * gate (inCen dat s') (bprev h s' x)) *
              deriv (clip L) (inner ℝ (dat s').2.1 (bproj h s' x)) *
              inner ℝ (dat s').2.1 (bproj h s' (binj h s w)))) =
        (if s' = s then inner ℝ ((dat s).1 (bproj h s x)) w - inner ℝ (bproj h s x) w -
            (inTh s + inSig dat s * gate (inCen dat s) (bprev h s x)) *
              deriv (clip L) (inner ℝ (dat s).2.1 (bproj h s x)) * inner ℝ (dat s).2.1 w
          else 0) +
        (if (s' : ℕ) = (s : ℕ) + 1 then
            -(forcing L (dat s').2.1 (bproj h s' x) *
              (2 * deriv cut (‖bproj h s x - (dat s).2.2.1‖ ^ 2))) else 0) *
          inner ℝ (bproj h s x - (dat s).2.2.1) w := by
      intro s'
      rw [bproj_binj, bprev_binj]
      by_cases h1 : s' = s
      · subst h1
        have h2 : ¬ ((s' : ℕ) = (s' : ℕ) + 1) := by omega
        rw [if_pos rfl, if_neg h2, if_pos rfl, if_neg h2, inner_zero_right, mul_zero, zero_add,
          zero_mul, add_zero, inner_sub_right, inner_sub_right, ← hsym s' (bproj h s' x) w,
          real_inner_comm ((dat s').1 (bproj h s' x)) w, real_inner_comm (bproj h s' x) w]
        ring
      · by_cases h2 : (s' : ℕ) = (s : ℕ) + 1
        · have hne : (s' : ℕ) ≠ 0 := by omega
          have hpred : predF s' = s := Fin.ext (by rw [predF_val]; omega)
          have e1 : inSig dat s' = 1 := by rw [inSig, if_neg hne, hpred, hsw]
          have e2 : inCen dat s' = (dat s).2.2.1 := by rw [inCen, if_neg hne, hpred]
          have e3 : bprev h s' x = bproj h s x := by rw [bprev, if_neg hne, hpred]
          rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, e1, e2, e3, inner_zero_left, map_zero,
            sub_zero, inner_zero_right, inner_zero_right]
          ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, inner_zero_left, map_zero,
            sub_zero, inner_zero_right, inner_zero_right, inner_zero_right]
          ring
    rw [chain_fderiv_apply, Finset.sum_congr rfl (fun s' _ => hterm s'), Finset.sum_add_distrib,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ s), ← Finset.sum_mul, inner_binj_right]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    ring

/-- **One step of the certification.** If the incoming switch of phase `s` is fully on, then a
point with gradient norm at most `1` is within distance `1` of the centre of block `s`. -/
theorem c2_step {B C L : ℝ} (hB : 0 ≤ B) (hC0 : 0 ≤ C) (hC : ∀ τ, |deriv (clip L) τ| ≤ C)
    (hL : 0 < L) (hL1 : B * (C * B + 1) < L) (hL2 : B * (B + 2) < L) (h : N * M ≤ d) {κ : ℝ}
    (dat : Fin N → PD M) (hadm : ∀ s, Adm κ B (dat s)) (x : EuclideanSpace ℝ (Fin d))
    (hx : ‖gradient (chain h L dat) x‖ ≤ 1) (s : Fin N)
    (hG : inTh s + inSig dat s * gate (inCen dat s) (bprev h s x) = 1) :
    ‖bproj h s x - (dat s).2.2.1‖ ≤ 1 := by
  obtain ⟨ρ, hρ, hρ0, hfd⟩ :=
    c2_block_fderiv hL h dat (fun s => (hadm s).1) (fun s => (hadm s).2.2.2.2.2) x s
  rw [hG, one_mul] at hfd
  -- the block gradient has norm at most `1`
  have hv : ‖(dat s).1 (bproj h s x) -
      deriv (clip L) (inner ℝ (dat s).2.1 (bproj h s x)) • (dat s).2.1 +
      ρ • (bproj h s x - (dat s).2.2.1)‖ ≤ 1 := by
    refine c2_le_one_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, ← hfd, ← inner_gradient_chain]
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_binj]
    exact mul_le_of_le_one_left (norm_nonneg _) hx
  exact c2_phase (dat s).1 (hadm s).2.1 hB hC0 hL1 hL2 (hadm s).2.2.2.1 (hadm s).2.2.2.2.1
    (hC _) (deriv_clip_eq_one hL) hρ hρ0 hv

/-- **Certification.** There is a clipping level `L₀` (depending only on `B`) such that for
admissible data, every point `x` with `‖∇ chain(x)‖ ≤ 1` satisfies `‖π_s x - c_s‖ ≤ 1` for every
phase `s`. -/
theorem chain_certify {B : ℝ} (hB : 0 ≤ B) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (N M d : ℕ) (h : N * M ≤ d) (κ : ℝ) (dat : Fin N → PD M),
      (∀ s, Adm κ B (dat s)) → ∀ x : EuclideanSpace ℝ (Fin d),
        ‖gradient (chain h L₀ dat) x‖ ≤ 1 → ∀ s, ‖bproj h s x - (dat s).2.2.1‖ ≤ 1 := by
  obtain ⟨C, hC1, hC⟩ := exists_deriv_clip_bound
  have hC0 : 0 ≤ C := by linarith
  have h1 : 0 ≤ B * (C * B + 1) := by positivity
  have h2 : 0 ≤ B * (B + 2) := by positivity
  have hL : 0 < B * (C * B + 1) + B * (B + 2) + 1 := by linarith
  refine ⟨B * (C * B + 1) + B * (B + 2) + 1, hL, ?_⟩
  intro N M d h κ dat hadm x hx
  -- induction on the phase index: the previous gate is open, so the incoming switch is on
  have key : ∀ n : ℕ, ∀ s : Fin N, (s : ℕ) = n → ‖bproj h s x - (dat s).2.2.1‖ ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro s hs
      refine c2_step hB hC0 (hC _ hL) hL (by linarith) (by linarith) h dat hadm x hx s ?_
      rw [inTh, inSig, if_pos hs, if_pos hs, zero_mul, add_zero]
    | succ n ih =>
      intro s hs
      have hne : (s : ℕ) ≠ 0 := by omega
      have hp := ih (predF s) (by rw [predF_val]; omega)
      refine c2_step hB hC0 (hC _ hL) hL (by linarith) (by linarith) h dat hadm x hx s ?_
      have hg : gate (inCen dat s) (bprev h s x) = 1 := by
        rw [inCen, bprev, if_neg hne, if_neg hne]
        exact gate_eq_one hp
      rw [hg, inTh, inSig, if_neg hne, if_neg hne, (hadm (predF s)).2.2.2.2.2, zero_add, mul_one]
  exact fun s => key s s rfl

end HOTrap.DIC

/-!
# The chain: joint measurability, change of one phase, locality
-/

namespace HOTrap.DIC

open scoped Topology

variable {N M d : ℕ}

/-- The incoming switch depends continuously on the data. -/
theorem c3_continuous_inSig (s : Fin N) : Continuous fun dat : Fin N → PD M => inSig dat s := by
  unfold inSig
  split_ifs
  · exact continuous_const
  · exact continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_apply (predF s))))

/-- The centre of the incoming gate depends continuously on the data. -/
theorem c3_continuous_inCen (s : Fin N) : Continuous fun dat : Fin N → PD M => inCen dat s := by
  unfold inCen
  split_ifs
  · exact continuous_const
  · exact continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_apply (predF s))))

/-- One summand of the chain is jointly continuous in the data and the point. -/
theorem c3_continuous_summand (h : N * M ≤ d) (L : ℝ) (s : Fin N) :
    Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) =>
      1 / 2 * inner ℝ (bproj h s p.2) ((p.1 s).1 (bproj h s p.2) - bproj h s p.2) -
        linkFn (inTh s) (inSig p.1 s) L (inCen p.1 s) (p.1 s).2.1 (bpair h s p.2) := by
  have hcut : Continuous cut := cut_contDiff.continuous
  have hclip : Continuous (clip L) := (clip_contDiff L).continuous
  have hdat : Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) => p.1 s :=
    (continuous_apply s).comp continuous_fst
  have hA : Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) => (p.1 s).1 :=
    continuous_fst.comp hdat
  have hb : Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) => (p.1 s).2.1 :=
    continuous_fst.comp (continuous_snd.comp hdat)
  have hσ : Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) => inSig p.1 s :=
    (c3_continuous_inSig s).comp continuous_fst
  have hc : Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) => inCen p.1 s :=
    (c3_continuous_inCen s).comp continuous_fst
  have hP : Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) => bproj h s p.2 :=
    (bproj h s).continuous.comp continuous_snd
  have hQ : Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) => bprev h s p.2 :=
    (bprev h s).continuous.comp continuous_snd
  have hAP : Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) =>
      (p.1 s).1 (bproj h s p.2) := hA.clm_apply hP
  have h1 : Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) =>
      1 / 2 * inner ℝ (bproj h s p.2) ((p.1 s).1 (bproj h s p.2) - bproj h s p.2) :=
    continuous_const.mul (hP.inner (hAP.sub hP))
  have hg : Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) =>
      cut (‖bprev h s p.2 - inCen p.1 s‖ ^ 2) := hcut.comp ((hQ.sub hc).norm.pow 2)
  have hf : Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) =>
      2 * L + clip L (inner ℝ (p.1 s).2.1 (bproj h s p.2)) :=
    continuous_const.add (hclip.comp (hb.inner hP))
  have h2 : Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) =>
      (inTh s + inSig p.1 s * cut (‖bprev h s p.2 - inCen p.1 s‖ ^ 2)) *
        (2 * L + clip L (inner ℝ (p.1 s).2.1 (bproj h s p.2))) :=
    (continuous_const.add (hσ.mul hg)).mul hf
  exact h1.sub h2

/-- The chain is jointly continuous in the data and the point. -/
theorem continuous_chain (h : N * M ≤ d) (L : ℝ) :
    Continuous fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) => chain h L p.1 p.2 := by
  unfold chain
  exact ((continuous_const.mul (continuous_snd.norm.pow 2)).add
    (continuous_finsetSum _ fun s _ => c3_continuous_summand h L s)).add continuous_const

/-- The gradient of the chain is jointly measurable in the data and the point. -/
theorem measurable_gradient_chain (h : N * M ≤ d) (L : ℝ) :
    Measurable fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) =>
      gradient (chain h L p.1) p.2 := by
  have h1 : Measurable fun p : (Fin N → PD M) × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (chain h L p.1) p.2 :=
    measurable_fderiv_with_param ℝ (f := chain h L) (continuous_chain h L)
  have h2 : Measurable fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm T :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.measurable
  exact h2.comp h1

/-- Functions that agree near `x` have the same gradient at `x`. -/
theorem gradient_eq_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hfg : f =ᶠ[𝓝 x] g) : gradient f x = gradient g x := by
  unfold gradient
  rw [hfg.fderiv_eq]

/-- The incoming switches only depend on the outgoing switches of the data. -/
theorem c3_inSig_congr {dat dat' : Fin N → PD M} (hd : ∀ j, (dat j).2.2.2 = (dat' j).2.2.2)
    (s : Fin N) : inSig dat s = inSig dat' s := by
  unfold inSig
  rw [hd]

/-- The centres of the incoming gates only depend on the centres of the data. -/
theorem c3_inCen_congr {dat dat' : Fin N → PD M} (hd : ∀ j, (dat j).2.2.1 = (dat' j).2.2.1)
    (s : Fin N) : inCen dat s = inCen dat' s := by
  unfold inCen
  rw [hd]

/-- The operator of phase `k` enters only through its quadratic form. -/
theorem chain_update_op (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M) (k : Fin N)
    (A : Vec M →L[ℝ] Vec M) (β c : Vec M) (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    chain h L (Function.update dat k (A, β, c, σ)) x =
      chain h L (Function.update dat k (1, β, c, σ)) x +
        1 / 2 * inner ℝ (bproj h k x) (A (bproj h k x) - bproj h k x) := by
  have h2 : ∀ j, (Function.update dat k (A, β, c, σ) j).2 =
      (Function.update dat k ((1 : Vec M →L[ℝ] Vec M), β, c, σ) j).2 := by
    intro j
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]
  have hsig : ∀ s, inSig (Function.update dat k (A, β, c, σ)) s =
      inSig (Function.update dat k ((1 : Vec M →L[ℝ] Vec M), β, c, σ)) s :=
    c3_inSig_congr fun j => by rw [h2 j]
  have hcen : ∀ s, inCen (Function.update dat k (A, β, c, σ)) s =
      inCen (Function.update dat k ((1 : Vec M →L[ℝ] Vec M), β, c, σ)) s :=
    c3_inCen_congr fun j => by rw [h2 j]
  have hsum : ∀ s : Fin N,
      1 / 2 * inner ℝ (bproj h s x)
            ((Function.update dat k (A, β, c, σ) s).1 (bproj h s x) - bproj h s x) -
          linkFn (inTh s) (inSig (Function.update dat k (A, β, c, σ)) s) L
            (inCen (Function.update dat k (A, β, c, σ)) s)
            (Function.update dat k (A, β, c, σ) s).2.1 (bpair h s x) =
        (1 / 2 * inner ℝ (bproj h s x)
            ((Function.update dat k ((1 : Vec M →L[ℝ] Vec M), β, c, σ) s).1 (bproj h s x) -
              bproj h s x) -
          linkFn (inTh s) (inSig (Function.update dat k ((1 : Vec M →L[ℝ] Vec M), β, c, σ)) s) L
            (inCen (Function.update dat k ((1 : Vec M →L[ℝ] Vec M), β, c, σ)) s)
            (Function.update dat k ((1 : Vec M →L[ℝ] Vec M), β, c, σ) s).2.1 (bpair h s x)) +
        if s = k then 1 / 2 * inner ℝ (bproj h k x) (A (bproj h k x) - bproj h k x) else 0 := by
    intro s
    rw [hsig s, hcen s, h2 s]
    by_cases hs : s = k
    · subst hs
      simp only [Function.update_self, if_true, one_apply_eq_self, sub_self,
        inner_zero_right, mul_zero]
      ring
    · simp only [Function.update_of_ne hs, if_neg hs, add_zero]
  unfold chain
  rw [Finset.sum_congr rfl fun s _ => hsum s, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ k)]
  ring

/-- The gradient of the quadratic form of a symmetric operator on block `k`. -/
theorem c3_hasGradientAt_quad (h : N * M ≤ d) (k : Fin N) (A : Vec M →L[ℝ] Vec M)
    (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin d) =>
        1 / 2 * inner ℝ (bproj h k y) (A (bproj h k y) - bproj h k y))
      (binj h k (A (bproj h k x) - bproj h k x)) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => bproj h k y) (bproj h k) x :=
    (bproj h k).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => A (bproj h k y) - bproj h k y)
      (A.comp (bproj h k) - bproj h k) x := (A.comp (bproj h k) - bproj h k).hasFDerivAt
  have h3 := (h1.inner ℝ h2).const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have e1 : inner ℝ (bproj h k x) (A (bproj h k v)) = inner ℝ (A (bproj h k x)) (bproj h k v) :=
    (hA _ _).symm
  have e2 : inner ℝ (bproj h k v) (A (bproj h k x)) = inner ℝ (A (bproj h k x)) (bproj h k v) :=
    real_inner_comm _ _
  have e3 : inner ℝ (bproj h k v) (bproj h k x) = inner ℝ (bproj h k x) (bproj h k v) :=
    real_inner_comm _ _
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, sub_apply,
    InnerProductSpace.toDual_apply_apply, inner_binj_left, inner_sub_right, inner_sub_left,
    smul_eq_mul, e1, e2, e3]
  ring

/-- The gradient version of `chain_update_op`, for a symmetric operator. -/
theorem gradient_chain_update_op (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M) (k : Fin N)
    (A : Vec M →L[ℝ] Vec M) (hA : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)) (β c : Vec M) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (chain h L (Function.update dat k (A, β, c, σ))) x =
      gradient (chain h L (Function.update dat k (1, β, c, σ))) x +
        binj h k (A (bproj h k x) - bproj h k x) := by
  have hfun : chain h L (Function.update dat k (A, β, c, σ)) =
      fun y => chain h L (Function.update dat k (1, β, c, σ)) y +
        1 / 2 * inner ℝ (bproj h k y) (A (bproj h k y) - bproj h k y) :=
    funext fun y => chain_update_op h L dat k A β c σ y
  have hd : DifferentiableAt ℝ (chain h L (Function.update dat k (1, β, c, σ))) x :=
    (chain_contDiff h L _).differentiable (by simp) x
  have hg : HasGradientAt
      (fun y => chain h L (Function.update dat k (1, β, c, σ)) y +
        1 / 2 * inner ℝ (bproj h k y) (A (bproj h k y) - bproj h k y))
      (gradient (chain h L (Function.update dat k (1, β, c, σ))) x +
        binj h k (A (bproj h k x) - bproj h k x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hd.hasGradientAt.hasFDerivAt.add (c3_hasGradientAt_quad h k A hA x).hasFDerivAt
  rw [hfun]
  exact hg.gradient

/-- Two data with the same operators and the same links at `y` give the same chain at `y`. -/
theorem c3_chain_congr (h : N * M ≤ d) (L : ℝ) {dat dat' : Fin N → PD M}
    {y : EuclideanSpace ℝ (Fin d)} (hop : ∀ s, (dat s).1 = (dat' s).1)
    (hlink : ∀ s, linkFn (inTh s) (inSig dat s) L (inCen dat s) (dat s).2.1 (bpair h s y) =
      linkFn (inTh s) (inSig dat' s) L (inCen dat' s) (dat' s).2.1 (bpair h s y)) :
    chain h L dat y = chain h L dat' y := by
  unfold chain
  congr 2
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hop s, hlink s]

/-- The first component of the pair projection of a phase `s ≠ 0` is the previous block. -/
theorem c3_bpair_fst (h : N * M ≤ d) {s : Fin N} (hs : (s : ℕ) ≠ 0)
    (y : EuclideanSpace ℝ (Fin d)) : (bpair h s y).1 = bproj h (predF s) y := by
  rw [bpair_apply]
  show bprev h s y = bproj h (predF s) y
  unfold bprev
  rw [if_neg hs]

/-- Away from the centre of phase `k`, its outgoing gate can be switched off without changing the
chain near `x`. -/
theorem chain_eventuallyEq_gate_off (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M) (k : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) (hx : 2 < ‖bproj h k x - (dat k).2.2.1‖) :
    chain h L dat =ᶠ[𝓝 x]
      chain h L (Function.update dat k ((dat k).1, (dat k).2.1, 0, 0)) := by
  have hev : ∀ᶠ y in 𝓝 x, gate (dat k).2.2.1 (bproj h k y) = 0 :=
    (bproj h k).continuous.continuousAt.eventually (gate_eventuallyEq_zero hx)
  refine hev.mono fun y hy => ?_
  have hop : ∀ j, (dat j).1 =
      (Function.update dat k ((dat k).1, (dat k).2.1, (0 : Vec M), (0 : ℝ)) j).1 := by
    intro j
    by_cases hj : j = k
    · rw [hj, Function.update_self]
    · rw [Function.update_of_ne hj]
  have hb : ∀ j, (dat j).2.1 =
      (Function.update dat k ((dat k).1, (dat k).2.1, (0 : Vec M), (0 : ℝ)) j).2.1 := by
    intro j
    by_cases hj : j = k
    · rw [hj, Function.update_self]
    · rw [Function.update_of_ne hj]
  refine c3_chain_congr h L hop fun s => ?_
  rw [← hb s]
  by_cases hs0 : (s : ℕ) = 0
  · have e1 : inSig (Function.update dat k ((dat k).1, (dat k).2.1, (0 : Vec M), (0 : ℝ))) s =
        inSig dat s := by
      unfold inSig
      rw [if_pos hs0, if_pos hs0]
    have e2 : inCen (Function.update dat k ((dat k).1, (dat k).2.1, (0 : Vec M), (0 : ℝ))) s =
        inCen dat s := by
      unfold inCen
      rw [if_pos hs0, if_pos hs0]
    rw [e1, e2]
  · by_cases hp : predF s = k
    · have e1 : inSig (Function.update dat k ((dat k).1, (dat k).2.1, (0 : Vec M), (0 : ℝ))) s =
          0 := by
        unfold inSig
        rw [if_neg hs0, hp, Function.update_self]
      have e2 : inCen dat s = (dat k).2.2.1 := by
        unfold inCen
        rw [if_neg hs0, hp]
      have e3 : (bpair h s y).1 = bproj h k y := by
        rw [c3_bpair_fst h hs0, hp]
      unfold linkFn
      rw [e1, e2, e3, hy]
      ring
    · have e1 : inSig (Function.update dat k ((dat k).1, (dat k).2.1, (0 : Vec M), (0 : ℝ))) s =
          inSig dat s := by
        unfold inSig
        rw [Function.update_of_ne hp]
      have e2 : inCen (Function.update dat k ((dat k).1, (dat k).2.1, (0 : Vec M), (0 : ℝ))) s =
          inCen dat s := by
        unfold inCen
        rw [Function.update_of_ne hp]
      rw [e1, e2]

/-- Away from the centre of the previous phase, the right-hand side of phase `k ≠ 0` can be
replaced by any vector without changing the chain near `x`. -/
theorem chain_eventuallyEq_forcing_off (h : N * M ≤ d) (L : ℝ) (dat : Fin N → PD M) (k : Fin N)
    (hk : (k : ℕ) ≠ 0) (x : EuclideanSpace ℝ (Fin d))
    (hx : 2 < ‖bproj h (predF k) x - (dat (predF k)).2.2.1‖) (b' : Vec M) :
    chain h L dat =ᶠ[𝓝 x]
      chain h L (Function.update dat k ((dat k).1, b', (dat k).2.2.1, (dat k).2.2.2)) := by
  have hev : ∀ᶠ y in 𝓝 x, gate (dat (predF k)).2.2.1 (bproj h (predF k) y) = 0 :=
    (bproj h (predF k)).continuous.continuousAt.eventually (gate_eventuallyEq_zero hx)
  refine hev.mono fun y hy => ?_
  have hop : ∀ j, (dat j).1 =
      (Function.update dat k ((dat k).1, b', (dat k).2.2.1, (dat k).2.2.2) j).1 := by
    intro j
    by_cases hj : j = k
    · rw [hj, Function.update_self]
    · rw [Function.update_of_ne hj]
  have h22 : ∀ j, (dat j).2.2 =
      (Function.update dat k ((dat k).1, b', (dat k).2.2.1, (dat k).2.2.2) j).2.2 := by
    intro j
    by_cases hj : j = k
    · rw [hj, Function.update_self]
    · rw [Function.update_of_ne hj]
  have hsig : ∀ s, inSig dat s =
      inSig (Function.update dat k ((dat k).1, b', (dat k).2.2.1, (dat k).2.2.2)) s :=
    c3_inSig_congr fun j => by rw [h22 j]
  have hcen : ∀ s, inCen dat s =
      inCen (Function.update dat k ((dat k).1, b', (dat k).2.2.1, (dat k).2.2.2)) s :=
    c3_inCen_congr fun j => by rw [h22 j]
  refine c3_chain_congr h L hop fun s => ?_
  rw [← hsig s, ← hcen s]
  by_cases hs : s = k
  · rw [hs]
    have e1 : inTh k = 0 := if_neg hk
    have e2 : inCen dat k = (dat (predF k)).2.2.1 := if_neg hk
    unfold linkFn
    rw [e1, e2, c3_bpair_fst h hk, hy]
    ring
  · rw [Function.update_of_ne hs]

end HOTrap.DIC

/-!
# Simulation of a first-order algorithm on the chain by a matrix-vector algorithm

Until phase `k` is hit, the answers of the first-order oracle of the chain can be computed from
matrix-vector products with the operator of phase `k`, and from its right-hand side once the
previous phase has been hit.
-/

namespace HOTrap.DIC

open HOTrap.Supplement
open scoped Topology

variable {N M d : ℕ}

theorem lastCases_eq_snoc {α : Type*} {n : ℕ} (v : α) (g : Fin n → α) :
    (Fin.lastCases v g : Fin (n + 1) → α) = Fin.snoc g v := by
  funext i
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · simp
  · simp

theorem MVAlg.ans_apply (𝒜 : MVAlg M) (r : ℕ) (A : Vec M → Vec M) (b : Vec M) :
    ∀ (n j : ℕ) (hj : j < n), 𝒜.ans r A b n ⟨j, hj⟩ = A (𝒜.pt r A b j)
  | 0, j, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj => by
    rw [MVAlg.ans_succ]
    by_cases hjn : j = n
    · subst hjn
      have e : (⟨j, hj⟩ : Fin (j + 1)) = Fin.last j := rfl
      rw [e, Fin.snoc_last]
    · have hlt : j < n := by omega
      have e : (⟨j, hj⟩ : Fin (n + 1)) = Fin.castSucc ⟨j, hlt⟩ := rfl
      rw [e, Fin.snoc_castSucc]
      exact MVAlg.ans_apply 𝒜 r A b n j hlt

/-! ### Transcripts built from time-dependent responses -/

/-- A transcript built from time-dependent responses. -/
noncomputable def gtr (A : RandomFOAlg d Unit)
    (ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d)) :
    (j : ℕ) → Fin j → ℝ × EuclideanSpace ℝ (Fin d)
  | 0 => Fin.elim0
  | j + 1 => Fin.snoc (gtr A ρ j) (ρ j (A.query j ((), gtr A ρ j)))

theorem gtr_succ (A : RandomFOAlg d Unit)
    (ρ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    gtr A ρ (j + 1) = Fin.snoc (gtr A ρ j) (ρ j (A.query j ((), gtr A ρ j))) := rfl

theorem answers_eq_gtr (A : RandomFOAlg d Unit) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ j, A.answers f () j = gtr A (fun _ x => (f x, gradient f x)) j
  | 0 => rfl
  | j + 1 => by
    have ih := answers_eq_gtr A f j
    have e : A.answers f () (j + 1) =
        Fin.lastCases (f (A.query j ((), A.answers f () j)),
          gradient f (A.query j ((), A.answers f () j))) (A.answers f () j) := rfl
    rw [e, lastCases_eq_snoc, gtr_succ, ← ih]

theorem gtr_congr (A : RandomFOAlg d Unit)
    (ρ ρ' : ℕ → EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hρ : ∀ j, j < n → ρ j (A.query j ((), gtr A ρ j)) = ρ' j (A.query j ((), gtr A ρ j))) :
    ∀ j, j ≤ n → gtr A ρ j = gtr A ρ' j
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := gtr_congr A ρ ρ' n hρ j (by omega)
    rw [gtr_succ, gtr_succ, ← ih, hρ j (by omega)]

/-- The `n`-th candidate point of a family of transcripts: the `n`-th query, or the output once
the budget is exhausted. -/
noncomputable def gcand (A : RandomFOAlg d Unit)
    (tr : (j : ℕ) → Fin j → ℝ × EuclideanSpace ℝ (Fin d)) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if n < A.budget then A.query n ((), tr n) else A.output ((), tr A.budget)

theorem gcand_congr (A : RandomFOAlg d Unit)
    {tr tr' : (j : ℕ) → Fin j → ℝ × EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hh : ∀ j, j ≤ n → j ≤ A.budget → tr j = tr' j) : gcand A tr n = gcand A tr' n := by
  unfold gcand
  split_ifs with hn
  · rw [hh n le_rfl hn.le]
  · rw [hh A.budget (by omega) le_rfl]

theorem run_eq_gcand (A : RandomFOAlg d Unit) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    A.run f () = gcand A (gtr A (fun _ x => (f x, gradient f x))) A.budget := by
  unfold gcand RandomFOAlg.run
  rw [if_neg (lt_irrefl _), answers_eq_gtr]

theorem measurable_gtr {P : Type*} [MeasurableSpace P] (A : RandomFOAlg d Unit)
    (ρ : P → ℕ → EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d))
    (hρ : ∀ j, Measurable fun q : P × EuclideanSpace ℝ (Fin d) => ρ q.1 j q.2) :
    ∀ j, Measurable fun p : P => gtr A (ρ p) j
  | 0 => measurable_pi_lambda _ fun i => i.elim0
  | j + 1 => by
    have ih := measurable_gtr A ρ hρ j
    have hx : Measurable fun p : P => A.query j ((), gtr A (ρ p) j) :=
      (A.query_measurable j).comp (measurable_const.prodMk ih)
    have hr : Measurable fun p : P => ρ p j (A.query j ((), gtr A (ρ p) j)) :=
      (hρ j).comp (measurable_id.prodMk hx)
    refine measurable_pi_lambda _ fun i => ?_
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [gtr_succ, Fin.snoc_last]
      exact hr
    · simp only [gtr_succ, Fin.snoc_castSucc]
      exact (measurable_pi_apply i').comp ih

theorem measurable_gcand {P : Type*} [MeasurableSpace P] (A : RandomFOAlg d Unit)
    (ρ : P → ℕ → EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d))
    (hρ : ∀ j, Measurable fun q : P × EuclideanSpace ℝ (Fin d) => ρ q.1 j q.2) (n : ℕ) :
    Measurable fun p : P => gcand A (gtr A (ρ p)) n := by
  unfold gcand
  split_ifs
  · exact (A.query_measurable n).comp (measurable_const.prodMk (measurable_gtr A ρ hρ n))
  · exact A.output_measurable.comp (measurable_const.prodMk (measurable_gtr A ρ hρ A.budget))

/-! ### The simulation -/

section sim

variable (h : N * M ≤ d) (L : ℝ)

/-- The response rule of the true oracle of the chain. -/
noncomputable def trueρ (dat : Fin N → PD M) (_j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) :=
  (chain h L dat x, gradient (chain h L dat) x)

/-- The simulated response: computed from the data of the other phases, the matrix-vector answer
`a` of phase `k` and the disclosed vector `β`. -/
noncomputable def simResp (dat : Fin N → PD M) (k : Fin N) (x : EuclideanSpace ℝ (Fin d))
    (a β : Vec M) : ℝ × EuclideanSpace ℝ (Fin d) :=
  (chain h L (Function.update dat k (1, β, 0, 0)) x +
      1 / 2 * inner ℝ (bproj h k x) (a - bproj h k x),
    gradient (chain h L (Function.update dat k (1, β, 0, 0))) x + binj h k (a - bproj h k x))

theorem simResp_eq (dat : Fin N → PD M) (k : Fin N) (Aop : Vec M →L[ℝ] Vec M)
    (hA : ∀ x y, inner ℝ (Aop x) y = inner ℝ x (Aop y)) (β : Vec M)
    (x : EuclideanSpace ℝ (Fin d)) :
    simResp h L dat k x (Aop (bproj h k x)) β =
      trueρ h L (Function.update dat k (Aop, β, 0, 0)) 0 x := by
  unfold simResp trueρ
  rw [chain_update_op h L dat k Aop β 0 0 x, gradient_chain_update_op h L dat k Aop hA β 0 0 x]

theorem simResp_update (dat : Fin N → PD M) (k : Fin N) (v : PD M) :
    simResp h L (Function.update dat k v) k = simResp h L dat k := by
  funext x a β
  unfold simResp
  rw [Function.update_idem]

theorem measurable_simResp (dat : Fin N → PD M) (k : Fin N) :
    Measurable fun q : EuclideanSpace ℝ (Fin d) × Vec M × Vec M =>
      simResp h L dat k q.1 q.2.1 q.2.2 := by
  have hpd : Measurable fun q : EuclideanSpace ℝ (Fin d) × Vec M × Vec M =>
      (((1 : Vec M →L[ℝ] Vec M), q.2.2, (0 : Vec M), (0 : ℝ)) : PD M) :=
    measurable_const.prodMk ((measurable_snd.comp measurable_snd).prodMk measurable_const)
  have hupd : Measurable fun q : EuclideanSpace ℝ (Fin d) × Vec M × Vec M =>
      Function.update dat k (((1 : Vec M →L[ℝ] Vec M), q.2.2, (0 : Vec M), (0 : ℝ)) : PD M) :=
    (measurable_update dat (a := k)).comp hpd
  have hx : Measurable fun q : EuclideanSpace ℝ (Fin d) × Vec M × Vec M => q.1 := measurable_fst
  have hv : Measurable fun q : EuclideanSpace ℝ (Fin d) × Vec M × Vec M =>
      chain h L (Function.update dat k (1, q.2.2, 0, 0)) q.1 := by
    have := (continuous_chain (N := N) (M := M) h L).measurable.comp (hupd.prodMk hx)
    exact this
  have hg : Measurable fun q : EuclideanSpace ℝ (Fin d) × Vec M × Vec M =>
      gradient (chain h L (Function.update dat k (1, q.2.2, 0, 0))) q.1 := by
    have := (measurable_gradient_chain (N := N) (M := M) h L).comp (hupd.prodMk hx)
    exact this
  have hπ : Measurable fun q : EuclideanSpace ℝ (Fin d) × Vec M × Vec M => bproj h k q.1 :=
    (bproj h k).continuous.measurable.comp hx
  have ha : Measurable fun q : EuclideanSpace ℝ (Fin d) × Vec M × Vec M =>
      q.2.1 - bproj h k q.1 := (measurable_fst.comp measurable_snd).sub hπ
  have hin : Measurable fun q : EuclideanSpace ℝ (Fin d) × Vec M × Vec M =>
      inner ℝ (bproj h k q.1) (q.2.1 - bproj h k q.1) := hπ.inner ha
  have hb : Measurable fun q : EuclideanSpace ℝ (Fin d) × Vec M × Vec M =>
      binj h k (q.2.1 - bproj h k q.1) := (binj h k).continuous.measurable.comp ha
  exact (hv.add (hin.const_mul _)).prodMk (hg.add hb)

/-- Extend a finite list of vectors by zero. -/
def extv {n : ℕ} (a : Fin n → Vec M) (i : ℕ) : Vec M := if hi : i < n then a ⟨i, hi⟩ else 0

theorem measurable_extv {n : ℕ} (i : ℕ) : Measurable fun a : Fin n → Vec M => extv a i := by
  unfold extv
  by_cases hi : i < n
  · simp only [dif_pos hi]
    exact measurable_pi_apply _
  · simp only [dif_neg hi]
    exact measurable_const

/-- The response rule of the matrix-vector simulation of phase `k`. -/
noncomputable def mvρ (dat : Fin N → PD M) (k : Fin N) (r : ℕ) (aseq : ℕ → Vec M) (β : Vec M)
    (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ × EuclideanSpace ℝ (Fin d) :=
  simResp h L dat k x (aseq j) (if r ≤ j + 1 then β else 0)

/-- The query rule of the simulating matrix-vector algorithm. -/
noncomputable def simQuery (A : RandomFOAlg d Unit) (dat : Fin N → PD M) (k : Fin N) (r n : ℕ)
    (p : (Fin n → Vec M) × Vec M) : Vec M :=
  bproj h k (gcand A (gtr A (mvρ h L dat k r (extv p.1) p.2)) n)

theorem measurable_simQuery (A : RandomFOAlg d Unit) (dat : Fin N → PD M) (k : Fin N)
    (r n : ℕ) : Measurable (simQuery h L A dat k r n) := by
  have hρ : ∀ j, Measurable fun q : ((Fin n → Vec M) × Vec M) × EuclideanSpace ℝ (Fin d) =>
      mvρ h L dat k r (extv q.1.1) q.1.2 j q.2 := by
    intro j
    have h1 : Measurable fun q : ((Fin n → Vec M) × Vec M) × EuclideanSpace ℝ (Fin d) =>
        (q.2, extv q.1.1 j, if r ≤ j + 1 then q.1.2 else 0) := by
      refine measurable_snd.prodMk
        (((measurable_extv j).comp (measurable_fst.comp measurable_fst)).prodMk ?_)
      by_cases hr : r ≤ j + 1
      · simp only [if_pos hr]
        exact measurable_snd.comp measurable_fst
      · simp only [if_neg hr]
        exact measurable_const
    have := (measurable_simResp h L dat k).comp h1
    exact this
  have := (bproj h k).continuous.measurable.comp
    (measurable_gcand A (fun p : (Fin n → Vec M) × Vec M => mvρ h L dat k r (extv p.1) p.2) hρ n)
  exact this

/-- The matrix-vector algorithm that simulates `A` in phase `k`. -/
noncomputable def simAlg (A : RandomFOAlg d Unit) (dat : Fin N → PD M) (k : Fin N) (r : ℕ) :
    MVAlg M where
  query := simQuery h L A dat k r
  meas := measurable_simQuery h L A dat k r

theorem simAlg_update (A : RandomFOAlg d Unit) (dat : Fin N → PD M) (k : Fin N) (r : ℕ)
    (v : PD M) : simAlg h L A (Function.update dat k v) k r = simAlg h L A dat k r := by
  have e : mvρ h L (Function.update dat k v) k r = mvρ h L dat k r := by
    funext aseq β j x
    unfold mvρ
    rw [simResp_update]
  have e' : simQuery h L A (Function.update dat k v) k r = simQuery h L A dat k r := by
    funext n p
    unfold simQuery
    rw [e]
  unfold simAlg
  simp only [e']

/-- The response rule of the ideal simulation, which knows the operator. -/
noncomputable def idρ (dat : Fin N → PD M) (k : Fin N) (r : ℕ) (Aop : Vec M →L[ℝ] Vec M)
    (b : Vec M) (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ × EuclideanSpace ℝ (Fin d) :=
  trueρ h L (Function.update dat k (Aop, if r ≤ j + 1 then b else 0, 0, 0)) 0 x

/-- The simulating algorithm, run on the operator of phase `k`, produces the block-`k` components
of the candidates of the ideal simulation. -/
theorem simAlg_pt (A : RandomFOAlg d Unit) (dat : Fin N → PD M) (k : Fin N) (r : ℕ)
    (Aop : Vec M →L[ℝ] Vec M) (hA : ∀ x y, inner ℝ (Aop x) y = inner ℝ x (Aop y)) (b : Vec M)
    (n : ℕ) :
    (simAlg h L A dat k r).pt r Aop b n =
      bproj h k (gcand A (gtr A (idρ h L dat k r Aop b)) n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    show bproj h k (gcand A (gtr A (mvρ h L dat k r
      (extv ((simAlg h L A dat k r).ans r Aop b n)) (gateVec r n b))) n) = _
    refine congrArg (bproj h k) ?_
    refine gcand_congr A fun j hj hjb => ?_
    refine (gtr_congr A (idρ h L dat k r Aop b) (mvρ h L dat k r
      (extv ((simAlg h L A dat k r).ans r Aop b n)) (gateVec r n b)) (min n A.budget) ?_ j
      (le_min hj hjb)).symm
    intro j' hj'
    have hj'n : j' < n := lt_of_lt_of_le hj' (min_le_left _ _)
    have hj'b : j' < A.budget := lt_of_lt_of_le hj' (min_le_right _ _)
    have h1 : extv ((simAlg h L A dat k r).ans r Aop b n) j' =
        Aop (bproj h k (A.query j' ((), gtr A (idρ h L dat k r Aop b) j'))) := by
      unfold extv
      rw [dif_pos hj'n, MVAlg.ans_apply, ih j' hj'n]
      unfold gcand
      rw [if_pos hj'b]
    have h2 : (if r ≤ j' + 1 then gateVec r n b else 0) = (if r ≤ j' + 1 then b else 0) := by
      by_cases hr : r ≤ j' + 1
      · rw [if_pos hr, if_pos hr]
        unfold gateVec
        rw [if_pos (by omega)]
      · rw [if_neg hr, if_neg hr]
    show idρ h L dat k r Aop b j' _ =
      simResp h L dat k _ (extv ((simAlg h L A dat k r).ans r Aop b n) j')
        (if r ≤ j' + 1 then gateVec r n b else 0)
    rw [h1, h2, simResp_eq h L dat k Aop hA]
    rfl

/-- Before phase `k` is hit, the true transcript coincides with the ideal simulation. -/
theorem true_eq_ideal (A : RandomFOAlg d Unit) (dat : Fin N → PD M) (k : Fin N) (r m : ℕ)
    (hm : m ≤ A.budget)
    (hnohit : ∀ j, j < m →
      2 < ‖bproj h k (gcand A (gtr A (trueρ h L dat)) j) - (dat k).2.2.1‖)
    (hprev : ∀ j, j + 1 < r → j < m → (k : ℕ) ≠ 0 ∧
      2 < ‖bproj h (predF k) (gcand A (gtr A (trueρ h L dat)) j) - (dat (predF k)).2.2.1‖) :
    ∀ j, j ≤ m → gtr A (trueρ h L dat) j = gtr A (idρ h L dat k r (dat k).1 (dat k).2.1) j := by
  refine gtr_congr A _ _ m ?_
  intro j hj
  have hjb : j < A.budget := lt_of_lt_of_le hj hm
  have hx : gcand A (gtr A (trueρ h L dat)) j = A.query j ((), gtr A (trueρ h L dat) j) := by
    unfold gcand
    rw [if_pos hjb]
  have e1 : chain h L dat =ᶠ[𝓝 (A.query j ((), gtr A (trueρ h L dat) j))]
      chain h L (Function.update dat k ((dat k).1, (dat k).2.1, 0, 0)) := by
    refine chain_eventuallyEq_gate_off h L dat k _ ?_
    have := hnohit j hj
    rwa [hx] at this
  have e : chain h L dat =ᶠ[𝓝 (A.query j ((), gtr A (trueρ h L dat) j))]
      chain h L (Function.update dat k
        ((dat k).1, if r ≤ j + 1 then (dat k).2.1 else 0, 0, 0)) := by
    by_cases hr : r ≤ j + 1
    · rw [if_pos hr]
      exact e1
    · rw [if_neg hr]
      obtain ⟨hk, hp⟩ := hprev j (by omega) hj
      rw [hx] at hp
      have hne : predF k ≠ k := by
        intro hc
        have := congrArg (fun s : Fin N => (s : ℕ)) hc
        simp only [predF_val] at this
        omega
      have e2 := chain_eventuallyEq_forcing_off h L
        (Function.update dat k ((dat k).1, (dat k).2.1, 0, 0)) k hk
        (A.query j ((), gtr A (trueρ h L dat) j))
        (by rw [Function.update_of_ne hne]; exact hp) 0
      rw [Function.update_self, Function.update_idem] at e2
      exact e1.trans e2
  show trueρ h L dat j _ = idρ h L dat k r (dat k).1 (dat k).2.1 j _
  exact Prod.ext e.eq_of_nhds (gradient_eq_of_eventuallyEq e)

/-- **The simulation theorem.** If phase `k` is first hit by candidate `m`, and the previous
phase is not hit before candidate `r - 1`, then the simulating matrix-vector algorithm with
disclosure index `r` is within distance `3` of the centre of phase `k` at step `m`. -/
theorem sim_main (A : RandomFOAlg d Unit) (dat : Fin N → PD M) (k : Fin N) (r m : ℕ)
    (hA : ∀ x y, inner ℝ ((dat k).1 x) y = inner ℝ x ((dat k).1 y)) (hm : m ≤ A.budget)
    (hhit : ‖bproj h k (gcand A (gtr A (trueρ h L dat)) m) - (dat k).2.2.1‖ < 3)
    (hnohit : ∀ j, j < m →
      2 < ‖bproj h k (gcand A (gtr A (trueρ h L dat)) j) - (dat k).2.2.1‖)
    (hprev : ∀ j, j + 1 < r → j < m → (k : ℕ) ≠ 0 ∧
      2 < ‖bproj h (predF k) (gcand A (gtr A (trueρ h L dat)) j) - (dat (predF k)).2.2.1‖) :
    ‖(simAlg h L A dat k r).pt r (dat k).1 (dat k).2.1 m - (dat k).2.2.1‖ < 3 := by
  rw [simAlg_pt h L A dat k r (dat k).1 hA (dat k).2.1 m]
  have e : gcand A (gtr A (idρ h L dat k r (dat k).1 (dat k).2.1)) m =
      gcand A (gtr A (trueρ h L dat)) m :=
    gcand_congr A fun j hj _ => (true_eq_ideal h L A dat k r m hm hnohit hprev j hj).symm
  rw [e]
  exact hhit

end sim

end HOTrap.DIC

/-!
# The probability that a first-order algorithm solves the chain

Sequential argument: if the output is a near-stationary point then every phase is hit, so some
phase is hit at most `t - 1` candidates after the previous one; each such event is contained in a
single-phase event of a simulating matrix-vector algorithm.
-/

namespace HOTrap.DIC

open MeasureTheory ProbabilityTheory HOTrap.Supplement
open scoped ENNReal

variable {N M d : ℕ}

/-- If all the hitting times are at most `N t - 1`, some phase is hit less than `t` candidates
after the hitting time of the previous phase. -/
theorem pigeon {N t : ℕ} (hN : 1 ≤ N) (τ : Fin N → ℕ) (hτ : ∀ k, τ k + 1 ≤ N * t) :
    ∃ k : Fin N, τ k + 1 ≤ (if (k : ℕ) = 0 then 0 else τ (predF k) + 1) + t := by
  by_contra hcon
  push Not at hcon
  have key : ∀ j (hj : j < N), (j + 1) * (t + 1) ≤ τ ⟨j, hj⟩ + 1 := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h2 := hcon ⟨0, hj⟩
      rw [if_pos rfl] at h2
      omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hcon ⟨j + 1, hj⟩
      have e : predF (⟨j + 1, hj⟩ : Fin N) = ⟨j, by omega⟩ := Fin.ext (by simp [predF_val])
      rw [if_neg (by simp), e] at h2
      have h3 : (j + 1 + 1) * (t + 1) = (j + 1) * (t + 1) + (t + 1) := by ring
      omega
  have h3 := key (N - 1) (by omega)
  have h4 := hτ ⟨N - 1, by omega⟩
  have h5 : N - 1 + 1 = N := by omega
  rw [h5] at h3
  have h6 : N * (t + 1) = N * t + N := by ring
  omega

section prob

variable (h : N * M ≤ d) (L : ℝ) {t : ℕ} (blk : Fin M → Fin 2 ⊕ Fin t)

/-- The chain data of a vector of instances. -/
noncomputable def datOf (θ : Fin N → PInst M) : Fin N → PD M :=
  fun s => (instA (fun i => node t (blk i)) (θ s), instb 120 (θ s),
    instx (fun i => node t (blk i)) 120 (θ s), 1)

theorem measurable_datOf :
    Measurable (datOf blk : (Fin N → PInst M) → Fin N → PD M) := by
  refine measurable_pi_lambda _ fun s => ?_
  have hs : Measurable fun θ : Fin N → PInst M => θ s := measurable_pi_apply s
  exact ((measurable_instA_op _).comp hs).prodMk (((measurable_instb 120).comp hs).prodMk
    (((measurable_instx _ 120).comp hs).prodMk measurable_const))

theorem datOf_update (θ : Fin N → PInst M) (k : Fin N) (ω : PInst M) :
    datOf blk (Function.update θ k ω) =
      Function.update (datOf blk θ) k (instA (fun i => node t (blk i)) ω, instb 120 ω,
        instx (fun i => node t (blk i)) 120 ω, 1) := by
  funext s
  by_cases hs : s = k
  · subst hs
    simp [datOf]
  · simp [datOf, Function.update_of_ne hs]

/-- Candidate `i` of the run of `A` on the chain of `θ`. -/
noncomputable def tcand (A : RandomFOAlg d Unit) (θ : Fin N → PInst M) (i : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  gcand A (gtr A (trueρ h L (datOf blk θ))) i

theorem measurable_tcand (A : RandomFOAlg d Unit) (i : ℕ) :
    Measurable fun θ : Fin N → PInst M => tcand h L blk A θ i := by
  unfold tcand
  refine measurable_gcand A (fun θ : Fin N → PInst M => trueρ h L (datOf blk θ)) (fun j => ?_) i
  have hd : Measurable fun q : (Fin N → PInst M) × EuclideanSpace ℝ (Fin d) =>
      (datOf blk q.1, q.2) := ((measurable_datOf blk).comp measurable_fst).prodMk measurable_snd
  have h1 := (continuous_chain (N := N) (M := M) h L).measurable.comp hd
  have h2 := (measurable_gradient_chain (N := N) (M := M) h L).comp hd
  exact h1.prodMk h2

/-- The set of instance vectors for which candidate `i` hits phase `k`. -/
def hitS (A : RandomFOAlg d Unit) (k : Fin N) (i : ℕ) : Set (Fin N → PInst M) :=
  {θ | ‖bproj h k (tcand h L blk A θ i) - instx (fun i => node t (blk i)) 120 (θ k)‖ < 3}

theorem measurableSet_hitS (A : RandomFOAlg d Unit) (k : Fin N) (i : ℕ) :
    MeasurableSet (hitS h L blk A k i) := by
  have h1 : Measurable fun θ : Fin N → PInst M => bproj h k (tcand h L blk A θ i) :=
    (bproj h k).continuous.measurable.comp (measurable_tcand h L blk A i)
  have h2 : Measurable fun θ : Fin N → PInst M =>
      instx (fun i => node t (blk i)) 120 (θ k) :=
    (measurable_instx _ 120).comp (measurable_pi_apply k)
  exact measurableSet_lt (measurable_norm.comp (h1.sub h2)) measurable_const

/-- The event that phase `k` is first hit by candidate `m` while the previous phase is not hit
before candidate `r - 1`. -/
def evE (A : RandomFOAlg d Unit) (k : Fin N) (r m : ℕ) : Set (Fin N → PInst M) :=
  {θ | θ ∈ hitS h L blk A k m ∧ (∀ j, j < m → θ ∉ hitS h L blk A k j) ∧
    (∀ j, j + 1 < r → (k : ℕ) ≠ 0 ∧ θ ∉ hitS h L blk A (predF k) j)}

theorem measurableSet_evE (A : RandomFOAlg d Unit) (k : Fin N) (r m : ℕ) :
    MeasurableSet (evE h L blk A k r m) := by
  have h1 : MeasurableSet {θ : Fin N → PInst M | ∀ j, j < m → θ ∉ hitS h L blk A k j} := by
    have e : {θ : Fin N → PInst M | ∀ j, j < m → θ ∉ hitS h L blk A k j} =
        ⋂ j, {θ | j < m → θ ∉ hitS h L blk A k j} := by
      ext θ; simp
    rw [e]
    refine MeasurableSet.iInter fun j => ?_
    by_cases hj : j < m
    · have e2 : {θ : Fin N → PInst M | j < m → θ ∉ hitS h L blk A k j} =
          (hitS h L blk A k j)ᶜ := by
        ext θ
        simp [hj]
      rw [e2]
      exact (measurableSet_hitS h L blk A k j).compl
    · have e2 : {θ : Fin N → PInst M | j < m → θ ∉ hitS h L blk A k j} = Set.univ := by
        ext θ
        simp [hj]
      rw [e2]
      exact MeasurableSet.univ
  have h2 : MeasurableSet {θ : Fin N → PInst M |
      ∀ j, j + 1 < r → (k : ℕ) ≠ 0 ∧ θ ∉ hitS h L blk A (predF k) j} := by
    have e : {θ : Fin N → PInst M |
        ∀ j, j + 1 < r → (k : ℕ) ≠ 0 ∧ θ ∉ hitS h L blk A (predF k) j} =
        ⋂ j, {θ | j + 1 < r → (k : ℕ) ≠ 0 ∧ θ ∉ hitS h L blk A (predF k) j} := by
      ext θ; simp
    rw [e]
    refine MeasurableSet.iInter fun j => ?_
    by_cases hj : j + 1 < r
    · by_cases hk : (k : ℕ) = 0
      · have e2 : {θ : Fin N → PInst M |
            j + 1 < r → (k : ℕ) ≠ 0 ∧ θ ∉ hitS h L blk A (predF k) j} = ∅ := by
          ext θ
          simp [hj, hk]
        rw [e2]
        exact MeasurableSet.empty
      · have e2 : {θ : Fin N → PInst M |
            j + 1 < r → (k : ℕ) ≠ 0 ∧ θ ∉ hitS h L blk A (predF k) j} =
            (hitS h L blk A (predF k) j)ᶜ := by
          ext θ
          simp [hj, hk]
        rw [e2]
        exact (measurableSet_hitS h L blk A (predF k) j).compl
    · have e2 : {θ : Fin N → PInst M |
          j + 1 < r → (k : ℕ) ≠ 0 ∧ θ ∉ hitS h L blk A (predF k) j} = Set.univ := by
        ext θ
        simp [hj]
      rw [e2]
      exact MeasurableSet.univ
  exact (measurableSet_hitS h L blk A k m).inter (h1.inter h2)

/-- The single-phase failure bound. -/
noncomputable def eps0 (M : ℕ) {t : ℕ} (dd : Fin 2 ⊕ Fin t → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(M : ℝ) / 8)) + ∑ x, ENNReal.ofReal (Real.exp (-(dd x : ℝ) / 16))

/-- A fibre of the event over the instance of phase `k` is contained in a single-phase event of
the simulating matrix-vector algorithm. -/
theorem evE_fiber (A : RandomFOAlg d Unit) (k : Fin N) (r m : ℕ) (hm : m ≤ A.budget)
    (θ : Fin N → PInst M) :
    {ω : PInst M | Function.update θ k ω ∈ evE h L blk A k r m} ⊆
      {ω | ‖(simAlg h L A (datOf blk θ) k r).pt r (instA (fun i => node t (blk i)) ω)
        (instb 120 ω) m - instx (fun i => node t (blk i)) 120 ω‖ < 3} := by
  intro ω hω
  obtain ⟨hhit, hno, hprev⟩ := hω
  have hθk : Function.update θ k ω k = ω := Function.update_self k ω θ
  have e1 : simAlg h L A (datOf blk (Function.update θ k ω)) k r =
      simAlg h L A (datOf blk θ) k r := by
    rw [datOf_update, simAlg_update]
  have key := sim_main h L A (datOf blk (Function.update θ k ω)) k r m
    (fun x y => opU_symm _ _ x y) hm hhit
    (fun j hj => by
      have h1 : ¬ ‖bproj h k (tcand h L blk A (Function.update θ k ω) j) -
          instx (fun i => node t (blk i)) 120 (Function.update θ k ω k)‖ < 3 := hno j hj
      have h2 := not_lt.1 h1
      show 2 < ‖bproj h k (tcand h L blk A (Function.update θ k ω) j) -
          instx (fun i => node t (blk i)) 120 (Function.update θ k ω k)‖
      linarith)
    (fun j hj _ => by
      obtain ⟨hk0, h1⟩ := hprev j hj
      have h1' : ¬ ‖bproj h (predF k) (tcand h L blk A (Function.update θ k ω) j) -
          instx (fun i => node t (blk i)) 120 (Function.update θ k ω (predF k))‖ < 3 := h1
      have h2 := not_lt.1 h1'
      refine ⟨hk0, ?_⟩
      show 2 < ‖bproj h (predF k) (tcand h L blk A (Function.update θ k ω) j) -
          instx (fun i => node t (blk i)) 120 (Function.update θ k ω (predF k))‖
      linarith)
  have key' : ‖(simAlg h L A (datOf blk (Function.update θ k ω)) k r).pt r
      (instA (fun i => node t (blk i)) (Function.update θ k ω k))
      (instb 120 (Function.update θ k ω k)) m -
      instx (fun i => node t (blk i)) 120 (Function.update θ k ω k)‖ < 3 := key
  rw [e1, hθk] at key'
  exact key'

/-- **The bound for one event.** -/
theorem evE_bound (dd : Fin 2 ⊕ Fin t → ℕ) {K : ℕ} (hM : 0 < M) (hKM : K ≤ M)
    (hdd : ∀ x, dd x + K ≤ Fintype.card {i : Fin M // blk i = x})
    (hw0 : ∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a))
    (hw1 : ∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i))
    (A : RandomFOAlg d Unit) (k : Fin N) (r m : ℕ) (hrm : m ≤ r + t) (hm : m ≤ A.budget)
    (hK : 3 * m + 2 ≤ K) :
    Measure.pi (fun _ : Fin N => phaseLaw M) (evE h L blk A k r m) ≤ eps0 M dd := by
  have hE := measurableSet_evE h L blk A k r m
  have hf : Measurable ((evE h L blk A k r m).indicator (1 : (Fin N → PInst M) → ℝ≥0∞)) :=
    measurable_one.indicator hE
  rw [← lintegral_indicator_one hE,
    lintegral_eq_lmarginal_univ (fun _ : Fin N => PInst.mk (1 : Orth M) (0 : Vec M)),
    lmarginal_erase' _ hf (Finset.mem_univ k)]
  refine le_trans (lmarginal_mono (g := fun _ => eps0 M dd) ?_ _) ?_
  · intro θ
    show ∫⁻ ω, (evE h L blk A k r m).indicator 1 (Function.update θ k ω) ∂phaseLaw M ≤ eps0 M dd
    have hpre : MeasurableSet {ω : PInst M | Function.update θ k ω ∈ evE h L blk A k r m} :=
      (measurable_update θ (a := k)) hE
    have e : ∫⁻ ω, (evE h L blk A k r m).indicator 1 (Function.update θ k ω) ∂phaseLaw M =
        phaseLaw M {ω | Function.update θ k ω ∈ evE h L blk A k r m} := by
      rw [← lintegral_indicator_one hpre]
      rfl
    rw [e]
    exact (measure_mono (evE_fiber h L blk A k r m hm θ)).trans
      (single_phase blk dd hM hKM hdd hw0 hw1 _ r m hrm hK)
  · show ∫⁻ _y, eps0 M dd ∂_ ≤ eps0 M dd
    rw [lintegral_const, measure_univ, mul_one]

/-- **The sequential covering.** -/
theorem good_subset
    (hcert : ∀ (θ : Fin N → PInst M) (x : EuclideanSpace ℝ (Fin d)),
      ‖gradient (chain h L (datOf blk θ)) x‖ ≤ 1 →
      ∀ s, ‖bproj h s x - instx (fun i => node t (blk i)) 120 (θ s)‖ ≤ 1)
    (A : RandomFOAlg d Unit) (hN : 1 ≤ N) (hbud : A.budget + 1 ≤ N * t) :
    {θ : Fin N → PInst M | ‖gradient (chain h L (datOf blk θ))
        (A.run (chain h L (datOf blk θ)) ())‖ ≤ 1} ⊆
      ⋃ k : Fin N, ⋃ r ∈ Finset.range (N * t + 1), ⋃ m ∈ Finset.range (N * t),
        {θ | (m + 1 ≤ r + t ∧ m ≤ A.budget) ∧ θ ∈ evE h L blk A k r m} := by
  intro θ hθ
  have hrun : A.run (chain h L (datOf blk θ)) () = tcand h L blk A θ A.budget :=
    run_eq_gcand A _
  have hall : ∀ s, θ ∈ hitS h L blk A s A.budget := by
    intro s
    have h1 := hcert θ _ hθ s
    show ‖bproj h s (tcand h L blk A θ A.budget) -
      instx (fun i => node t (blk i)) 120 (θ s)‖ < 3
    rw [← hrun]
    linarith
  classical
  let τ : Fin N → ℕ := fun s =>
    Nat.find (⟨A.budget, hall s⟩ : ∃ i, θ ∈ hitS h L blk A s i)
  have hτle : ∀ s, τ s ≤ A.budget := fun s => Nat.find_min' _ (hall s)
  have hτhit : ∀ s, θ ∈ hitS h L blk A s (τ s) :=
    fun s => Nat.find_spec (⟨A.budget, hall s⟩ : ∃ i, θ ∈ hitS h L blk A s i)
  have hτmin : ∀ s j, j < τ s → θ ∉ hitS h L blk A s j := fun s j hj => Nat.find_min _ hj
  obtain ⟨k, hk⟩ := pigeon (t := t) hN τ (fun s => by have := hτle s; omega)
  refine Set.mem_iUnion.2 ⟨k, Set.mem_iUnion₂.2
    ⟨if (k : ℕ) = 0 then 0 else τ (predF k) + 1, ?_, Set.mem_iUnion₂.2 ⟨τ k, ?_, ?_⟩⟩⟩
  · rw [Finset.mem_range]
    split_ifs
    · omega
    · have := hτle (predF k)
      omega
  · rw [Finset.mem_range]
    have := hτle k
    omega
  · refine ⟨⟨hk, hτle k⟩, hτhit k, hτmin k, ?_⟩
    intro j hj
    by_cases hk0 : (k : ℕ) = 0
    · rw [if_pos hk0] at hj
      omega
    · rw [if_neg hk0] at hj
      exact ⟨hk0, hτmin (predF k) j (by omega)⟩

/-- **The core bound** for the normalised chain. -/
theorem core_bound (dd : Fin 2 ⊕ Fin t → ℕ) {K : ℕ} (hM : 0 < M) (hKM : K ≤ M)
    (hdd : ∀ x, dd x + K ≤ Fintype.card {i : Fin M // blk i = x})
    (hw0 : ∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a))
    (hw1 : ∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i))
    (hcert : ∀ (θ : Fin N → PInst M) (x : EuclideanSpace ℝ (Fin d)),
      ‖gradient (chain h L (datOf blk θ)) x‖ ≤ 1 →
      ∀ s, ‖bproj h s x - instx (fun i => node t (blk i)) 120 (θ s)‖ ≤ 1)
    (A : RandomFOAlg d Unit) (hN : 1 ≤ N) (hbud : A.budget + 1 ≤ N * t)
    (hK : 3 * (N * t) ≤ K) :
    Measure.pi (fun _ : Fin N => phaseLaw M)
        {θ : Fin N → PInst M | ‖gradient (chain h L (datOf blk θ))
          (A.run (chain h L (datOf blk θ)) ())‖ ≤ 1} ≤
      ((N * (N * t + 1) * (N * t) : ℕ) : ℝ≥0∞) * eps0 M dd := by
  refine (measure_mono (good_subset h L blk hcert A hN hbud)).trans ?_
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have hterm : ∀ (k : Fin N) (r m : ℕ), Measure.pi (fun _ : Fin N => phaseLaw M)
      {θ : Fin N → PInst M | (m + 1 ≤ r + t ∧ m ≤ A.budget) ∧ θ ∈ evE h L blk A k r m} ≤
      eps0 M dd := by
    intro k r m
    by_cases hc : m + 1 ≤ r + t ∧ m ≤ A.budget
    · exact (measure_mono (fun θ hθ => hθ.2)).trans
        (evE_bound h L blk dd hM hKM hdd hw0 hw1 A k r m (by omega) hc.2 (by omega))
    · have e : {θ : Fin N → PInst M |
          (m + 1 ≤ r + t ∧ m ≤ A.budget) ∧ θ ∈ evE h L blk A k r m} = ∅ := by
        exact Set.eq_empty_of_forall_notMem fun θ hh => hc hh.1
      rw [e, measure_empty]
      exact zero_le
  calc ∑ k : Fin N, Measure.pi (fun _ : Fin N => phaseLaw M)
        (⋃ r ∈ Finset.range (N * t + 1), ⋃ m ∈ Finset.range (N * t),
          {θ : Fin N → PInst M | (m + 1 ≤ r + t ∧ m ≤ A.budget) ∧ θ ∈ evE h L blk A k r m})
      ≤ ∑ _k : Fin N, ∑ _r ∈ Finset.range (N * t + 1), ∑ _m ∈ Finset.range (N * t),
          eps0 M dd := by
        refine Finset.sum_le_sum fun k _ => (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun r _ => (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun m _ => hterm k r m))
    _ = ((N * (N * t + 1) * (N * t) : ℕ) : ℝ≥0∞) * eps0 M dd := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
          nsmul_eq_mul]
        push_cast
        ring

end prob

end HOTrap.DIC

/-!
# The delayed-information chain: final assembly
-/

namespace HOTrap.DIC

open MeasureTheory HOTrap.Supplement
open scoped ENNReal

variable {N M d t : ℕ}

/-- The data of a vector of instances are admissible. -/
theorem adm_datOf (blk : Fin M → Fin 2 ⊕ Fin t) {κ : ℝ} (hκ4 : 4 ≤ κ)
    (hκt : 16 * (t : ℝ) ^ 2 ≤ κ) (θ : Fin N → PInst M) (s : Fin N) :
    Adm κ 120 (datOf blk θ s) := by
  unfold Adm
  refine ⟨fun x y => opU_symm _ _ x y,
    fun z => norm_sq_le_inner_opU (fun i => one_le_node t _) _ z,
    fun z => norm_opU_le (fun i => le_trans zero_le_one (one_le_node t _))
      (fun i => (node_le t _).trans (max_le hκ4 hκt)) (by linarith) _ z,
    norm_instb_le (by norm_num) _, instA_instx (fun i => ?_) 120 (θ s), rfl⟩
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_node t _))

theorem scale_one {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) : ε ^ 2 / μ * (μ / ε) = ε := by
  rw [div_mul_div_comm, div_eq_iff (by positivity)]
  ring

theorem scale_two {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) : ε ^ 2 / μ * (μ / ε) ^ 2 = μ := by
  rw [div_pow, div_mul_div_comm, div_eq_iff (by positivity)]
  ring

theorem scale_high {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) {p : ℕ} (hp : 1 ≤ p) (C : ℝ) :
    ε ^ 2 / μ * (μ / ε) ^ (p + 1) * C = C * μ ^ p / ε ^ (p - 1) := by
  have h3 : ε ^ (p + 1) = ε ^ (p - 1) * ε ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [div_pow, h3, pow_succ μ p, div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem union_num {n T : ℝ} (hn : 1 ≤ n) (hT : 1 ≤ T) :
    n * (T + 1) * T * (1 / (12 * n * T * (T + 2))) ≤ 1 / 12 := by
  have hn0 : 0 < n := by linarith
  have hT0 : 0 < T := by linarith
  have hnT : 0 < n * T := mul_pos hn0 hT0
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- The rescaled chain. -/
noncomputable def schain (h : N * M ≤ d) (L a c : ℝ) (blk : Fin M → Fin 2 ⊕ Fin t)
    (θ : Fin N → PInst M) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  a * chain h L (datOf blk θ) (c • x)

theorem schain_eq (h : N * M ≤ d) (L a c : ℝ) (blk : Fin M → Fin 2 ⊕ Fin t)
    (θ : Fin N → PInst M) :
    schain h L a c blk θ = fun x => a * chain h L (datOf blk θ) (c • x) := rfl

theorem measurable_schain (h : N * M ≤ d) (L a c : ℝ) (blk : Fin M → Fin 2 ⊕ Fin t) :
    Measurable fun q : (Fin N → PInst M) × EuclideanSpace ℝ (Fin d) =>
      schain h L a c blk q.1 q.2 := by
  have hpair : Measurable fun q : (Fin N → PInst M) × EuclideanSpace ℝ (Fin d) =>
      (datOf blk q.1, c • q.2) :=
    ((measurable_datOf blk).comp measurable_fst).prodMk (measurable_snd.const_smul c)
  have := ((continuous_chain (N := N) (M := M) h L).measurable.comp hpair).const_mul a
  exact this

theorem gradient_schain (h : N * M ≤ d) (L a c : ℝ) (blk : Fin M → Fin 2 ⊕ Fin t)
    (θ : Fin N → PInst M) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (schain h L a c blk θ) x =
      (a * c) • gradient (chain h L (datOf blk θ)) (c • x) := by
  rw [schain_eq]
  exact gradient_scale a c ((chain_contDiff h L (datOf blk θ)).differentiable (by simp)) x

theorem measurable_gradient_schain (h : N * M ≤ d) (L a c : ℝ)
    (blk : Fin M → Fin 2 ⊕ Fin t) :
    Measurable fun q : (Fin N → PInst M) × EuclideanSpace ℝ (Fin d) =>
      gradient (schain h L a c blk q.1) q.2 := by
  have hpair : Measurable fun q : (Fin N → PInst M) × EuclideanSpace ℝ (Fin d) =>
      (datOf blk q.1, c • q.2) :=
    ((measurable_datOf blk).comp measurable_fst).prodMk (measurable_snd.const_smul c)
  have h2 : Measurable fun q : (Fin N → PInst M) × EuclideanSpace ℝ (Fin d) =>
      (a * c) • gradient (chain h L (datOf blk q.1)) (c • q.2) := by
    have := ((measurable_gradient_chain (N := N) (M := M) h L).comp hpair).const_smul (a * c)
    exact this
  have e : (fun q : (Fin N → PInst M) × EuclideanSpace ℝ (Fin d) =>
      gradient (schain h L a c blk q.1) q.2) =
      fun q => (a * c) • gradient (chain h L (datOf blk q.1)) (c • q.2) := by
    funext q
    exact gradient_schain h L a c blk q.1 q.2
  rw [e]
  exact h2

theorem schain_contDiff (h : N * M ≤ d) (L a c : ℝ) (blk : Fin M → Fin 2 ⊕ Fin t)
    (θ : Fin N → PInst M) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (schain h L a c blk θ) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chain h L (datOf blk θ)) :=
    chain_contDiff h L (datOf blk θ)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin d) => c • x) := contDiff_id.const_smul c
  have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin d) => a * chain h L (datOf blk θ) (c • x)) :=
    contDiff_const.mul (h1.comp h2)
  exact h3

section props

variable (h : N * M ≤ d) {L : ℝ} (hL : 0 < L) (blk : Fin M → Fin 2 ⊕ Fin t) {κ ε μ : ℝ}
  (hε : 0 < ε) (hμ : 0 < μ) (θ : Fin N → PInst M) (hadm : ∀ s, Adm κ 120 (datOf blk θ s))

include hL hε hμ hadm

theorem schain_lower (x : EuclideanSpace ℝ (Fin d)) :
    μ / 2 * ‖x‖ ^ 2 ≤ schain h L (ε ^ 2 / μ) (μ / ε) blk θ x := by
  have h1 := chain_ge h hL hadm ((μ / ε) • x)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < μ / ε), mul_pow] at h1
  have h2 : (0 : ℝ) ≤ ε ^ 2 / μ := by positivity
  have e : ε ^ 2 / μ * (1 / 2 * ((μ / ε) ^ 2 * ‖x‖ ^ 2)) = μ / 2 * ‖x‖ ^ 2 := by
    have h3 := scale_two hε hμ
    calc ε ^ 2 / μ * (1 / 2 * ((μ / ε) ^ 2 * ‖x‖ ^ 2))
        = (ε ^ 2 / μ * (μ / ε) ^ 2) / 2 * ‖x‖ ^ 2 := by ring
      _ = μ / 2 * ‖x‖ ^ 2 := by rw [h3]
  rw [← e]
  exact mul_le_mul_of_nonneg_left h1 h2

theorem schain_coercive : IsCoercive (schain h L (ε ^ 2 / μ) (μ / ε) blk θ) := by
  intro B
  refine ⟨max 1 (2 * B / μ), le_trans zero_le_one (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : 1 ≤ ‖x‖ := le_trans (le_max_left _ _) hx
  have hx2 : 2 * B / μ ≤ ‖x‖ := le_trans (le_max_right _ _) hx
  have hx3 : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
  have hx4 : 2 * B ≤ ‖x‖ * μ := (div_le_iff₀ hμ).1 hx2
  calc B ≤ μ / 2 * ‖x‖ := by linarith
    _ ≤ μ / 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hx3 (by positivity)
    _ ≤ _ := schain_lower h hL blk hε hμ θ hadm x

theorem schain_nonneg (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ schain h L (ε ^ 2 / μ) (μ / ε) blk θ x :=
  le_trans (by positivity) (schain_lower h hL blk hε hμ θ hadm x)

theorem schain_gap (y : EuclideanSpace ℝ (Fin d)) :
    schain h L (ε ^ 2 / μ) (μ / ε) blk θ 0 - schain h L (ε ^ 2 / μ) (μ / ε) blk θ y ≤
      4 * L * (N : ℝ) * ε ^ 2 / μ := by
  have h0 : schain h L (ε ^ 2 / μ) (μ / ε) blk θ 0 =
      ε ^ 2 / μ * chain h L (datOf blk θ) 0 := by
    show ε ^ 2 / μ * chain h L (datOf blk θ) ((μ / ε) • (0 : EuclideanSpace ℝ (Fin d))) = _
    rw [smul_zero]
  have h1 := chain_zero_le h hL hadm
  have h2 := schain_nonneg h hL blk hε hμ θ hadm y
  have h3 : ε ^ 2 / μ * chain h L (datOf blk θ) 0 ≤ ε ^ 2 / μ * (4 * L * N) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : ε ^ 2 / μ * (4 * L * N) = 4 * L * (N : ℝ) * ε ^ 2 / μ := by ring
  rw [h0]
  linarith

end props

theorem schain_holder_one (h : N * M ≤ d) (L : ℝ) (blk : Fin M → Fin 2 ⊕ Fin t) {κ C ε μ : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (θ : Fin N → PInst M)
    (hg : HolderClass 1 1 (κ + C) (chain h L (datOf blk θ))) :
    HolderClass 1 1 (κ * μ + C * μ) (schain h L (ε ^ 2 / μ) (μ / ε) blk θ) := by
  have h1 := holderClass_scale (a := ε ^ 2 / μ) (c := μ / ε) (by positivity) (by positivity) hg
  have e : ε ^ 2 / μ * (μ / ε) ^ (1 + 1) * (κ + C) = κ * μ + C * μ := by
    have h2 : (1 + 1 : ℕ) = 2 := rfl
    rw [h2, scale_two hε hμ]
    ring
  rw [e] at h1
  exact h1

theorem schain_holder_high (h : N * M ≤ d) (L : ℝ) (blk : Fin M → Fin 2 ⊕ Fin t) {C ε μ : ℝ}
    (hε : 0 < ε) (hμ : 0 < μ) (θ : Fin N → PInst M) {p : ℕ} (hp : 1 ≤ p)
    (hg : HolderClass p 1 C (chain h L (datOf blk θ))) :
    HolderClass p 1 (C * μ ^ p / ε ^ (p - 1)) (schain h L (ε ^ 2 / μ) (μ / ε) blk θ) := by
  have h1 := holderClass_scale (a := ε ^ 2 / μ) (c := μ / ε) (by positivity) (by positivity) hg
  rw [scale_high hε hμ hp C] at h1
  exact h1

/-- **The failure probability of the rescaled chain.** -/
theorem schain_prob (h : N * M ≤ d) (L : ℝ) (blk : Fin M → Fin 2 ⊕ Fin t)
    (dd : Fin 2 ⊕ Fin t → ℕ) (hM : 0 < M) (hKM : 3 * (N * t) ≤ M)
    (hdd : ∀ x, dd x + 3 * (N * t) ≤ Fintype.card {i : Fin M // blk i = x})
    (hw0 : ∀ a : Fin 2, (M : ℝ) / 16 ≤ dd (Sum.inl a))
    (hw1 : ∀ i : Fin t, (M : ℝ) / (32 * ((i : ℝ) + 1) ^ 2) ≤ dd (Sum.inr i))
    (hcert : ∀ (θ : Fin N → PInst M) (x : EuclideanSpace ℝ (Fin d)),
      ‖gradient (chain h L (datOf blk θ)) x‖ ≤ 1 →
      ∀ s, ‖bproj h s x - instx (fun i => node t (blk i)) 120 (θ s)‖ ≤ 1)
    (htail : Real.exp (-(M : ℝ) / 8) + ∑ x, Real.exp (-(dd x : ℝ) / 16) ≤
      1 / (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2)))
    (hN : 1 ≤ N) (ht : 1 ≤ t) {a c ε : ℝ} (hac : a * c = ε) (hε : 0 < ε)
    (A : RandomFOAlg d Unit) (hbud : A.budget + 1 ≤ N * t) :
    (Measure.pi fun _ : Fin N => phaseLaw M).real
      {θ | ‖gradient (schain h L a c blk θ) (A.run (schain h L a c blk θ) ())‖ ≤ ε} ≤ 1 / 12 := by
  obtain ⟨A', hA'b, hA'⟩ := exists_scaled_alg a c A
  have hset : {θ : Fin N → PInst M |
      ‖gradient (schain h L a c blk θ) (A.run (schain h L a c blk θ) ())‖ ≤ ε} =
      {θ | ‖gradient (chain h L (datOf blk θ)) (A'.run (chain h L (datOf blk θ)) ())‖ ≤ 1} := by
    ext θ
    have key : gradient (schain h L a c blk θ) (A.run (schain h L a c blk θ) ()) =
        ε • gradient (chain h L (datOf blk θ)) (A'.run (chain h L (datOf blk θ)) ()) := by
      rw [gradient_schain, hac,
        hA' _ ((chain_contDiff h L (datOf blk θ)).differentiable (by simp))]
      rfl
    show ‖gradient (schain h L a c blk θ) (A.run (schain h L a c blk θ) ())‖ ≤ ε ↔
      ‖gradient (chain h L (datOf blk θ)) (A'.run (chain h L (datOf blk θ)) ())‖ ≤ 1
    rw [key, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    constructor
    · intro h1
      by_contra h2
      push Not at h2
      nlinarith
    · intro h1
      nlinarith
  rw [hset]
  have hcore := core_bound h L blk dd hM hKM hdd hw0 hw1 hcert A' hN
    (by rw [hA'b]; exact hbud) le_rfl
  have heps : eps0 M dd ≤ ENNReal.ofReal
      (1 / (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2))) := by
    unfold eps0
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_add (Real.exp_pos _).le
        (Finset.sum_nonneg fun x _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal htail
  have hNT : 1 ≤ N * t := Nat.mul_pos hN ht
  have hfinal : (Measure.pi fun _ : Fin N => phaseLaw M)
      {θ | ‖gradient (chain h L (datOf blk θ)) (A'.run (chain h L (datOf blk θ)) ())‖ ≤ 1} ≤
      ENNReal.ofReal (1 / 12) := by
    refine hcore.trans ?_
    calc ((N * (N * t + 1) * (N * t) : ℕ) : ℝ≥0∞) * eps0 M dd
        ≤ ((N * (N * t + 1) * (N * t) : ℕ) : ℝ≥0∞) * ENNReal.ofReal
          (1 / (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2))) := by
          gcongr
      _ = ENNReal.ofReal (((N * (N * t + 1) * (N * t) : ℕ) : ℝ) *
          (1 / (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2)))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 12) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : ((N * (N * t + 1) * (N * t) : ℕ) : ℝ) =
              (N : ℝ) * (((N * t : ℕ) : ℝ) + 1) * ((N * t : ℕ) : ℝ) := by
            push_cast
            ring
          rw [e]
          exact union_num (by exact_mod_cast hN) (by exact_mod_cast hNT)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hfinal

end HOTrap.DIC

open HOTrap HOTrap.Supplement HOTrap.DIC

theorem solution (p : ℕ) (hp : 2 ≤ p) :
    ∃ Csm Cgap Cp c₀ κ₀ Cdim : ℝ,
      0 < Csm ∧ 0 < Cgap ∧ 0 < Cp ∧ 0 < c₀ ∧ 4 ≤ κ₀ ∧ 0 < Cdim ∧
      ∀ ε μ κ : ℝ, 0 < ε → 0 < μ → κ₀ ≤ κ →
        ∀ N t M d : ℕ, 1 ≤ N → t = ⌊c₀ * Real.sqrt κ⌋₊ → 1 ≤ t →
          Cdim * (((N * t : ℕ) : ℝ) ^ 2 + κ * (((N * t : ℕ) : ℝ) +
            Real.log (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2)))) ≤ (M : ℝ) →
          N * M ≤ d →
          ∃ (Θ : Type) (_ : MeasurableSpace Θ) (ν : MeasureTheory.Measure Θ)
            (_ : MeasureTheory.IsProbabilityMeasure ν)
            (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ),
            Measurable (fun q : Θ × EuclideanSpace ℝ (Fin d) => f q.1 q.2) ∧
            Measurable (fun q : Θ × EuclideanSpace ℝ (Fin d) => gradient (f q.1) q.2) ∧
            (∀ θ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f θ) ∧ IsCoercive (f θ) ∧
              HOTrap.HolderClass 1 1 (κ * μ + Csm * μ) (f θ) ∧
              HOTrap.HolderClass p 1 (Cp * μ ^ p / ε ^ (p - 1)) (f θ) ∧
              (∀ x, 0 ≤ f θ x) ∧
              (∀ y, f θ 0 - f θ y ≤ Cgap * (N : ℝ) * ε ^ 2 / μ)) ∧
            ∀ A : RandomFOAlg d Unit, A.budget + 1 ≤ N * t →
              ν.real {θ | ‖gradient (f θ) (A.run (f θ) ())‖ ≤ ε} ≤ 1 / 12 := by
  obtain ⟨L₀, hL₀, hcert⟩ := chain_certify (B := 120) (by norm_num)
  obtain ⟨Csm, hCsm, hone⟩ := chain_holder_one (L := L₀) (B := 120) hL₀ (by norm_num)
  obtain ⟨Cp, hCp, hhigh⟩ := chain_holder_high (L := L₀) (B := 120) hL₀ (by norm_num) p hp
  refine ⟨Csm, 4 * L₀, Cp, 1 / 4, 16, 64, hCsm, by positivity, hCp, by norm_num, by norm_num,
    by norm_num, ?_⟩
  intro ε μ κ hε hμ hκ N t M d hN ht ht1 hM hd
  have hκ0 : (0 : ℝ) ≤ κ := by linarith
  have hκt : 16 * (t : ℝ) ^ 2 ≤ κ := delay_sq_le hκ0 ht
  have hM' : 64 * (κ * (((N * t : ℕ) : ℝ) +
      Real.log (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2)))) ≤ (M : ℝ) := by
    have h0 : (0 : ℝ) ≤ ((N * t : ℕ) : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hblocks := dim_blocks hN ht1 hκt hM'
  obtain ⟨blk, dd, hdd, hw0, hw1⟩ := exists_blocks (K := 3 * (N * t)) ht1 hblocks
  have htail := dim_tail hN ht1 hκt hM' dd hw0 hw1
  have hKM : 3 * (N * t) + 1 ≤ M := by
    have h1 : 1 ≤ 32 * t ^ 2 := by
      have : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ ht1
      omega
    calc 3 * (N * t) + 1 = 1 * (3 * (N * t) + 1) := (one_mul _).symm
      _ ≤ 32 * t ^ 2 * (3 * (N * t) + 1) := Nat.mul_le_mul_right _ h1
      _ ≤ M := hblocks
  have hadm : ∀ (θ : Fin N → PInst M) (s : Fin N), Adm κ 120 (datOf blk θ s) :=
    fun θ s => adm_datOf blk (by linarith) hκt θ s
  refine ⟨Fin N → PInst M, inferInstance,
    MeasureTheory.Measure.pi (fun _ : Fin N => phaseLaw M), inferInstance,
    schain hd L₀ (ε ^ 2 / μ) (μ / ε) blk, measurable_schain hd L₀ _ _ blk,
    measurable_gradient_schain hd L₀ _ _ blk, fun θ => ⟨schain_contDiff hd L₀ _ _ blk θ,
      schain_coercive hd hL₀ blk hε hμ θ (hadm θ),
      schain_holder_one hd L₀ blk hε hμ θ (hone N M d hd κ (datOf blk θ) hκ0 (hadm θ)),
      schain_holder_high hd L₀ blk hε hμ θ (by omega) (hhigh N M d hd κ (datOf blk θ) (hadm θ)),
      schain_nonneg hd hL₀ blk hε hμ θ (hadm θ), schain_gap hd hL₀ blk hε hμ θ (hadm θ)⟩,
    fun A hA => ?_⟩
  exact schain_prob hd L₀ blk dd (by omega) (by omega) hdd hw0 hw1
    (fun θ x hx s => hcert N M d hd κ (datOf blk θ) (hadm θ) x hx s) htail hN ht1
    (scale_one hε hμ) hε A hA
