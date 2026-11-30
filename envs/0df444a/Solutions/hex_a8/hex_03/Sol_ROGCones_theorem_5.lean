-- Prove2me | solution 1 for ROGCones.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:28:26.037457+00:00
-- url     : https://prove2.me/submissions/4d24c77d-edb5-40af-8164-3af0bde83e13

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open Matrix
namespace ROGCones

/-- **Theorem 5 (Dines [13]) — without a nontrivial PSD combination, the joint image of two
quadratic forms is the whole plane.**
Argue, Kılınç-Karzan & Wang, arXiv:2007.07433v2, Theorem 5 (Dines [13]), p.17: "Let M₁, M₂ ∈ Sⁿ
and suppose that for all (α₁, α₂) ≠ (0, 0), we have α₁M₁+α₂M₂ ∉ Sⁿ₊. Then,
{(x⊤M₁x, x⊤M₂x) ∈ ℝ² : x ∈ ℝⁿ} = ℝ², i.e., for every y ∈ ℝ², there exists an x ∈ ℝⁿ such that
x⊤M₁x = y₁ and x⊤M₂x = y₂."

**Formalization Note.** ℝⁿ is `Fin n → ℝ`, ℝ² is `ℝ × ℝ`, `xᵀMx` is `x ⬝ᵥ (M *ᵥ x)`, Sⁿ₊ is
`Matrix.PosSemidef`. The conclusion is the set equality, stated as `Set.range … = Set.univ`. -/
theorem _root_.solution {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (hM₁ : M₁.IsSymm) (hM₂ : M₂.IsSymm)
    (h : ∀ α₁ α₂ : ℝ, (α₁, α₂) ≠ (0, 0) → ¬ (α₁ • M₁ + α₂ • M₂).PosSemidef) :
    Set.range (fun x : Fin n → ℝ => (x ⬝ᵥ (M₁ *ᵥ x), x ⬝ᵥ (M₂ *ᵥ x))) = Set.univ  := by
  classical
  set Q : (Fin n → ℝ) → ℝ × ℝ := fun x => (dotProduct x (Matrix.mulVec M₁ x), dotProduct x (Matrix.mulVec M₂ x)) with hQ
  change Set.range Q = Set.univ
  set S := Set.range Q with hS
  have bsym : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm → ∀ x y : Fin n → ℝ,
      dotProduct y (Matrix.mulVec M x) = dotProduct x (Matrix.mulVec M y) := by
    intro M hM x y
    rw [dotProduct_comm, Matrix.dotProduct_mulVec x M y]
    congr 1
    rw [← Matrix.mulVec_transpose, hM.eq]
  have expand : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm → ∀ (s t : ℝ) (x y : Fin n → ℝ),
      dotProduct (s • x + t • y) (Matrix.mulVec M (s • x + t • y))
        = s^2 * dotProduct x (Matrix.mulVec M x) + 2 * (s*t) * dotProduct x (Matrix.mulVec M y)
          + t^2 * dotProduct y (Matrix.mulVec M y) := by
    intro M hM s t x y
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [bsym M hM x y]
    ring
  have scale : ∀ (c : ℝ), 0 ≤ c → ∀ a ∈ S, c • a ∈ S := by
    rintro c hc a ⟨x, rfl⟩
    refine ⟨Real.sqrt c • x, ?_⟩
    have e : ∀ M : Matrix (Fin n) (Fin n) ℝ, dotProduct (Real.sqrt c • x) (Matrix.mulVec M (Real.sqrt c • x))
        = c * dotProduct x (Matrix.mulVec M x) := by
      intro M
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hc]
    simp only [hQ, e, Prod.smul_mk, smul_eq_mul]
  have conv : Convex ℝ S := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb _
    -- linear image of the 2x2 positive semidefinite cone
    set L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun w => (w.1 * (Q x).1 + 2 * w.2.1 * dotProduct x (Matrix.mulVec M₁ y) + w.2.2 * (Q y).1,
          w.1 * (Q x).2 + 2 * w.2.1 * dotProduct x (Matrix.mulVec M₂ y) + w.2.2 * (Q y).2)
        map_add' := fun u v => by
          refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
        map_smul' := fun c u => by
          refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring } with hL
    have rank1 : ∀ s t : ℝ, L (s^2, s*t, t^2) = Q (s • x + t • y) := by
      intro s t
      refine Prod.ext ?_ ?_
      · show _ = dotProduct (s • x + t • y) (Matrix.mulVec M₁ (s • x + t • y))
        rw [expand M₁ hM₁]; rfl
      · show _ = dotProduct (s • x + t • y) (Matrix.mulVec M₂ (s • x + t • y))
        rw [expand M₂ hM₂]; rfl
    have kerne : LinearMap.ker L ≠ ⊥ := by
      refine LinearMap.ker_ne_bot_of_finrank_lt ?_
      simp
    obtain ⟨k, hk, k0⟩ := (Submodule.ne_bot_iff _).1 kerne
    have Lk : L k = 0 := hk
    set X : ℝ × ℝ × ℝ := (a, 0, b) with hX
    set m : ℝ → ℝ := fun τ => min (min (X.1 + τ * k.1) (X.2.2 + τ * k.2.2))
      ((X.1 + τ * k.1) * (X.2.2 + τ * k.2.2) - (X.2.1 + τ * k.2.1)^2) with hm
    have mc : Continuous m := by rw [hm]; fun_prop
    have m0 : 0 ≤ m 0 := by
      simp only [hm, hX, zero_mul, add_zero]
      refine le_min (le_min ha hb) ?_
      simpa using mul_nonneg ha hb
    have neg : ∃ τ, m τ < 0 := by
      by_contra h
      push Not at h
      have ge : ∀ τ : ℝ, 0 ≤ X.1 + τ * k.1 ∧ 0 ≤ X.2.2 + τ * k.2.2
          ∧ (X.2.1 + τ * k.2.1)^2 ≤ (X.1 + τ * k.1) * (X.2.2 + τ * k.2.2) := by
        intro τ
        have := h τ
        simp only [hm, le_min_iff] at this
        exact ⟨this.1.1, this.1.2, by linarith [this.2]⟩
      have linz : ∀ c d : ℝ, (∀ τ : ℝ, 0 ≤ c + τ * d) → d = 0 := by
        intro c d h
        by_contra hd
        have := h ((-c - 1) / d)
        rw [div_mul_cancel₀ _ hd] at this
        linarith
      have k1 : k.1 = 0 := linz _ _ (fun τ => (ge τ).1)
      have k3 : k.2.2 = 0 := linz _ _ (fun τ => (ge τ).2.1)
      have k2 : k.2.1 = 0 := by
        by_contra hk2
        have := (ge ((Real.sqrt (a*b) + 1) / k.2.1)).2.2
        simp only [k1, k3, mul_zero, add_zero, hX, zero_add] at this
        rw [div_mul_cancel₀ _ hk2] at this
        have s := Real.sq_sqrt (mul_nonneg ha hb)
        have := Real.sqrt_nonneg (a*b)
        nlinarith
      exact k0 (Prod.ext k1 (Prod.ext k2 k3))
    obtain ⟨τ1, h1⟩ := neg
    obtain ⟨τ, hτ⟩ : ∃ τ, m τ = 0 := by
      have : (0:ℝ) ∈ Set.uIcc (m τ1) (m 0) := Set.mem_uIcc.2 (Or.inl ⟨h1.le, m0⟩)
      obtain ⟨τ, _, h⟩ := intermediate_value_uIcc mc.continuousOn this
      exact ⟨τ, h⟩
    set p := X.1 + τ * k.1 with hp
    set q := X.2.1 + τ * k.2.1 with hq
    set r := X.2.2 + τ * k.2.2 with hr
    have all : 0 ≤ p ∧ 0 ≤ r ∧ 0 ≤ p * r - q^2 := by
      have : 0 ≤ m τ := hτ.ge
      simp only [hm, le_min_iff] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    have det : p * r = q^2 := by
      obtain ⟨hp0, hr0, hd⟩ := all
      have hz : min (min p r) (p * r - q^2) = 0 := hτ
      rcases min_choice (min p r) (p * r - q^2) with h | h
      · rw [h] at hz
        rcases min_choice p r with h' | h'
        · rw [h'] at hz
          rw [hz, zero_mul] at hd ⊢
          have := sq_nonneg q
          linarith
        · rw [h'] at hz
          rw [hz, mul_zero] at hd ⊢
          have := sq_nonneg q
          linarith
      · rw [h] at hz; linarith
    have val : L (p, q, r) = a • Q x + b • Q y := by
      have e : (p, q, r) = X + τ • k := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hp, hq, hr]
      rw [e, map_add, map_smul, Lk, smul_zero, add_zero]
      refine Prod.ext ?_ ?_ <;> simp [hL, hX]
    have form : ∃ s t : ℝ, (p, q, r) = (s^2, s*t, t^2) := by
      obtain ⟨hp0, hr0, _⟩ := all
      rcases hp0.eq_or_lt with h | h
      · have q0 : q = 0 := by
          rw [← h, zero_mul] at det
          exact pow_eq_zero_iff two_ne_zero |>.1 det.symm
        refine ⟨0, Real.sqrt r, ?_⟩
        rw [Real.sq_sqrt hr0, ← h, q0]
        simp
      · have sp := Real.sqrt_pos.2 h
        refine ⟨Real.sqrt p, q / Real.sqrt p, ?_⟩
        rw [Real.sq_sqrt hp0, mul_div_cancel₀ _ sp.ne', div_pow, Real.sq_sqrt hp0]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        show r = q^2 / p
        rw [eq_div_iff h.ne', mul_comm]
        exact det
    obtain ⟨s, t, e⟩ := form
    refine ⟨s • x + t • y, ?_⟩
    rw [← rank1, ← e, val]
  by_contra hne
  have S0 : (0 : ℝ × ℝ) ∈ S := ⟨0, by simp [hQ]⟩
  obtain ⟨f, f0, fS⟩ : ∃ f : (ℝ × ℝ) →L[ℝ] ℝ, f ≠ 0 ∧ ∀ a ∈ S, 0 ≤ f a := by
    rcases (interior S).eq_empty_or_nonempty with hi | hi
    · have span : affineSpan ℝ S ≠ ⊤ := by
        intro h
        have := conv.interior_nonempty_iff_affineSpan_eq_top.2 h
        rw [hi] at this
        exact Set.not_nonempty_empty this
      have sp : Submodule.span ℝ S ≠ ⊤ := by
        intro h
        apply span
        have z : affineSpan ℝ S = affineSpan ℝ (insert 0 S) := by rw [Set.insert_eq_of_mem S0]
        rw [z]
        refine (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨0, Set.mem_insert _ _⟩).2 ?_
        rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert (0:ℝ×ℝ) S)]
        have : (fun v => v -ᵥ (0:ℝ×ℝ)) '' insert 0 S = insert 0 S := by simp
        rw [this, Submodule.span_insert_zero]
        exact h
      obtain ⟨g, g0, hg⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_of_le_of_ne le_top sp) inferInstance
      refine ⟨LinearMap.toContinuousLinearMap g, fun h => g0 ?_, fun a ha => ?_⟩
      · refine LinearMap.ext (fun v => ?_)
        have := congrArg (fun F : (ℝ×ℝ) →L[ℝ] ℝ => F v) h
        simpa using this
      · have : g a ∈ (Submodule.span ℝ S).map g := Submodule.mem_map_of_mem (Submodule.subset_span ha)
        rw [hg, Submodule.mem_bot] at this
        simp [this]
    · have nz : (0 : ℝ × ℝ) ∉ interior S := by
        intro h0
        apply hne
        refine Set.eq_univ_of_forall (fun v => ?_)
        obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
        set c : ℝ := ε / (2 * (‖v‖ + 1)) with hc
        have c0 : 0 < c := div_pos ε0 (by positivity)
        have mem : c • v ∈ S := by
          refine hε ?_
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg c0.le, hc, div_mul_eq_mul_div,
            div_lt_iff₀ (by positivity)]
          have := norm_nonneg v
          nlinarith
        have := scale c⁻¹ (inv_nonneg.2 c0.le) _ mem
        rwa [smul_smul, inv_mul_cancel₀ c0.ne', one_smul] at this
      obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point conv.interior isOpen_interior nz
      rw [map_zero] at hg
      have cl : ∀ a ∈ S, g a ≤ 0 := by
        intro a ha
        have sub : closure (interior S) ⊆ {v | g v ≤ 0} :=
          closure_minimal (fun v hv => (hg v hv).le) (isClosed_le g.continuous continuous_const)
        refine sub ?_
        rw [conv.closure_interior_eq_closure_of_nonempty_interior hi]
        exact subset_closure ha
      refine ⟨-g, fun h => ?_, fun a ha => ?_⟩
      · obtain ⟨v, hv⟩ := hi
        have := hg v hv
        have z : g = 0 := neg_eq_zero.1 h
        rw [z] at this
        simp at this
      · have := cl a ha
        show 0 ≤ -(g a)
        linarith
  set α : ℝ := f (1, 0) with hα
  set β : ℝ := f (0, 1) with hβ
  have rep : ∀ v : ℝ × ℝ, f v = α * v.1 + β * v.2 := by
    intro v
    have e : v = v.1 • ((1:ℝ), (0:ℝ)) + v.2 • ((0:ℝ), (1:ℝ)) := by
      refine Prod.ext ?_ ?_ <;> simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hα, hβ]; ring
  have ab : (α, β) ≠ (0, 0) := by
    intro h
    apply f0
    refine ContinuousLinearMap.ext (fun v => ?_)
    rw [rep, (Prod.mk.inj h).1, (Prod.mk.inj h).2]; simp
  refine h α β ab ?_
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · have t1 : M₁.IsHermitian := by
      show M₁.conjTranspose = M₁
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM₁
    have t2 : M₂.IsHermitian := by
      show M₂.conjTranspose = M₂
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM₂
    show _ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, t1.eq, t2.eq, star_trivial, star_trivial]
  · have := fS (Q x) ⟨x, rfl⟩
    rw [rep] at this
    rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact this


end ROGCones

