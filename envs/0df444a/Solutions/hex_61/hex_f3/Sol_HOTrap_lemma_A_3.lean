-- Prove2me | solution 1 for HOTrap.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-08T07:18:31.128692+00:00
-- url     : https://prove2.me/submissions/6c0e9a2c-d0aa-4a59-a21f-7e5a6588f89a

import Mathlib
import Definitions.hex_a0.hex_23.Def_HOTrap_HolderNear
import Definitions.hex_6c.hex_3f.Def_HOTrap_taylorConst
import Definitions.hex_88.hex_9a.Def_HOTrap_taylorPoly
import Theorems.hex_42.hex_63.Thm_iteratedFDerivWithin_comp_equivPerm_of_contDiffOn_of_convex

universe u

namespace HOTrap.TaylorRemainder

open Set Filter Topology

/-- Symmetry of the `k`-th derivative of a `C^k` map at a point of an open set. The scalar case is
the platform theorem on convex sets, applied on a ball; the vector case follows by testing against
continuous linear functionals. -/
lemma iteratedFDeriv_comp_perm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} (hU : IsOpen U) {k : ℕ} {F : E → G} (hF : ContDiffOn ℝ k F U) {c : E}
    (hc : c ∈ U) (σ : Equiv.Perm (Fin k)) (m : Fin k → E) :
    iteratedFDeriv ℝ k F c (m ∘ σ) = iteratedFDeriv ℝ k F c m := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU c hc
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro φ
  have hcr : c ∈ Metric.ball c r := Metric.mem_ball_self hr
  have hφF : ContDiffOn ℝ k (φ ∘ F) (Metric.ball c r) :=
    φ.contDiff.comp_contDiffOn (hF.mono hball)
  have key := iteratedFDerivWithin_comp_equivPerm_of_contDiffOn_of_convex (convex_ball c r)
    (by rw [Metric.isOpen_ball.interior_eq]; exact ⟨c, hcr⟩) hφF hcr σ m
  rw [iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hcr,
    φ.iteratedFDeriv_comp_left (hF.contDiffAt (hU.mem_nhds hc)) le_rfl] at key
  simpa using key

/-- For a symmetric `(k+1)`-th derivative, the derivative of the diagonal map
`u ↦ D^{k+1}F(c)[u,…,u]` in the direction `w` is `(k+1) D^k(DF)(c)[u,…,u] w`. -/
lemma linearDeriv_diag {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] (F : E → G) (c u w : E) (k : ℕ)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (k + 1))) (m : Fin (k + 1) → E),
      iteratedFDeriv ℝ (k + 1) F c (m ∘ σ) = iteratedFDeriv ℝ (k + 1) F c m) :
    (iteratedFDeriv ℝ (k + 1) F c).linearDeriv (fun _ => u) (fun _ => w) =
      ((k + 1 : ℕ) : ℝ) • (iteratedFDeriv ℝ k (fderiv ℝ F) c (fun _ => u)) w := by
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  have hterm : ∀ i : Fin (k + 1),
      iteratedFDeriv ℝ (k + 1) F c (Function.update (fun _ => u) i w) =
        (iteratedFDeriv ℝ k (fderiv ℝ F) c (fun _ => u)) w := by
    intro i
    have h1 : Function.update (fun _ : Fin (k + 1) => u) i w =
        Function.update (fun _ : Fin (k + 1) => u) (Fin.last k) w ∘ (Equiv.swap i (Fin.last k)) := by
      rw [Function.update_comp_equiv]
      simp [Function.comp_def]
    rw [h1, hsymm, iteratedFDeriv_succ_apply_right, Fin.init_update_last]
    simp [Fin.init_def]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul ℝ _ _).symm

variable {d : ℕ}

/-- The Taylor polynomial at its centre takes the value `F c`. -/
lemma taylorPoly_self {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : EuclideanSpace ℝ (Fin d) → G) (p : ℕ) (c : EuclideanSpace ℝ (Fin d)) :
    taylorPoly F p c c = F c := by
  unfold taylorPoly
  rw [Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp
  · intro k _
    have h0 : (fun _ : Fin (k + 1) => c - c) = 0 := by
      funext i
      simp
    rw [h0, ContinuousMultilinearMap.map_zero, smul_zero]

/-- **Derivative of the Taylor polynomial.** If the derivatives of `F` at `c` up to order `p + 1`
are symmetric, then the derivative of the degree-`(p+1)` Taylor polynomial of `F` at `c` is the
degree-`p` Taylor polynomial of `DF` at `c`. -/
lemma hasFDerivAt_taylorPoly {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : EuclideanSpace ℝ (Fin d) → G) (p : ℕ) (c : EuclideanSpace ℝ (Fin d))
    (hsymm : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)) (m : Fin k → EuclideanSpace ℝ (Fin d)),
      k ≤ p + 1 → iteratedFDeriv ℝ k F c (m ∘ σ) = iteratedFDeriv ℝ k F c m)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (taylorPoly F (p + 1) c) (taylorPoly (fderiv ℝ F) p c y) y := by
  have hterm : ∀ k : ℕ, HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin d) =>
        ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k F c (fun _ => z - c))
      (((k.factorial : ℝ))⁻¹ • ((iteratedFDeriv ℝ k F c).linearDeriv (fun _ => y - c)).comp
        (ContinuousLinearMap.pi fun _ : Fin k =>
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) y := by
    intro k
    have h1 : HasFDerivAt (fun (z : EuclideanSpace ℝ (Fin d)) (_ : Fin k) => z - c)
        (ContinuousLinearMap.pi fun _ : Fin k =>
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
      hasFDerivAt_pi.mpr fun _ => (hasFDerivAt_id y).sub_const c
    have h2 := ((iteratedFDeriv ℝ k F c).hasFDerivAt (fun _ => y - c)).comp y h1
    exact h2.const_smul _
  have hsum := HasFDerivAt.fun_sum (u := Finset.range (p + 1 + 1)) fun k _ => hterm k
  have hder : (∑ k ∈ Finset.range (p + 1 + 1),
      ((k.factorial : ℝ))⁻¹ • ((iteratedFDeriv ℝ k F c).linearDeriv (fun _ => y - c)).comp
        (ContinuousLinearMap.pi fun _ : Fin k =>
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) =
      taylorPoly (fderiv ℝ F) p c y := by
    unfold taylorPoly
    rw [Finset.sum_range_succ']
    ext w
    have h0 : ((iteratedFDeriv ℝ 0 F c).linearDeriv fun _ => y - c)
        ((ContinuousLinearMap.pi fun _ : Fin 0 =>
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) w) = 0 := by
      rw [ContinuousMultilinearMap.linearDeriv_apply]
      simp
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, h0, smul_zero,
      add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k + 1 ≤ p + 1 := by
      have := Finset.mem_range.mp hk
      omega
    have h3 : (ContinuousLinearMap.pi fun _ : Fin (k + 1) =>
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) w = fun _ => w := by
      funext i
      simp
    rw [h3, linearDeriv_diag F c (y - c) w k (fun σ m => hsymm (k + 1) σ m hk'), smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hf0 : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [← hder]
  exact hsum

/-- The recursion `a_{p+1,β} (p + 1 + β) = a_{p,β}` for the Taylor constants. -/
lemma taylorConst_succ_mul (p : ℕ) (β : ℝ) (hβ0 : 0 < β) :
    taylorConst (p + 1) β * ((p : ℝ) + 1 + β) = taylorConst p β := by
  unfold taylorConst
  rw [Finset.prod_Icc_succ_top (by omega)]
  have h : (β + ((p + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  push_cast at h ⊢
  rw [mul_assoc, show (p : ℝ) + 1 + β = β + ((p : ℝ) + 1) by ring, inv_mul_cancel₀ h, mul_one]

/-- If `F ∈ C^{p+1,β}(L)` on the open set `U`, then `DF ∈ C^{p,β}(L)` on `U`. -/
lemma holder_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} (hU : IsOpen U) (p : ℕ) (β L : ℝ) (F : E → G)
    (hF : ContDiffOn ℝ ((p + 1 : ℕ)) F U)
    (hH : ∀ x ∈ U, ∀ y ∈ U,
      ‖iteratedFDeriv ℝ (p + 1) F x - iteratedFDeriv ℝ (p + 1) F y‖ ≤ L * ‖x - y‖ ^ β) :
    ContDiffOn ℝ p (fderiv ℝ F) U ∧ ∀ x ∈ U, ∀ y ∈ U,
      ‖iteratedFDeriv ℝ p (fderiv ℝ F) x - iteratedFDeriv ℝ p (fderiv ℝ F) y‖ ≤
        L * ‖x - y‖ ^ β := by
  refine ⟨hF.fderiv_of_isOpen hU (by norm_cast), fun x hx y hy => ?_⟩
  have key : ‖iteratedFDeriv ℝ p (fderiv ℝ F) x - iteratedFDeriv ℝ p (fderiv ℝ F) y‖ =
      ‖iteratedFDeriv ℝ (p + 1) F x - iteratedFDeriv ℝ (p + 1) F y‖ := by
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply]
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
  rw [key]
  exact hH x hx y hy

/-- **The case `j = 0`**: the Taylor remainder itself, by induction on the order `p`. The
derivative of the remainder of `F` is the remainder of `DF`, and the mean value inequality along
the segment `[c, c + v]` integrates the bound. -/
theorem base (p : ℕ) : ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] (β L : ℝ)
    (_ : 0 < β) (U : Set (EuclideanSpace ℝ (Fin d))) (_ : IsOpen U)
    (F : EuclideanSpace ℝ (Fin d) → G) (_ : ContDiffOn ℝ p F U)
    (_ : ∀ x ∈ U, ∀ y ∈ U, ‖iteratedFDeriv ℝ p F x - iteratedFDeriv ℝ p F y‖ ≤ L * ‖x - y‖ ^ β)
    (c v : EuclideanSpace ℝ (Fin d)) (_ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c + t • v ∈ U),
    ‖F (c + v) - taylorPoly F p c (c + v)‖ ≤ taylorConst p β * L * ‖v‖ ^ ((p : ℝ) + β) := by
  induction p with
  | zero =>
    intro G _ _ β L hβ0 U hU F hF hH c v hseg
    have hc : c ∈ U := by simpa using hseg 0 le_rfl zero_le_one
    have hcv : c + v ∈ U := by simpa using hseg 1 zero_le_one le_rfl
    have h := hH (c + v) hcv c hc
    rw [iteratedFDeriv_zero_eq_comp] at h
    simp only [Function.comp_apply] at h
    rw [← map_sub, LinearIsometryEquiv.norm_map] at h
    have hT : taylorPoly F 0 c (c + v) = F c := by
      unfold taylorPoly
      simp
    have ha : taylorConst 0 β = 1 := by
      unfold taylorConst
      simp
    rw [hT, ha]
    simpa using h
  | succ p ih =>
    intro G _ _ β L hβ0 U hU F hF hH c v hseg
    have hc : c ∈ U := by simpa using hseg 0 le_rfl zero_le_one
    obtain ⟨hF', hH'⟩ := holder_fderiv hU p β L F hF hH
    -- symmetry of the derivatives of `F` at `c`
    have hsymm : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)) (m : Fin k → EuclideanSpace ℝ (Fin d)),
        k ≤ p + 1 → iteratedFDeriv ℝ k F c (m ∘ σ) = iteratedFDeriv ℝ k F c m :=
      fun k σ m hk => iteratedFDeriv_comp_perm hU (hF.of_le (by exact_mod_cast hk)) hc σ m
    -- the derivative of the remainder of `F` is the remainder of `DF`
    have hR : ∀ y ∈ U, HasFDerivAt (fun z => F z - taylorPoly F (p + 1) c z)
        (fderiv ℝ F y - taylorPoly (fderiv ℝ F) p c y) y := by
      intro y hy
      have hdiff : DifferentiableAt ℝ F y :=
        (hF.differentiableOn (by norm_cast)).differentiableAt (hU.mem_nhds hy)
      exact hdiff.hasFDerivAt.sub (hasFDerivAt_taylorPoly F p c hsymm y)
    -- the remainder along the segment
    set g : ℝ → G := fun t => F (c + t • v) - taylorPoly F (p + 1) c (c + t • v) with hg
    set g' : ℝ → G := fun t =>
      (fderiv ℝ F (c + t • v) - taylorPoly (fderiv ℝ F) p c (c + t • v)) v with hg'
    have hgd : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → HasDerivAt g (g' t) t := by
      intro t ht0 ht1
      have hline : HasDerivAt (fun s : ℝ => c + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add c
      exact (hR (c + t • v) (hseg t ht0 ht1)).comp_hasDerivAt t hline
    set K : ℝ := ‖v‖ ^ ((p : ℝ) + 1 + β) with hK
    have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
        ‖g' t‖ ≤ taylorConst p β * L * K * t ^ ((p : ℝ) + β) := by
      intro t ht
      have hseg' : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → c + s • (t • v) ∈ U := by
        intro s hs0 hs1
        rw [smul_smul]
        exact hseg (s * t) (mul_nonneg hs0 ht.1) (by nlinarith [ht.1, ht.2])
      have h1 := ih β L hβ0 U hU (fderiv ℝ F) hF' hH' c (t • v) hseg'
      have h2 : ‖g' t‖ ≤
          ‖fderiv ℝ F (c + t • v) - taylorPoly (fderiv ℝ F) p c (c + t • v)‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      have h3 : ‖t • v‖ ^ ((p : ℝ) + β) * ‖v‖ = K * t ^ ((p : ℝ) + β) := by
        rw [norm_smul, Real.norm_of_nonneg ht.1, Real.mul_rpow ht.1 (norm_nonneg v), hK,
          show (p : ℝ) + 1 + β = ((p : ℝ) + β) + 1 by ring,
          Real.rpow_add_one' (norm_nonneg v) (by positivity)]
        ring
      calc ‖g' t‖
          ≤ ‖fderiv ℝ F (c + t • v) - taylorPoly (fderiv ℝ F) p c (c + t • v)‖ * ‖v‖ := h2
        _ ≤ (taylorConst p β * L * ‖t • v‖ ^ ((p : ℝ) + β)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
        _ = taylorConst p β * L * (‖t • v‖ ^ ((p : ℝ) + β) * ‖v‖) := by ring
        _ = taylorConst p β * L * K * t ^ ((p : ℝ) + β) := by rw [h3]; ring
    -- the comparison function
    have hB : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ => taylorConst (p + 1) β * L * K * s ^ ((p : ℝ) + 1 + β))
        (taylorConst p β * L * K * t ^ ((p : ℝ) + β)) t := by
      intro t
      have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := (p : ℝ) + 1 + β)
        (Or.inr (by linarith))).const_mul (taylorConst (p + 1) β * L * K)
      refine h1.congr_deriv ?_
      rw [show (p : ℝ) + 1 + β - 1 = (p : ℝ) + β by ring, ← taylorConst_succ_mul p β hβ0]
      ring
    have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (f' := g')
      (a := 0) (b := 1)
      (fun t ht => (hgd t ht.1 ht.2).continuousAt.continuousWithinAt)
      (fun t ht => (hgd t ht.1 ht.2.le).hasDerivWithinAt)
      (B := fun s : ℝ => taylorConst (p + 1) β * L * K * s ^ ((p : ℝ) + 1 + β))
      (by
        have h0 : g 0 = 0 := by
          simp [hg, taylorPoly_self]
        have hne : (p : ℝ) + 1 + β ≠ 0 := by positivity
        simp [h0, Real.zero_rpow hne])
      hB hbound (x := 1) (right_mem_Icc.mpr zero_le_one)
    have hg1 : g 1 = F (c + v) - taylorPoly F (p + 1) c (c + v) := by
      simp [hg]
    rw [hg1] at hmain
    simpa [hK, mul_assoc] using hmain

/-- **Lemma A.3 on an open set**, by induction on the order `j` of the derivative: the `(j+1)`-th
derivative of the remainder of `F` is the `j`-th derivative of the remainder of `DF`. -/
theorem general (j : ℕ) : ∀ (p : ℕ) {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (β L : ℝ) (_ : 0 < β) (U : Set (EuclideanSpace ℝ (Fin d))) (_ : IsOpen U)
    (F : EuclideanSpace ℝ (Fin d) → G) (_ : ContDiffOn ℝ p F U)
    (_ : ∀ x ∈ U, ∀ y ∈ U, ‖iteratedFDeriv ℝ p F x - iteratedFDeriv ℝ p F y‖ ≤ L * ‖x - y‖ ^ β)
    (c v : EuclideanSpace ℝ (Fin d)) (_ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c + t • v ∈ U), j ≤ p →
    ‖iteratedFDeriv ℝ j (fun y => F y - taylorPoly F p c y) (c + v)‖ ≤
      taylorConst (p - j) β * L * ‖v‖ ^ (((p - j : ℕ) : ℝ) + β) := by
  induction j with
  | zero =>
    intro p G _ _ β L hβ0 U hU F hF hH c v hseg _
    rw [norm_iteratedFDeriv_zero]
    simpa using base p β L hβ0 U hU F hF hH c v hseg
  | succ j ih =>
    intro p G _ _ β L hβ0 U hU F hF hH c v hseg hj
    obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hc : c ∈ U := by simpa using hseg 0 le_rfl zero_le_one
    have hcv : c + v ∈ U := by simpa using hseg 1 zero_le_one le_rfl
    obtain ⟨hF', hH'⟩ := holder_fderiv hU p β L F hF hH
    have hsymm : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)) (m : Fin k → EuclideanSpace ℝ (Fin d)),
        k ≤ p + 1 → iteratedFDeriv ℝ k F c (m ∘ σ) = iteratedFDeriv ℝ k F c m :=
      fun k σ m hk => iteratedFDeriv_comp_perm hU (hF.of_le (by exact_mod_cast hk)) hc σ m
    have heq : fderiv ℝ (fun z => F z - taylorPoly F (p + 1) c z) =ᶠ[𝓝 (c + v)]
        fun y => fderiv ℝ F y - taylorPoly (fderiv ℝ F) p c y := by
      filter_upwards [hU.mem_nhds hcv] with y hy
      have hdiff : DifferentiableAt ℝ F y :=
        (hF.differentiableOn (by norm_cast)).differentiableAt (hU.mem_nhds hy)
      exact (hdiff.hasFDerivAt.sub (hasFDerivAt_taylorPoly F p c hsymm y)).fderiv
    rw [← norm_iteratedFDeriv_fderiv, (heq.iteratedFDeriv ℝ j).eq_of_nhds,
      Nat.add_sub_add_right]
    exact ih p β L hβ0 U hU (fderiv ℝ F) hF' hH' c v hseg (by omega)

end HOTrap.TaylorRemainder

open HOTrap

theorem solution {d : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (p : ℕ) (β L : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL : 0 ≤ L)
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : Convex ℝ S) (F : EuclideanSpace ℝ (Fin d) → G) (hF : HolderNear S p β L F)
    (c : EuclideanSpace ℝ (Fin d)) (hc : c ∈ S) (j : ℕ) (hj : j ≤ p) (v : EuclideanSpace ℝ (Fin d)) (hv : c + v ∈ S) :
    ‖iteratedFDeriv ℝ j (fun y => F y - taylorPoly F p c y) (c + v)‖ ≤
      taylorConst (p - j) β * L * ‖v‖ ^ (((p - j : ℕ) : ℝ) + β) := by
  obtain ⟨U, hSU, hUo, hFc, hH⟩ := hF
  refine HOTrap.TaylorRemainder.general j p β L hβ0 U hUo F hFc hH c v (fun t ht0 ht1 => ?_) hj
  have hmem := hS hc hv (sub_nonneg.mpr ht1) ht0 (by ring)
  have heq : (1 - t) • c + t • (c + v) = c + t • v := by
    rw [sub_smul, one_smul, smul_add]
    abel
  rw [heq] at hmem
  exact hSU hmem
