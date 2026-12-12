-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P13.corollary_8_2
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T07:33:12.307909+00:00
-- url     : https://prove2.me/submissions/73b4fff0-e737-4a19-a3ee-3b7b929990fa

import Definitions.hex_55.hex_f9.Def_QAlgorithms_Papers_Independent_Intake100_P13

open Filter Set Topology
open scoped CStarAlgebra

noncomputable section

universe u v

private theorem tendsto_multiplier_approximateUnit
    {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {B : Type v} [NonUnitalCStarAlgebra B]
    (pi : A →⋆ₙₐ[ℂ] DoubleCentralizer ℂ B)
    (hDense : Dense (Submodule.span ℂ
      {y : B | ∃ a : A, ∃ b : B, (pi a).fst b = y} : Set B)) (y : B) :
    Tendsto (fun e => (pi e).fst y) (CStarAlgebra.approximateUnit A) (𝓝 y) := by
  let l := CStarAlgebra.approximateUnit A
  have hl := CStarAlgebra.increasingApproximateUnit A
  -- Associativity gives convergence on products, and linearity extends it to their span.
  let convergent : Submodule ℂ B :=
    { carrier := {z | Tendsto (fun e => (pi e).fst z) l (𝓝 z)}
      zero_mem' := by
        change Tendsto (fun e => (pi e).fst 0) l (𝓝 0)
        simp
      add_mem' := by
        intro x z hx hz
        change Tendsto (fun e => (pi e).fst x) l (𝓝 x) at hx
        change Tendsto (fun e => (pi e).fst z) l (𝓝 z) at hz
        change Tendsto (fun e => (pi e).fst (x + z)) l (𝓝 (x + z))
        simpa only [map_add] using hx.add hz
      smul_mem' := by
        intro c z hz
        change Tendsto (fun e => (pi e).fst z) l (𝓝 z) at hz
        change Tendsto (fun e => (pi e).fst (c • z)) l (𝓝 (c • z))
        simpa only [map_smul] using (tendsto_const_nhds (x := c)).smul hz }
  have hSpan : Submodule.span ℂ {z : B | ∃ a : A, ∃ b : B, (pi a).fst b = z} ≤ convergent := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, b, rfl⟩
    change Tendsto (fun e => (pi e).fst ((pi a).fst b)) l (𝓝 ((pi a).fst b))
    have hcont : Continuous (fun x : A => (pi x).fst b) := by
      have hFst : LipschitzWith 1 (fun m : DoubleCentralizer ℂ B => m.fst) := by
        refine LipschitzWith.of_dist_le_mul fun x z => ?_
        rw [dist_eq_norm, dist_eq_norm, ← DoubleCentralizer.sub_fst, DoubleCentralizer.norm_fst]
        simp
      exact ((ContinuousLinearMap.apply ℂ B b).continuous.comp hFst.continuous).comp
        (map_continuous pi)
    have h := (hcont.tendsto a).comp (hl.tendsto_mul_right a)
    change Tendsto (fun e => (pi (e * a)).fst b) l (𝓝 ((pi a).fst b)) at h
    simpa only [map_mul, DoubleCentralizer.mul_fst, mul_apply_eq_comp] using h
  -- Contractivity gives the same error bound when approximating an arbitrary vector by the span.
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.mp (hDense y) (ε / 3) (by positivity)
  have hz' : Tendsto (fun e => (pi e).fst z) l (𝓝 z) := hSpan hz
  filter_upwards [hl.eventually_norm, Metric.tendsto_nhds.mp hz' (ε / 3) (by positivity)] with e he hez
  have hcontract : dist ((pi e).fst y) ((pi e).fst z) ≤ dist y z := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    calc
      ‖(pi e).fst (y - z)‖ ≤ ‖(pi e).fst‖ * ‖y - z‖ := (pi e).fst.le_opNorm _
      _ ≤ 1 * ‖y - z‖ := by
        rw [DoubleCentralizer.norm_fst]
        exact mul_le_mul_of_nonneg_right ((NonUnitalStarAlgHom.norm_apply_le pi e).trans he)
          (norm_nonneg _)
      _ = ‖y - z‖ := one_mul _
  have h := dist_triangle4 ((pi e).fst y) ((pi e).fst z) z y
  rw [dist_comm z y] at h
  linarith

private theorem norm_inv_oneSub_le {R : Type*}
    [NormedRing R] [NormOneClass R] [CompleteSpace R] {x : R} {t : ℝ}
    (ht : 0 < t) (hx : ‖x‖ ≤ 1 - t) :
    ‖(↑(Units.oneSub x (by linarith))⁻¹ : R)‖ ≤ t⁻¹ := by
  have hlt : ‖x‖ < 1 := by linarith
  change ‖∑' n : ℕ, x ^ n‖ ≤ t⁻¹
  refine (tsum_geometric_le_of_norm_lt_one x hlt).trans ?_
  rw [norm_one, sub_self, zero_add]
  exact (inv_le_inv₀ (by linarith) ht).2 (by linarith)

theorem solution {A : Type u} [NonUnitalCStarAlgebra A]
    {B : Type v} [NonUnitalCStarAlgebra B]
    (pi : A →⋆ₙₐ[ℂ] DoubleCentralizer ℂ B)
    (hDense : Dense (Submodule.span ℂ
      {y : B | ∃ a : A, ∃ b : B, (pi a).fst b = y} : Set B)) :
    ∀ y : B, ∃ a : A, ∃ b : B, y = (pi a).fst b := by
  classical
  intro y
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let U := Unitization ℂ A
  let φ : U →⋆ₐ[ℂ] DoubleCentralizer ℂ B := Unitization.starLift pi
  let act : U →L[ℂ] B →L[ℂ] B :=
    ({ toFun := fun x => (φ x).fst
       map_add' := by simp only [map_add, DoubleCentralizer.add_fst, implies_true]
       map_smul' := by simp only [map_smul, DoubleCentralizer.smul_fst, RingHom.id_apply,
         implies_true] } : U →ₗ[ℂ] B →L[ℂ] B).mkContinuous 1 (by
      intro x
      change ‖(φ x).fst‖ ≤ 1 * ‖x‖
      simpa only [StarAlgHom.coe_toNonUnitalStarAlgHom, DoubleCentralizer.norm_fst, one_mul] using
        NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom x)
  have act_inr (e : A) : act (e : U) = (pi e).fst := by
    change (φ (e : U)).fst = (pi e).fst
    calc
      (φ (e : U)).fst = (Unitization.starLift.symm φ e).fst := rfl
      _ = (pi e).fst := by
        change (Unitization.starLift.symm (Unitization.starLift pi) e).fst = (pi e).fst
        rw [Equiv.symm_apply_apply]
  have act_mul (x z : U) (b : B) : act (x * z) b = act x (act z b) := by
    change (φ (x * z)).fst b = (φ x).fst ((φ z).fst b)
    simp only [map_mul, DoubleCentralizer.mul_fst, mul_apply_eq_comp]
  have act_one (b : B) : act 1 b = b := by
    change (φ 1).fst b = b
    simp
  have act_bound (x : U) (b : B) : ‖act x b‖ ≤ ‖x‖ * ‖b‖ := by
    change ‖(φ x).fst b‖ ≤ _
    refine ((φ x).fst.le_opNorm b).trans ?_
    rw [DoubleCentralizer.norm_fst]
    exact mul_le_mul_of_nonneg_right
      (NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom x) (norm_nonneg _)
  have chooseApprox (b : B) (ε : ℝ) (hε : 0 < ε) :
      ∃ e : A, ‖1 - (e : U)‖ ≤ 1 ∧ ‖act (e : U) b - b‖ < ε := by
    have hl := CStarAlgebra.increasingApproximateUnit A
    have hb := tendsto_multiplier_approximateUnit pi hDense b
    apply Filter.Eventually.exists (f := CStarAlgebra.approximateUnit A)
    filter_upwards [hl.eventually_nonneg, hl.eventually_norm, Metric.tendsto_nhds.mp hb ε hε]
      with e he₀ he₁ hb'
    constructor
    · have he₀' : 0 ≤ (e : U) := Unitization.inr_nonneg_iff.mpr he₀
      have he₁' : (e : U) ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ he₀').mp
        (by simpa only [Unitization.norm_inr] using he₁)
      exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (sub_nonneg.mpr he₁')).mpr
        (sub_le_self _ he₀')
    · simpa only [act_inr, dist_eq_norm] using hb'
  -- The scalar part of each invertible approximation is w n, which tends to zero.
  let w (n : ℕ) : ℝ := (1 / 2) ^ n
  have w_pos (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have w_double (n : ℕ) : w (n + 1) + w (n + 1) = w n := by
    simp only [w, pow_succ]
    ring
  have w_norm (n : ℕ) : ‖(w n : ℂ)‖ = w n := by simp [(w_pos n).le]
  let S (n : ℕ) := {x : U // ‖x‖ ≤ 1 - w n}
  let unitAt (n : ℕ) (x : S n) : Uˣ := Units.oneSub x.val (by
    have hx := x.property
    linarith [w_pos n])
  let vec (n : ℕ) (x : S n) : B := act (↑(unitAt n x)⁻¹ : U) y
  choose e heNorm heApprox using fun (n : ℕ) (x : S n) =>
    chooseApprox (vec n x) (w n) (w_pos n)
  let step (n : ℕ) (x : S n) : S (n + 1) :=
    ⟨x.val + (w (n + 1) : ℂ) • (1 - (e n x : U)), by
      calc
        ‖x.val + (w (n + 1) : ℂ) • (1 - (e n x : U))‖
            ≤ ‖x.val‖ + ‖(w (n + 1) : ℂ) • (1 - (e n x : U))‖ := norm_add_le _ _
        _ ≤ (1 - w n) + w (n + 1) := by
          rw [norm_smul, w_norm]
          have h := mul_le_mul_of_nonneg_left (heNorm n x) (w_pos (n + 1)).le
          rw [mul_one] at h
          exact add_le_add x.property h
        _ = 1 - w (n + 1) := by linarith [w_double n]⟩
  let seq : ∀ n, S n := Nat.rec ⟨0, by simp [w]⟩ step
  let x (n : ℕ) : U := (seq n).val
  let b (n : ℕ) : B := vec n (seq n)
  let E (n : ℕ) : U := (e n (seq n) : U)
  let g (n : ℕ) : Uˣ := unitAt n (seq n)
  have x_succ (n : ℕ) : x (n + 1) = x n + (w (n + 1) : ℂ) • (1 - E n) := rfl
  have g_val (n : ℕ) : (g n : U) = 1 - x n := rfl
  have b_apply (n : ℕ) : act (g n : U) (b n) = y := by
    change act (g n : U) (act (↑(g n)⁻¹ : U) y) = y
    rw [← act_mul, Units.mul_inv, act_one]
  have x_dist (n : ℕ) : dist (x n) (x (n + 1)) ≤ 1 * (1 / 2 : ℝ) ^ n := by
    rw [dist_comm, dist_eq_norm, x_succ, add_sub_cancel_left, norm_smul, w_norm]
    calc
      w (n + 1) * ‖1 - E n‖ ≤ w (n + 1) * 1 :=
        mul_le_mul_of_nonneg_left (heNorm n (seq n)) (w_pos _).le
      _ ≤ 1 * (1 / 2 : ℝ) ^ n := by
        change w (n + 1) * 1 ≤ 1 * w n
        linarith [w_double n, w_pos (n + 1)]
  -- Apply the inverse of the next approximant to the defect at the current vector.
  have b_diff (n : ℕ) :
      b (n + 1) - b n = act (↑(g (n + 1))⁻¹ : U)
        ((w (n + 1) : ℂ) • (b n - act (E n) (b n))) := by
    have hsub : (g n : U) - (g (n + 1) : U) = (w (n + 1) : ℂ) • (1 - E n) := by
      rw [g_val, g_val, x_succ]
      abel
    have hstep : act ((g n : U) - (g (n + 1) : U)) (b n) =
        (w (n + 1) : ℂ) • (b n - act (E n) (b n)) := by
      rw [hsub, map_smul, smul_apply, map_sub,
        sub_apply, act_one]
    rw [← hstep, map_sub, sub_apply, b_apply, map_sub, ← act_mul,
      Units.inv_mul, act_one]
  have b_dist (n : ℕ) : dist (b n) (b (n + 1)) ≤ 1 * (1 / 2 : ℝ) ^ n := by
    have happrox : ‖b n - act (E n) (b n)‖ ≤ w n := by
      rw [norm_sub_rev]
      exact (heApprox n (seq n)).le
    have hinv : ‖(↑(g (n + 1))⁻¹ : U)‖ ≤ (w (n + 1))⁻¹ :=
      norm_inv_oneSub_le (w_pos _) (seq (n + 1)).property
    rw [dist_comm, dist_eq_norm, b_diff]
    refine (act_bound _ _).trans ?_
    rw [norm_smul, w_norm]
    calc
      _ ≤ (w (n + 1))⁻¹ * (w (n + 1) * w n) :=
        mul_le_mul hinv (mul_le_mul_of_nonneg_left happrox (w_pos _).le) (by positivity)
          (by positivity)
      _ = 1 * (1 / 2 : ℝ) ^ n := by
        rw [← mul_assoc, inv_mul_cancel₀ (w_pos _).ne']
  have q_lt : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨X, hX⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ q_lt x_dist)
  obtain ⟨b₀, hb₀⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ q_lt b_dist)
  let p := Unitization.fstHom ℂ A
  have hp_cont : Continuous p := Unitization.continuous_fst
  have hp (n : ℕ) : p (x n) = 1 - (w n : ℂ) := by
    induction n with
    | zero => simp [x, seq, w]
    | succ n ih =>
      have hpE : p (E n) = 0 := rfl
      rw [x_succ, map_add, map_smul, map_sub, map_one, hpE, sub_zero, smul_eq_mul,
        mul_one, ih]
      have h := congrArg Complex.ofReal (w_double n)
      push_cast at h
      linear_combination h
  have hw : Tendsto w atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) q_lt
  have hpc : Tendsto (fun n => p (x n)) atTop (𝓝 1) := by
    simpa only [hp, Function.comp_apply, Complex.ofReal_zero, sub_zero] using
      tendsto_const_nhds.sub ((Complex.continuous_ofReal.tendsto 0).comp hw)
  have hpX : p X = 1 := tendsto_nhds_unique ((hp_cont.tendsto X).comp hX) hpc
  have hA : ((1 - X).snd : U) = 1 - X := by
    apply Unitization.ext
    · change (0 : ℂ) = p (1 - X)
      rw [map_sub, map_one, hpX, sub_self]
    · rfl
  have hg_lim : Tendsto (fun n => (g n : U)) atTop (𝓝 (1 - X)) := by
    simpa only [g_val] using tendsto_const_nhds.sub hX
  have hlim : Tendsto (fun n => act (g n : U) (b n)) atTop (𝓝 (act (1 - X) b₀)) :=
    ((ContinuousLinearMap.apply ℂ B).continuous₂.tendsto _).comp
      (hb₀.prodMk_nhds ((act.continuous.tendsto _).comp hg_lim))
  refine ⟨(1 - X).snd, b₀, ?_⟩
  rw [← act_inr, hA]
  exact tendsto_nhds_unique (by simpa only [b_apply] using (tendsto_const_nhds (x := y) (f := atTop))) hlim
