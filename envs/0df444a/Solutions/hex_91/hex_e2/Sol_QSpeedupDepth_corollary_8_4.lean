-- Prove2me | solution 1 for QSpeedupDepth.corollary_8_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:14:22.210817+00:00
-- url     : https://prove2.me/submissions/fc355808-a526-47ba-b791-c6e0fa7f25bf

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances
import Theorems.hex_47.hex_3e.Thm_TalagrandConc1995_thm4_1_1_convex_hull_faithful
import Theorems.hex_50.hex_8c.Thm_QSpeedupDepth_proposition_B_1
import Theorems.hex_00.hex_8d.Thm_QSpeedupDepth_claim_7_6
import Theorems.hex_cd.hex_1b.Thm_QSpeedupDepth_proposition_7_7
import Theorems.hex_09.hex_f1.Thm_QSpeedupDepth_proposition_8_2

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open QSpeedupDepth

namespace C64

open MeasureTheory

/-- the uniform probability measure on `Bool` -/
noncomputable def μB : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure μB := by unfold μB; infer_instance

lemma μB_singleton (b : Bool) : μB {b} = 2⁻¹ := by
  unfold μB
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformOfFintype_apply]
  simp

lemma P_singleton (N : ℕ) (x : Cube N) :
    Measure.pi (fun _ : Fin N => μB) {x} = (2⁻¹ : ENNReal) ^ N := by
  have : ({x} : Set (Cube N)) = Set.pi Set.univ (fun i => {x i}) := by
    ext y; simp [funext_iff]
  rw [this, Measure.pi_pi]
  simp [μB_singleton]

lemma P_set (N : ℕ) (S : Set (Cube N)) :
    (Measure.pi (fun _ : Fin N => μB) S).toReal = prX (fun x => x ∈ S) := by
  classical
  have hS : S = ↑(Finset.univ.filter (· ∈ S)) := by ext; simp
  rw [hS, ← sum_measure_singleton]
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp only [P_singleton]
  unfold prX
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.setOf_mem_eq]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
  simp [div_eq_mul_inv]

lemma cs_sqrt {N : ℕ} (w s : Fin N → ℝ) :
    ∑ i, w i * s i ≤ Real.sqrt (∑ i, w i ^ 2) * Real.sqrt (∑ i, s i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w s
  have h1 : ∑ i, w i * s i ≤ |∑ i, w i * s i| := le_abs_self _
  rw [← Real.sqrt_sq_eq_abs] at h1
  refine h1.trans ?_
  rw [← Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  exact Real.sqrt_le_sqrt h

/-- the all-ones vector lies in `U_A(x)` -/
lemma ones_mem_U {N : ℕ} (A : Set (Cube N)) (hA : A.Nonempty) (x : Cube N) :
    (fun _ => (1 : ℝ)) ∈ TalagrandConc.ConvexHull.U A x := by
  obtain ⟨y, hy⟩ := hA
  exact ⟨fun i => Or.inr rfl, y, hy, fun i h => absurd h one_ne_zero⟩

lemma fc_ne_top {N : ℕ} (A : Set (Cube N)) (hA : A.Nonempty) (x : Cube N) :
    TalagrandConc.ConvexHull.fc A x ≠ ⊤ := by
  have hmem : (fun _ => (1 : ℝ)) ∈ TalagrandConc.ConvexHull.V A x :=
    subset_convexHull ℝ _ (ones_mem_U A hA x)
  have : TalagrandConc.ConvexHull.fc A x ≤ ENNReal.ofReal (Real.sqrt (∑ i : Fin N, (1 : ℝ) ^ 2)) := by
    unfold TalagrandConc.ConvexHull.fc
    exact iInf₂_le _ hmem
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this

lemma dist_le_fc {N : ℕ} (A : Set (Cube N)) (hA : A.Nonempty) (w : Fin N → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (x : Cube N) :
    distWSet w x A ≤ Real.sqrt (∑ i, w i ^ 2) * (TalagrandConc.ConvexHull.fc A x).toReal := by
  set d := distWSet w x A with hd
  set K := Real.sqrt (∑ i, w i ^ 2) with hK
  -- d is below the linear functional on V
  have hbdd : BddBelow ((fun y => distW w x y) '' A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact Finset.sum_nonneg (fun i _ => hw0 i)
  have hU : TalagrandConc.ConvexHull.U A x ⊆ {s | d ≤ ∑ i, w i * s i} := by
    rintro u ⟨hu01, y, hy, hu⟩
    show d ≤ ∑ i, w i * u i
    have h1 : d ≤ distW w x y := csInf_le hbdd ⟨y, hy, rfl⟩
    refine h1.trans ?_
    unfold distW delta
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hne
    · have : u i = 1 := by
        rcases hu01 i with h | h
        · exact absurd (hu i h) hne
        · exact h
      rw [this, mul_one]
    · rcases hu01 i with h | h <;> rw [h] <;> simp [hw0 i]
  have hconv : Convex ℝ {s : Fin N → ℝ | d ≤ ∑ i, w i * s i} := by
    intro a ha b hb α β hα hβ hαβ
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : ∑ i, w i * (α * a i + β * b i) = α * ∑ i, w i * a i + β * ∑ i, w i * b i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [this]
    have e : α * d + β * d = d := by rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left ha hα, mul_le_mul_of_nonneg_left hb hβ]
  have hV : ∀ s ∈ TalagrandConc.ConvexHull.V A x, d ≤ K * Real.sqrt (∑ i, s i ^ 2) := by
    intro s hs
    have h1 : d ≤ ∑ i, w i * s i := convexHull_min hU hconv hs
    exact h1.trans (cs_sqrt w s)
  have hfin := fc_ne_top A hA x
  rcases (Real.sqrt_nonneg (∑ i, w i ^ 2)).lt_or_eq with hKpos | hK0
  · have h2 : ENNReal.ofReal (d / K) ≤ TalagrandConc.ConvexHull.fc A x := by
      unfold TalagrandConc.ConvexHull.fc
      apply le_iInf₂
      intro s hs
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hKpos]
      have := hV s hs
      linarith
    have h3 := (ENNReal.ofReal_le_iff_le_toReal hfin).mp h2
    rw [div_le_iff₀ hKpos] at h3
    linarith
  · have hmem : (fun _ => (1 : ℝ)) ∈ TalagrandConc.ConvexHull.V A x :=
      subset_convexHull ℝ _ (ones_mem_U A hA x)
    have := hV _ hmem
    have hK0' : K = 0 := by rw [hK]; exact hK0.symm
    rw [hK0'] at this ⊢
    simp only [zero_mul] at this ⊢
    exact this

end C64

namespace C64

lemma prX_eq_zero {N : ℕ} (P : Cube N → Prop) (h : ∀ x, ¬ P x) : prX P = 0 := by
  unfold prX; simp [h]

lemma prX_mul_le {N : ℕ} (P : Cube N → Prop) (g : Cube N → ℝ) (a : ℝ) (hg0 : ∀ x, 0 ≤ g x)
    (hP : ∀ x, P x → a ≤ g x) : prX P * a ≤ ∑ x, g x / 2 ^ N := by
  classical
  unfold prX
  calc ((Finset.univ.filter P).card : ℝ) / 2 ^ N * a = ∑ x ∈ Finset.univ.filter P, a / 2 ^ N := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ Finset.univ.filter P, g x / 2 ^ N := by
        apply Finset.sum_le_sum
        intro x hx
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact hP x (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x, g x / 2 ^ N := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x _ _; exact div_nonneg (hg0 x) (by positivity)

end C64

open MeasureTheory C64 in
theorem C64.talagrand_cor : ∀ (N : ℕ) (A : Set (Cube N)) (W : Cube N → Fin N → ℝ),
    (∀ x i, 0 ≤ W x i) → ∀ t : ℕ, (∀ x, ∑ i, W x i ≤ t) → ∀ γ ε : ℝ, 0 < γ → 0 < ε →
      prSet A * prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) ≤
        Real.exp (-(1 / 4 * ε ^ 2 / (γ * t))) := by
  intro N A W hW0 t ht γ ε hγ hε
  rcases Set.eq_empty_or_nonempty A with hA | hA
  · have : prSet A = 0 := by unfold prSet prX; rw [hA]; simp
    rw [this, zero_mul]; exact (Real.exp_pos _).le
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · have hE : prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) = 0 := by
      apply prX_eq_zero
      rintro x ⟨_, hdist⟩
      have hz : ∀ i, W x i = 0 := by
        intro i
        have h1 := ht x
        rw [ht0] at h1; push_cast at h1
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hW0 x i)).mp
          (le_antisymm h1 (Finset.sum_nonneg (fun i _ => hW0 x i))) i (Finset.mem_univ _)
      have : distWSet (W x) x A = 0 := by
        unfold distWSet distW
        have hf : (fun y => ∑ i ∈ delta x y, W x i) = fun _ => (0 : ℝ) := by
          funext y; simp [hz]
        rw [hf, hA.image_const, csInf_singleton]
      linarith
    rw [hE, mul_zero]; exact (Real.exp_pos _).le
  -- main case
  set P := Measure.pi (fun _ : Fin N => μB) with hP
  have hT := (TalagrandConc1995.thm4_1_1_convex_hull_faithful μB A (MeasurableSet.of_discrete)
    (Measurable.of_discrete)).1
  rw [← hP, lintegral_fintype] at hT
  simp only [hP, P_singleton] at hT
  set g : Cube N → ℝ := fun x => Real.exp ((TalagrandConc.ConvexHull.fc A x).toReal ^ 2 / 4) with hg
  have hg0 : ∀ x, 0 < g x := fun x => Real.exp_pos _
  -- prSet A is positive
  have hPA : (P A).toReal = prSet A := P_set N A
  have hprA : 0 < prSet A := by
    obtain ⟨y, hy⟩ := hA
    unfold prSet prX
    apply div_pos _ (by positivity)
    exact_mod_cast Finset.card_pos.mpr ⟨y, by simp [hy]⟩
  have hPA0 : P A ≠ 0 := by
    intro h; rw [h] at hPA; simp at hPA; linarith
  have hreal : ∑ x, g x / 2 ^ N ≤ 1 / prSet A := by
    have h1 := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hPA0) hT
    rw [ENNReal.toReal_inv, hPA, ENNReal.toReal_sum (fun x _ => by
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top; simp)] at h1
    rw [one_div]
    refine le_trans (le_of_eq ?_) h1
    apply Finset.sum_congr rfl
    intro x _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg0 x).le, ENNReal.toReal_pow, ENNReal.toReal_inv]
    simp [hg, div_eq_mul_inv]
  -- the event forces a large value of g
  set a := Real.exp (ε ^ 2 / (4 * (γ * t))) with ha
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  have hgt : 0 < γ * t := mul_pos hγ htR
  have hev : ∀ x, ((∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) → a ≤ g x := by
    rintro x ⟨hle, hdist⟩
    have h1 := dist_le_fc A hA (W x) (hW0 x) x
    set F := (TalagrandConc.ConvexHull.fc A x).toReal with hF
    have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
    have hS : ∑ i, W x i ^ 2 ≤ γ * t := by
      calc ∑ i, W x i ^ 2 = ∑ i, W x i * W x i := by congr 1; ext i; ring
        _ ≤ ∑ i, γ * W x i := Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_right (hle i) (hW0 x i))
        _ = γ * ∑ i, W x i := by rw [Finset.mul_sum]
        _ ≤ γ * t := mul_le_mul_of_nonneg_left (ht x) hγ.le
    have h2 : Real.sqrt (∑ i, W x i ^ 2) ≤ Real.sqrt (γ * t) := Real.sqrt_le_sqrt hS
    have h3 : ε ≤ Real.sqrt (γ * t) * F := by
      calc ε ≤ distWSet (W x) x A := hdist
        _ ≤ Real.sqrt (∑ i, W x i ^ 2) * F := h1
        _ ≤ Real.sqrt (γ * t) * F := mul_le_mul_of_nonneg_right h2 hF0
    have h4 : ε ^ 2 ≤ (γ * t) * F ^ 2 := by
      have h5 : ε ^ 2 ≤ (Real.sqrt (γ * t) * F) ^ 2 := by
        exact pow_le_pow_left₀ hε.le h3 2
      rw [mul_pow, Real.sq_sqrt hgt.le] at h5
      exact h5
    show Real.exp (ε ^ 2 / (4 * (γ * t))) ≤ Real.exp (F ^ 2 / 4)
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- counting
  have hcount : prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) * a ≤ 1 / prSet A :=
    (prX_mul_le _ g a (fun x => (hg0 x).le) hev).trans hreal
  have ha0 : 0 < a := Real.exp_pos _
  have hfinal : prSet A * prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) ≤ 1 / a := by
    rw [le_div_iff₀ ha0]
    have := mul_le_mul_of_nonneg_left hcount hprA.le
    rw [mul_one_div_cancel hprA.ne'] at this
    linarith
  refine hfinal.trans (le_of_eq ?_)
  rw [ha, one_div, ← Real.exp_neg]
  congr 1
  field_simp

namespace L62

variable {N t d : ℕ}

lemma phase_norm {anc : ℕ} (x : Cube N) (b : QBasis N t anc) : ‖phase x b‖ = 1 := by
  unfold phase
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro j _
  split_ifs <;> simp

lemma phase_eq {anc : ℕ} (x y : Cube N) (b : QBasis N t anc) (h : ∀ i ∈ qset b, x i = y i) :
    phase x b = phase y b := by
  unfold phase
  apply Finset.prod_congr rfl
  intro j _
  have : x (b.1 j).1 = y (b.1 j).1 := h _ (by unfold qset; simp)
  rw [this]

lemma oracle_apply {anc : ℕ} (x : Cube N) (v : QState N t anc) (b : QBasis N t anc) :
    (oracle x v) b = phase x b * v b := rfl

lemma oracle_norm {anc : ℕ} (x : Cube N) (v : QState N t anc) : ‖oracle x v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [oracle_apply, norm_mul, phase_norm, one_mul]

lemma oracle_sub {anc : ℕ} (x : Cube N) (u v : QState N t anc) :
    oracle x u - oracle x v = oracle x (u - v) := by
  ext b
  simp only [PiLp.sub_apply, oracle_apply]
  ring

lemma preAux_norm (A : ParallelQueryAlg N t d) (x : Cube N) :
    ∀ (k : ℕ) (h : k < d), ‖A.preAux x k h‖ = 1
  | 0, h => by
      show ‖A.U ⟨0, h⟩ A.init‖ = 1
      rw [LinearIsometryEquiv.norm_map]; exact A.init_norm
  | k + 1, h => by
      show ‖A.U ⟨k + 1, h⟩ (oracle x (A.preAux x k (Nat.lt_of_succ_lt h)))‖ = 1
      rw [LinearIsometryEquiv.norm_map, oracle_norm]
      exact preAux_norm A x k _

lemma psi_norm (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ d) :
    ‖A.psi r x‖ = 1 := by
  unfold ParallelQueryAlg.psi
  rw [dif_pos ⟨h1, h2⟩]
  exact preAux_norm A x _ _

lemma final_norm (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x : Cube N) : ‖A.finalState x‖ = 1 := by
  unfold ParallelQueryAlg.finalState
  rw [if_pos hd, oracle_norm]
  exact psi_norm A x d hd le_rfl

lemma acc_le_one (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x : Cube N) : A.acc x ≤ 1 := by
  unfold ParallelQueryAlg.acc
  have h := A.M0_contr (A.finalState x)
  rw [final_norm A hd] at h
  have h0 := norm_nonneg (A.M0 (A.finalState x))
  nlinarith

lemma acc_nonneg (A : ParallelQueryAlg N t d) (x : Cube N) : 0 ≤ A.acc x := by
  unfold ParallelQueryAlg.acc; positivity

lemma card_qset {anc : ℕ} (b : QBasis N t anc) : (qset b).card ≤ t := by
  unfold qset
  exact le_trans Finset.card_image_le (by simp)

/-- the total index weight of a unit vector is at most `t` -/
lemma sum_weights_le {anc : ℕ} (v : QState N t anc) (hv : ‖v‖ = 1) :
    ∑ i : Fin N, ∑ b ∈ Finset.univ.filter (fun b : QBasis N t anc => i ∈ qset b), ‖v b‖ ^ 2 ≤ t := by
  have hsum : ∑ b, ‖v b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hv; exact hv
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have : ∀ b : QBasis N t anc, (∑ i : Fin N, if i ∈ qset b then ‖v b‖ ^ 2 else 0) ≤
      t * ‖v b‖ ^ 2 := by
    intro b
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have : (Finset.univ.filter (fun i => i ∈ qset b)) = qset b := by ext; simp
    rw [this]; exact_mod_cast card_qset b
  calc _ ≤ ∑ b : QBasis N t anc, (t : ℝ) * ‖v b‖ ^ 2 := Finset.sum_le_sum (fun b _ => this b)
    _ = t := by rw [← Finset.mul_sum, hsum, mul_one]

lemma sum_w_le (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ d) :
    ∑ i, A.w i r x ≤ t := by
  unfold ParallelQueryAlg.w
  exact sum_weights_le _ (psi_norm A x r h1 h2)

lemma w_nonneg (A : ParallelQueryAlg N t d) (i : Fin N) (r : ℕ) (x : Cube N) : 0 ≤ A.w i r x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- union bound for the hitting projector -/
lemma projHit_sq {anc : ℕ} (B : Finset (Fin N)) (v : QState N t anc) :
    ‖projHit B v‖ ^ 2 ≤
      ∑ i ∈ B, ∑ b ∈ Finset.univ.filter (fun b : QBasis N t anc => i ∈ qset b), ‖v b‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  unfold projHit
  simp only [PiLp.toLp_apply]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [Finset.mem_inter] at hi
    have := Finset.single_le_sum (f := fun i => if i ∈ qset b then ‖v b‖ ^ 2 else 0)
      (fun i _ => by split_ifs <;> positivity) hi.2
    simpa [hi.1] using this
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity)

/-- the last oracle call -/
lemma oracle_step {anc : ℕ} (x y : Cube N) (u v : QState N t anc) :
    ‖oracle x u - oracle y v‖ ≤ ‖u - v‖ + 2 * ‖projHit (delta x y) u‖ := by
  have h1 : ‖oracle x u - oracle y v‖ ≤ ‖oracle x u - oracle y u‖ + ‖oracle y u - oracle y v‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [oracle_sub, oracle_norm] at h1
  have h2 : ‖oracle x u - oracle y u‖ ≤ 2 * ‖projHit (delta x y) u‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    rw [PiLp.sub_apply, oracle_apply, oracle_apply, ← sub_mul, norm_mul, mul_pow]
    unfold projHit
    simp only [PiLp.toLp_apply]
    split_ifs with h
    · have : ‖phase x b - phase y b‖ ≤ 2 := by
        calc ‖phase x b - phase y b‖ ≤ ‖phase x b‖ + ‖phase y b‖ := norm_sub_le _ _
          _ = 2 := by rw [phase_norm, phase_norm]; norm_num
      have h0 := norm_nonneg (phase x b - phase y b)
      have : ‖phase x b - phase y b‖ ^ 2 ≤ 2 ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    · have : phase x b = phase y b := by
        apply phase_eq
        intro i hi
        by_contra hne
        apply h
        exact ⟨i, Finset.mem_inter.mpr ⟨hi, by unfold delta; simp [hne]⟩⟩
      rw [this, sub_self]; simp
  linarith

end L62

namespace L62

variable {N t d : ℕ}

lemma chain (A : ParallelQueryAlg N t d) (x y : Cube N) :
    ∀ r : ℕ, 1 ≤ r → r ≤ d →
      ‖A.psi r x - A.psi r y‖ ≤ 2 * ∑ r' ∈ Finset.Ico 1 r, ‖projHit (delta x y) (A.psi r' x)‖
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, _ => by
      have := (proposition_B_1 N t d A x y).1
      rw [this]; simp
  | r + 2, _, h2 => by
      have hB := ((proposition_B_1 N t d A x y).2.1 (r + 2) (by omega) h2).1
      have ih := chain A x y (r + 1) (by omega) (by omega)
      rw [show r + 2 - 1 = r + 1 by omega] at hB
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1)]
      linarith

lemma final_chain (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x y : Cube N) :
    ‖A.finalState x - A.finalState y‖ ≤
      2 * ∑ r ∈ Finset.Icc 1 d, ‖projHit (delta x y) (A.psi r x)‖ := by
  unfold ParallelQueryAlg.finalState
  rw [if_pos hd, if_pos hd]
  have h1 := oracle_step x y (A.psi d x) (A.psi d y)
  have h2 := chain A x y d hd le_rfl
  have : Finset.Icc 1 d = Finset.Ico 1 (d + 1) := rfl
  rw [this, Finset.sum_Ico_succ_top (by omega : 1 ≤ d)]
  linarith

/-- the total weight vector -/
noncomputable def Wv (A : ParallelQueryAlg N t d) (x : Cube N) : Fin N → ℝ := fun i => A.W i x

lemma dist_lower (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x y : Cube N) :
    ‖A.finalState x - A.finalState y‖ ^ 2 ≤ 4 * d * distW (Wv A x) x y := by
  have h1 := final_chain A hd x y
  set a : ℕ → ℝ := fun r => ‖projHit (delta x y) (A.psi r x)‖ with ha
  have hcs : (∑ r ∈ Finset.Icc 1 d, a r) ^ 2 ≤ (Finset.Icc 1 d).card * ∑ r ∈ Finset.Icc 1 d, a r ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.Icc 1 d).card : ℝ) = d := by simp
  have hproj : ∀ r ∈ Finset.Icc 1 d, a r ^ 2 ≤ ∑ i ∈ delta x y, A.w i r x := by
    intro r _
    exact projHit_sq (delta x y) (A.psi r x)
  have hsum : ∑ r ∈ Finset.Icc 1 d, a r ^ 2 ≤ distW (Wv A x) x y := by
    unfold distW Wv ParallelQueryAlg.W
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum hproj
  have h0 : 0 ≤ ‖A.finalState x - A.finalState y‖ := norm_nonneg _
  have hS0 : 0 ≤ ∑ r ∈ Finset.Icc 1 d, a r := Finset.sum_nonneg (fun r _ => norm_nonneg _)
  calc ‖A.finalState x - A.finalState y‖ ^ 2 ≤ (2 * ∑ r ∈ Finset.Icc 1 d, a r) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ = 4 * (∑ r ∈ Finset.Icc 1 d, a r) ^ 2 := by ring
    _ ≤ 4 * (d * ∑ r ∈ Finset.Icc 1 d, a r ^ 2) := by rw [← hcard]; linarith
    _ ≤ 4 * d * distW (Wv A x) x y := by
        have := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
        linarith

lemma sep (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x y : Cube N) (hx : x ∈ A.RejSet)
    (hy : y ∈ A.AccSet) : 1 / 36 ≤ ‖A.finalState x - A.finalState y‖ ^ 2 := by
  have hB := (proposition_B_1 N t d A x y).2.2
  have hfx : A.acc x ≤ 1 / 3 := hx
  have hfy : 2 / 3 ≤ A.acc y := hy
  have hx0 := acc_nonneg A x
  have hy1 := acc_le_one A hd y
  set sx := Real.sqrt (A.acc x) with hsx
  set sy := Real.sqrt (A.acc y) with hsy
  have hsx0 : 0 ≤ sx := Real.sqrt_nonneg _
  have hsy0 : 0 ≤ sy := Real.sqrt_nonneg _
  have hsx2 : sx ^ 2 = A.acc x := Real.sq_sqrt hx0
  have hsy2 : sy ^ 2 = A.acc y := Real.sq_sqrt (by linarith)
  have hsx1 : sx ≤ 1 := by nlinarith
  have hsy1 : sy ≤ 1 := by nlinarith
  have hdiff : 1 / 6 ≤ sy - sx := by nlinarith
  have h2 : 0 ≤ (Real.sqrt (1 - A.acc x) - Real.sqrt (1 - A.acc y)) ^ 2 := sq_nonneg _
  nlinarith

end L62

namespace L62

lemma prX_mono' {N : ℕ} (P Q : Cube N → Prop) (h : ∀ x, P x → Q x) : prX P ≤ prX Q := by
  classical
  unfold prX
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact h x hx)

end L62


namespace L72

open C64

variable {N : ℕ}

/-- marginal probability `Pr_{S ∼ D}[i ∈ S]` -/
noncomputable def pm (D : SetDist N) (i : Fin N) : ℝ := prS D (fun S => i ∈ S)

lemma prS_eq (D : SetDist N) (P : Finset (Fin N) → Prop) [DecidablePred P] :
    prS D P = ∑ S, if P S then D S else 0 := by
  unfold prS; rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  congr

lemma prS_nonneg (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (P : Finset (Fin N) → Prop) : 0 ≤ prS D P := by
  classical
  rw [prS_eq]; exact Finset.sum_nonneg (fun S _ => by split_ifs <;> simp [hD S])

lemma prS_mono (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (P Q : Finset (Fin N) → Prop)
    (h : ∀ S, P S → Q S) : prS D P ≤ prS D Q := by
  classical
  rw [prS_eq, prS_eq]
  apply Finset.sum_le_sum
  intro S _
  by_cases hP : P S
  · rw [if_pos hP, if_pos (h S hP)]
  · rw [if_neg hP]; split_ifs <;> simp [hD S]

lemma prS_or (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (P Q : Finset (Fin N) → Prop) :
    prS D (fun S => P S ∨ Q S) ≤ prS D P + prS D Q := by
  classical
  rw [prS_eq, prS_eq, prS_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  by_cases hP : P S <;> by_cases hQ : Q S <;> simp [hP, hQ, hD S]

lemma prS_union_bound (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (B : Finset (Fin N)) :
    prS D (fun S => (S ∩ B).Nonempty) ≤ ∑ i ∈ B, pm D i := by
  classical
  unfold pm
  simp only [prS_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : (S ∩ B).Nonempty
  · rw [if_pos h]
    obtain ⟨i, hi⟩ := h
    rw [Finset.mem_inter] at hi
    have := Finset.single_le_sum (f := fun i => if i ∈ S then D S else 0)
      (fun i _ => by split_ifs <;> simp [hD S]) hi.2
    simpa [hi.1] using this
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hD S])

lemma sum_pm_le (D : SetDist N) (hD : IsSetDist D) (t : ℕ) (hsupp : SupportedLE D t) :
    ∑ i, pm D i ≤ t := by
  classical
  unfold pm
  simp only [prS_eq]
  rw [Finset.sum_comm]
  calc ∑ S, ∑ i : Fin N, (if i ∈ S then D S else 0) = ∑ S, (S.card : ℝ) * D S := by
        apply Finset.sum_congr rfl
        intro S _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        simp
    _ ≤ ∑ S, (t : ℝ) * D S := by
        apply Finset.sum_le_sum
        intro S _
        by_cases hS : t < S.card
        · rw [hsupp S hS]; simp
        · rw [not_lt] at hS
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (hD.1 S)
    _ = t := by rw [← Finset.mul_sum, hD.2, mul_one]

lemma chunk (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) (γ : ℝ)
    (hsp : IsSpread D m γ) :
    ∀ k : ℕ, ∀ B : Finset (Fin N), B.card ≤ k →
      prS D (fun S => (S ∩ B).Nonempty) ≤ γ + γ * B.card / m := by
  have hγ_of : ∀ T : Finset (Fin N), T.card = m → prS D (fun S => (S ∩ T).Nonempty) < γ := by
    intro T hT
    by_contra h
    exact hsp ⟨T, hT, not_lt.mp h⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  intro k
  induction k with
  | zero =>
    intro B hB
    have : B = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    have : prS D (fun S => (S ∩ ∅).Nonempty) = 0 := by
      classical
      rw [prS_eq]; simp
    rw [this]
    have hγ0 : 0 ≤ γ := by
      obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
        (by simpa using hmN)
      have := hγ_of T hT
      have := prS_nonneg D hD (fun S => (S ∩ T).Nonempty)
      linarith
    simp; linarith
  | succ k ih =>
    intro B hB
    by_cases hBm : B.card ≤ m
    · obtain ⟨T, hBT, hT⟩ := Finset.exists_superset_card_eq hBm (by simpa using hmN)
      have h1 : prS D (fun S => (S ∩ B).Nonempty) ≤ prS D (fun S => (S ∩ T).Nonempty) := by
        apply prS_mono D hD
        intro S hS
        obtain ⟨i, hi⟩ := hS
        rw [Finset.mem_inter] at hi
        exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, hBT hi.2⟩⟩
      have h2 := hγ_of T hT
      have h3 : 0 ≤ γ * B.card / m := by
        have := prS_nonneg D hD (fun S => (S ∩ T).Nonempty)
        have hγ0 : 0 ≤ γ := by linarith
        positivity
      linarith
    · rw [not_le] at hBm
      obtain ⟨C, hCB, hC⟩ := Finset.exists_subset_card_eq (show m ≤ B.card by omega)
      have hsplit : prS D (fun S => (S ∩ B).Nonempty) ≤
          prS D (fun S => (S ∩ C).Nonempty) + prS D (fun S => (S ∩ (B \ C)).Nonempty) := by
        refine le_trans (prS_mono D hD _ (fun S => (S ∩ C).Nonempty ∨ (S ∩ (B \ C)).Nonempty) ?_)
          (prS_or D hD _ _)
        intro S hS
        obtain ⟨i, hi⟩ := hS
        rw [Finset.mem_inter] at hi
        by_cases hiC : i ∈ C
        · left; exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, hiC⟩⟩
        · right; exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, Finset.mem_sdiff.mpr ⟨hi.2, hiC⟩⟩⟩
      have hcard : (B \ C).card = B.card - m := by rw [Finset.card_sdiff_of_subset hCB, hC]
      have hih := ih (B \ C) (by omega)
      have hC1 : prS D (fun S => (S ∩ C).Nonempty) ≤ γ := (hγ_of C hC).le
      rw [hcard, Nat.cast_sub (by omega)] at hih
      have : γ + γ * ((B.card : ℝ) - m) / m = γ * B.card / m := by
        field_simp; ring
      linarith

lemma distD_le (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) (γ : ℝ)
    (hγ : 0 < γ) (hsp : IsSpread D m γ) (x y : Cube N) :
    distD D x y ≤ γ + distW (fun i => min (pm D i) (γ / m)) x y := by
  classical
  unfold distD distW
  set Δ := delta x y
  set H := Δ.filter (fun i => γ / m < pm D i) with hH
  set L := Δ.filter (fun i => ¬ (γ / m < pm D i)) with hLdef
  have h1 : prS D (fun S => (S ∩ Δ).Nonempty) ≤
      prS D (fun S => (S ∩ H).Nonempty) + prS D (fun S => (S ∩ L).Nonempty) := by
    refine le_trans (prS_mono D hD _ (fun S => (S ∩ H).Nonempty ∨ (S ∩ L).Nonempty) ?_)
      (prS_or D hD _ _)
    intro S hS
    obtain ⟨i, hi⟩ := hS
    rw [Finset.mem_inter] at hi
    by_cases hiH : γ / m < pm D i
    · left; exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, Finset.mem_filter.mpr ⟨hi.2, hiH⟩⟩⟩
    · right; exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, Finset.mem_filter.mpr ⟨hi.2, hiH⟩⟩⟩
  have h2 := chunk D hD m hm1 hmN γ hsp H.card H le_rfl
  have h3 := prS_union_bound D hD L
  have hsum : ∑ i ∈ Δ, min (pm D i) (γ / m) =
      ∑ i ∈ H, min (pm D i) (γ / m) + ∑ i ∈ L, min (pm D i) (γ / m) :=
    (Finset.sum_filter_add_sum_filter_not Δ _ _).symm
  have hHsum : ∑ i ∈ H, min (pm D i) (γ / m) = γ * H.card / m := by
    rw [Finset.sum_congr rfl (fun i hi => min_eq_right (Finset.mem_filter.mp hi).2.le)]
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hLsum : ∑ i ∈ L, min (pm D i) (γ / m) = ∑ i ∈ L, pm D i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact min_eq_left (not_lt.mp (Finset.mem_filter.mp hi).2)
  rw [hsum, hHsum, hLsum]
  linarith

end L72

open C64 L62 L72 in
theorem L72.main : ∃ c : ℝ, 0 < c ∧ ∀ (N t : ℕ) (A : Set (Cube N)) (D : Cube N → SetDist N),
    (∀ x, IsSetDist (D x) ∧ SupportedLE (D x) t) → ∀ m : ℕ, 1 ≤ m → m ≤ N →
    ∀ γ τ : ℝ, 0 < γ → γ < τ →
      prSet A * prX (fun x => τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) ≤
        Real.exp (-(c * (τ - γ) ^ 2 * m / (γ * t))) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro N t A D hD m hm1 hmN γ τ hγ hγτ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  rcases Set.eq_empty_or_nonempty A with hA | hA
  · have : prSet A = 0 := by unfold prSet prX; rw [hA]; simp
    rw [this, zero_mul]; exact (Real.exp_pos _).le
  set W : Cube N → Fin N → ℝ := fun x i => min (pm (D x) i) (γ / m) with hW
  have hW0 : ∀ x i, 0 ≤ W x i := fun x i =>
    le_min (prS_nonneg (D x) (hD x).1.1 _) (by positivity)
  have hWt : ∀ x, ∑ i, W x i ≤ t := by
    intro x
    exact (Finset.sum_le_sum (fun i _ => min_le_left _ _)).trans (sum_pm_le (D x) (hD x).1 t (hD x).2)
  have hT := talagrand_cor N A W hW0 t hWt (γ / m) (τ - γ) (by positivity) (by linarith)
  have hincl : prX (fun x => τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) ≤
      prX (fun x => (∀ i, W x i ≤ γ / m) ∧ τ - γ ≤ distWSet (W x) x A) := by
    apply prX_mono'
    rintro x ⟨hdist, hsp⟩
    refine ⟨fun i => min_le_right _ _, ?_⟩
    unfold distWSet
    apply le_csInf (hA.image _)
    rintro _ ⟨y, hy, rfl⟩
    have h1 := distD_le (D x) (hD x).1.1 m hm1 hmN γ hγ hsp x y
    have hbdd : BddBelow ((fun y => distD (D x) x y) '' A) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, _, rfl⟩
      exact prS_nonneg (D x) (hD x).1.1 _
    have h2 : distDSet (D x) x A ≤ distD (D x) x y := csInf_le hbdd ⟨y, hy, rfl⟩
    show τ - γ ≤ distW (W x) x y
    have : distW (W x) x y = distW (fun i => min (pm (D x) i) (γ / m)) x y := rfl
    linarith
  have hprA0 : 0 ≤ prSet A := by unfold prSet prX; positivity
  have hexp : -(1 / 4 * (τ - γ) ^ 2 / (γ / m * t)) = -(1 / 4 * (τ - γ) ^ 2 * m / (γ * t)) := by
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · rw [ht0]; simp
    · have htR : (0 : ℝ) < t := by exact_mod_cast htpos
      field_simp
  rw [hexp] at hT
  calc prSet A * prX (fun x => τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ)
      ≤ prSet A * prX (fun x => (∀ i, W x i ≤ γ / m) ∧ τ - γ ≤ distWSet (W x) x A) :=
        mul_le_mul_of_nonneg_left hincl hprA0
    _ ≤ _ := hT

namespace L74

open C64 L62 L72

variable {N t d : ℕ}

lemma unionLaw_nil (S : Finset (Fin N)) : unionLaw ([] : List (SetDist N)) S = if S = ∅ then 1 else 0 := by
  classical
  simp only [unionLaw]

lemma unionLaw_cons (D : SetDist N) (Ds : List (SetDist N)) (S : Finset (Fin N)) :
    unionLaw (D :: Ds) S = ∑ p : Finset (Fin N) × Finset (Fin N),
      if p.1 ∪ p.2 = S then D p.1 * unionLaw Ds p.2 else 0 := by
  classical
  simp only [unionLaw]
  rw [Finset.sum_filter]

lemma unionLaw_props (t : ℕ) : ∀ (Ds : List (SetDist N)),
    (∀ D ∈ Ds, IsSetDist D ∧ SupportedLE D t) →
      IsSetDist (unionLaw Ds) ∧ SupportedLE (unionLaw Ds) (t * Ds.length)
  | [], _ => by
      classical
      refine ⟨⟨fun S => by rw [unionLaw_nil]; split_ifs <;> norm_num, ?_⟩, ?_⟩
      · simp only [unionLaw_nil]
        rw [Finset.sum_ite_eq']; simp
      · intro S hS
        rw [unionLaw_nil, if_neg]
        intro h; rw [h] at hS; simp at hS
  | D :: Ds, h => by
      classical
      have hD := h D (List.mem_cons_self)
      have hDs := unionLaw_props t Ds (fun D' hD' => h D' (List.mem_cons_of_mem _ hD'))
      obtain ⟨⟨hU0, hU1⟩, hUs⟩ := hDs
      obtain ⟨⟨hD0, hD1⟩, hDsupp⟩ := hD
      refine ⟨⟨fun S => ?_, ?_⟩, ?_⟩
      · rw [unionLaw_cons]
        exact Finset.sum_nonneg (fun p _ => by
          split_ifs
          · exact mul_nonneg (hD0 _) (hU0 _)
          · exact le_refl 0)
      · simp only [unionLaw_cons]
        rw [Finset.sum_comm]
        have : ∀ p : Finset (Fin N) × Finset (Fin N),
            (∑ S : Finset (Fin N), if p.1 ∪ p.2 = S then D p.1 * unionLaw Ds p.2 else 0) =
              D p.1 * unionLaw Ds p.2 := by
          intro p; rw [Finset.sum_ite_eq]; simp
        rw [Finset.sum_congr rfl (fun p _ => this p), Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, hU1, mul_one]
        exact hD1
      · intro S hS
        rw [unionLaw_cons]
        apply Finset.sum_eq_zero
        intro p _
        split_ifs with hp
        · have hc : S.card ≤ p.1.card + p.2.card := by rw [← hp]; exact Finset.card_union_le _ _
          rw [List.length_cons] at hS
          by_cases h1 : t < p.1.card
          · rw [hDsupp _ h1, zero_mul]
          · have h2 : t * Ds.length < p.2.card := by
              rw [not_lt] at h1
              have : t * (Ds.length + 1) = t * Ds.length + t := by ring
              omega
            rw [hUs _ h2, mul_zero]
        · rfl

/-- the round-`r` set distribution is a distribution supported on sets of size `≤ t` -/
lemma Dx_props (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ d) :
    IsSetDist (A.Dx r x) ∧ SupportedLE (A.Dx r x) t := by
  classical
  refine ⟨⟨fun S => Finset.sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩, ?_⟩
  · unfold ParallelQueryAlg.Dx ParallelQueryAlg.wSet
    have hsum : ∑ b, ‖(A.psi r x) b‖ ^ 2 = 1 := by
      have hv := psi_norm A x r h1 h2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hv; exact hv
    rw [← hsum]
    exact Finset.sum_fiberwise _ qset _
  · intro S hS
    unfold ParallelQueryAlg.Dx ParallelQueryAlg.wSet
    apply Finset.sum_eq_zero
    intro b hb
    exfalso
    have := card_qset b
    rw [(Finset.mem_filter.mp hb).2] at this
    omega

lemma projHit_sq_eq (A : ParallelQueryAlg N t d) (x y : Cube N) (r : ℕ) :
    ‖projHit (delta x y) (A.psi r x)‖ ^ 2 = prS (A.Dx r x) (fun S => ∃ i ∈ S, x i ≠ y i) := by
  classical
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [prS_eq]
  unfold ParallelQueryAlg.Dx ParallelQueryAlg.wSet
  have hfib : ∀ S : Finset (Fin N), (if (∃ i ∈ S, x i ≠ y i) then
      ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => qset b = S), ‖(A.psi r x) b‖ ^ 2 else 0) =
      ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => qset b = S),
        (if (∃ i ∈ qset b, x i ≠ y i) then ‖(A.psi r x) b‖ ^ 2 else 0) := by
    intro S
    split_ifs with h
    · apply Finset.sum_congr rfl
      intro b hb
      rw [(Finset.mem_filter.mp hb).2, if_pos h]
    · symm
      apply Finset.sum_eq_zero
      intro b hb
      rw [(Finset.mem_filter.mp hb).2, if_neg h]
  rw [Finset.sum_congr rfl (fun S _ => hfib S)]
  rw [Finset.sum_fiberwise]
  apply Finset.sum_congr rfl
  intro b _
  unfold projHit
  simp only [PiLp.toLp_apply]
  have hiff : (qset b ∩ delta x y).Nonempty ↔ ∃ i ∈ qset b, x i ≠ y i := by
    constructor
    · rintro ⟨i, hi⟩
      rw [Finset.mem_inter] at hi
      exact ⟨i, hi.1, by unfold delta at hi; simpa using hi.2⟩
    · rintro ⟨i, hi, hne⟩
      exact ⟨i, Finset.mem_inter.mpr ⟨hi, by unfold delta; simp [hne]⟩⟩
  by_cases h : ∃ i ∈ qset b, x i ≠ y i
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; simp

lemma spread_mono (D : SetDist N) (m : ℕ) (γ γ' : ℝ) (h : IsSpread D m γ) (hle : γ ≤ γ') :
    IsSpread D m γ' := by
  rintro ⟨T, hT, hhit⟩
  exact h ⟨T, hT, le_trans hle hhit⟩

end L74

namespace L74

open C64 L62 L72

variable {N t d : ℕ}

lemma supp_mono (D : SetDist N) (a b : ℕ) (h : SupportedLE D a) (hab : a ≤ b) : SupportedLE D b :=
  fun S hS => h S (by omega)

lemma Dquad_props (A : ParallelQueryAlg N t d) (x : Cube N) :
    IsSetDist (A.Dquad d x) ∧ SupportedLE (A.Dquad d x) (t * d ^ 3) := by
  unfold ParallelQueryAlg.Dquad quadLaw
  set Ls := (List.finRange d).flatMap
    (fun k : Fin d => List.replicate ((d - k.val) ^ 2) (A.Dx (k.val + 1) x)) with hLs
  have hmem : ∀ D ∈ Ls, IsSetDist D ∧ SupportedLE D t := by
    intro D hD
    rw [hLs, List.mem_flatMap] at hD
    obtain ⟨k, _, hk⟩ := hD
    rw [List.mem_replicate] at hk
    rw [hk.2]
    exact Dx_props A x (k.val + 1) (by omega) (by omega)
  obtain ⟨h1, h2⟩ := unionLaw_props t Ls hmem
  refine ⟨h1, supp_mono _ _ _ h2 ?_⟩
  apply Nat.mul_le_mul_left
  rw [hLs, List.length_flatMap]
  have : ∀ n ∈ (List.finRange d).map
      (fun k : Fin d => (List.replicate ((d - k.val) ^ 2) (A.Dx (k.val + 1) x)).length), n ≤ d ^ 2 := by
    intro n hn
    rw [List.mem_map] at hn
    obtain ⟨k, _, rfl⟩ := hn
    rw [List.length_replicate]
    exact Nat.pow_le_pow_left (by omega) 2
  have h3 := List.sum_le_card_nsmul _ _ this
  rw [List.length_map, List.length_finRange, smul_eq_mul] at h3
  calc _ ≤ d * d ^ 2 := h3
    _ = d ^ 3 := by ring

lemma prS_congr (D : SetDist N) (P Q : Finset (Fin N) → Prop) (h : ∀ S, P S ↔ Q S) :
    prS D P = prS D Q := by
  classical
  rw [prS_eq, prS_eq]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hP : P S
  · rw [if_pos hP, if_pos ((h S).mp hP)]
  · rw [if_neg hP, if_neg (fun hQ => hP ((h S).mpr hQ))]

lemma key_sep (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x y : Cube N) (hx : x ∈ A.RejSet)
    (hy : y ∈ A.AccSet) : 1 / 432 ≤ distD (A.Dquad d x) x y := by
  have hc76 := claim_7_6 N t d A x d hd le_rfl y
  have hdist : distD (A.Dquad d x) x y = prS (A.Dquad d x) (fun S => ∃ i ∈ S, x i ≠ y i) := by
    unfold distD
    apply prS_congr
    intro S
    constructor
    · rintro ⟨i, hi⟩
      rw [Finset.mem_inter] at hi
      exact ⟨i, hi.1, by unfold delta at hi; simpa using hi.2⟩
    · rintro ⟨i, hi, hne⟩
      exact ⟨i, Finset.mem_inter.mpr ⟨hi, by unfold delta; simp [hne]⟩⟩
  rw [hdist]
  have hsum : ∑ r' ∈ Finset.Icc 1 d, Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i)) =
      ∑ r' ∈ Finset.Icc 1 d, ‖projHit (delta x y) (A.psi r' x)‖ := by
    apply Finset.sum_congr rfl
    intro r' _
    rw [← projHit_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  have h1 := final_chain A hd x y
  have h2 := sep A hd x y hx hy
  have h3 : 1 / 6 ≤ ‖A.finalState x - A.finalState y‖ := by
    have h0 := norm_nonneg (A.finalState x - A.finalState y)
    nlinarith
  have h4 : 1 / 12 ≤ ∑ r' ∈ Finset.Icc 1 d, Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i)) := by
    rw [hsum]; linarith
  have h5 : 1 / 144 ≤ min 1 ((∑ r' ∈ Finset.Icc 1 d,
      Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i))) ^ 2) := by
    apply le_min (by norm_num)
    nlinarith
  linarith

end L74

namespace L74

lemma prX_le_one {N : ℕ} (P : Cube N → Prop) : prX P ≤ 1 := by
  classical
  unfold prX
  rw [div_le_one (by positivity)]
  have := Finset.card_filter_le (Finset.univ : Finset (Cube N)) P
  have h2 : (Finset.univ : Finset (Cube N)).card = 2 ^ N := by simp
  rw [h2] at this
  exact_mod_cast this

end L74


namespace L72

/-- the statement of Lemma 7.2 with an explicit constant -/
def Spec (c₇ : ℝ) : Prop := ∀ (N t : ℕ) (A : Set (Cube N)) (D : Cube N → SetDist N),
      (∀ x, IsSetDist (D x) ∧ SupportedLE (D x) t) → ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∀ γ τ : ℝ, 0 < γ → γ < τ →
        prSet A * prX (fun x => τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) ≤
          Real.exp (-(c₇ * (τ - γ) ^ 2 * m / (γ * t)))

end L72

namespace L73

open C64 L62 L72 L74

attribute [local instance] Classical.propDecidable

variable {N t d : ℕ}

lemma projHit_sub {anc : ℕ} (B : Finset (Fin N)) (u v : QState N t anc) :
    projHit B u - projHit B v = projHit B (u - v) := by
  ext b
  simp only [projHit, PiLp.sub_apply, PiLp.toLp_apply]
  split_ifs <;> simp

lemma projHit_le {anc : ℕ} (B : Finset (Fin N)) (v : QState N t anc) : ‖projHit B v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro b _
  simp only [projHit, PiLp.toLp_apply]
  split_ifs <;> simp

lemma prS_Dx_eq (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ) (P : Finset (Fin N) → Prop) :
    prS (A.Dx r x) P = ∑ b, (if P (qset b) then ‖(A.psi r x) b‖ ^ 2 else 0) := by
  classical
  rw [prS_eq]
  unfold ParallelQueryAlg.Dx ParallelQueryAlg.wSet
  have hfib : ∀ S : Finset (Fin N), (if P S then
      ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => qset b = S), ‖(A.psi r x) b‖ ^ 2 else 0) =
      ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => qset b = S),
        (if P (qset b) then ‖(A.psi r x) b‖ ^ 2 else 0) := by
    intro S
    split_ifs with h
    · apply Finset.sum_congr rfl
      intro b hb
      rw [(Finset.mem_filter.mp hb).2, if_pos h]
    · symm
      apply Finset.sum_eq_zero
      intro b hb
      rw [(Finset.mem_filter.mp hb).2, if_neg h]
  rw [Finset.sum_congr rfl (fun S _ => hfib S)]
  exact Finset.sum_fiberwise _ qset _

lemma fT_eq (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ) (T : Finset (Fin N)) :
    prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) = ‖projHit T (A.psi r x)‖ ^ 2 := by
  classical
  rw [prS_Dx_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  apply Finset.sum_congr rfl
  intro b _
  unfold projHit
  simp only [PiLp.toLp_apply]
  split_ifs <;> simp

lemma w_eq_prS (A : ParallelQueryAlg N t d) (i : Fin N) (r : ℕ) (x : Cube N) :
    A.w i r x = prS (A.Dx r x) (fun S => i ∈ S) := by
  classical
  rw [prS_Dx_eq]
  unfold ParallelQueryAlg.w
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  congr

lemma sqrt_fT_lip (A : ParallelQueryAlg N t d) (r : ℕ) (T : Finset (Fin N)) (x y : Cube N) :
    |Real.sqrt (prS (A.Dx r x) (fun S => (S ∩ T).Nonempty)) -
      Real.sqrt (prS (A.Dx r y) (fun S => (S ∩ T).Nonempty))| ≤ ‖A.psi r x - A.psi r y‖ := by
  rw [fT_eq, fT_eq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  calc |‖projHit T (A.psi r x)‖ - ‖projHit T (A.psi r y)‖|
      ≤ ‖projHit T (A.psi r x) - projHit T (A.psi r y)‖ := abs_norm_sub_norm_le _ _
    _ = ‖projHit T (A.psi r x - A.psi r y)‖ := by rw [projHit_sub]
    _ ≤ ‖A.psi r x - A.psi r y‖ := projHit_le _ _

lemma Dquad_props_r (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ) (hr : r ≤ d) :
    IsSetDist (A.Dquad r x) ∧ SupportedLE (A.Dquad r x) (t * r ^ 3) := by
  unfold ParallelQueryAlg.Dquad quadLaw
  set Ls := (List.finRange r).flatMap
    (fun k : Fin r => List.replicate ((r - k.val) ^ 2) (A.Dx (k.val + 1) x)) with hLs
  have hmem : ∀ D ∈ Ls, IsSetDist D ∧ SupportedLE D t := by
    intro D hD
    rw [hLs, List.mem_flatMap] at hD
    obtain ⟨k, _, hk⟩ := hD
    rw [List.mem_replicate] at hk
    rw [hk.2]
    exact Dx_props A x (k.val + 1) (by omega) (by omega)
  obtain ⟨h1, h2⟩ := unionLaw_props t Ls hmem
  refine ⟨h1, supp_mono _ _ _ h2 ?_⟩
  apply Nat.mul_le_mul_left
  rw [hLs, List.length_flatMap]
  have : ∀ n ∈ (List.finRange r).map
      (fun k : Fin r => (List.replicate ((r - k.val) ^ 2) (A.Dx (k.val + 1) x)).length), n ≤ r ^ 2 := by
    intro n hn
    rw [List.mem_map] at hn
    obtain ⟨k, _, rfl⟩ := hn
    rw [List.length_replicate]
    exact Nat.pow_le_pow_left (by omega) 2
  have h3 := List.sum_le_card_nsmul _ _ this
  rw [List.length_map, List.length_finRange, smul_eq_mul] at h3
  calc _ ≤ r * r ^ 2 := h3
    _ = r ^ 3 := by ring

lemma Ew_le (A : ParallelQueryAlg N t d) (η : ℝ) (hreg : A.IsRegular η) (i : Fin N) (r : ℕ)
    (hr1 : 1 ≤ r) (hrd : r ≤ d) : EX (fun x => A.w i r x) ≤ η := by
  refine le_trans ?_ (hreg i)
  unfold ParallelQueryAlg.EW EX
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  unfold ParallelQueryAlg.W
  exact Finset.single_le_sum (f := fun r => A.w i r x) (fun r _ => w_nonneg A i r x)
    (Finset.mem_Icc.mpr ⟨hr1, hrd⟩)

lemma prX_markov {N : ℕ} (f : Cube N → ℝ) (hf : ∀ x, 0 ≤ f x) (a : ℝ) (ha : 0 < a) :
    prX (fun x => a ≤ f x) * a ≤ EX f := by
  classical
  unfold prX EX
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc ((Finset.univ.filter (fun x => a ≤ f x)).card : ℝ) * a
      = ∑ x ∈ Finset.univ.filter (fun x => a ≤ f x), a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x => a ≤ f x), f x :=
        Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    _ ≤ ∑ x, f x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => hf x)

lemma prX_compl {N : ℕ} (P : Cube N → Prop) : prX P + prX (fun x => ¬ P x) = 1 := by
  classical
  unfold prX
  rw [← add_div, div_eq_one_iff_eq (by positivity)]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Cube N))) P
  have h2 : (Finset.univ : Finset (Cube N)).card = 2 ^ N := by simp
  rw [h2] at this
  have h3 : ((Finset.univ.filter P).card : ℝ) + ((Finset.univ.filter (fun x => ¬ P x)).card : ℝ)
      = 2 ^ N := by exact_mod_cast this
  convert h3

lemma prX_eq {N : ℕ} (P : Cube N → Prop) [DecidablePred P] :
    prX P = ((Finset.univ.filter P).card : ℝ) / 2 ^ N := by
  unfold prX
  congr

lemma prX_exists_set {N : ℕ} {ι : Type} (S : Finset ι) (Q : ι → Cube N → Prop) :
    prX (fun x => ∃ T ∈ S, Q T x) ≤ ∑ T ∈ S, prX (Q T) := by
  classical
  rw [prX_eq]
  simp only [prX_eq]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : Finset.univ.filter (fun x => ∃ T ∈ S, Q T x) ⊆
      S.biUnion (fun T => Finset.univ.filter (Q T)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  exact_mod_cast h2

end L73

namespace L73

open C64 L62 L72 L74

variable {N t d : ℕ}

lemma perT (c₇ : ℝ) (hc₇ : 0 < c₇)
    (h72 : ∀ (N t : ℕ) (A : Set (Cube N)) (D : Cube N → SetDist N),
      (∀ x, IsSetDist (D x) ∧ SupportedLE (D x) t) → ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∀ γ τ : ℝ, 0 < γ → γ < τ →
        prSet A * prX (fun x => τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) ≤
          Real.exp (-(c₇ * (τ - γ) ^ 2 * m / (γ * t))))
    (A : ParallelQueryAlg N t d) (m : ℕ → ℕ) (γ : ℕ → ℝ)
    (hm : ∀ r ∈ Finset.Icc 1 d, 1 ≤ m r ∧ m r ≤ N)
    (hmono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ d → m r₂ ≤ m r₁)
    (r : ℕ) (hr2 : 2 ≤ r) (hrd : r ≤ d) (η : ℝ) (hreg : A.IsRegular η)
    (hη : η ≤ γ r / (4 * m r))
    (hC : 384 * ∑ r' ∈ Finset.Icc 1 (r - 1), γ r' * ((r : ℝ) - r') ^ 2 ≤ γ r)
    (hγ0 : 0 < γ r) (hγ1 : γ r ≤ 1) (ht : 1 ≤ t) (T : Finset (Fin N)) (hT : T.card = m r) :
    prX (fun x => γ r ≤ prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) ∧ x ∈ A.Good7 m γ (r - 1)) ≤
      Real.exp (-(c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3))) := by
  set f : Cube N → ℝ := fun x => prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) with hf
  have hD : ∀ x, ∀ S, 0 ≤ A.Dx r x S := fun x S => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hf0 : ∀ x, 0 ≤ f x := fun x => prS_nonneg _ (hD x) _
  have hr1 : 1 ≤ r := by omega
  have hmr := hm r (Finset.mem_Icc.mpr ⟨hr1, hrd⟩)
  have hmr1 := hm (r - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  -- the mean of f
  have hEf : EX f ≤ γ r / 4 := by
    have h1 : ∀ x, f x ≤ ∑ i ∈ T, A.w i r x := by
      intro x
      rw [hf]; simp only
      refine (prS_union_bound _ (hD x) T).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro i _
      rw [w_eq_prS]; rfl
    have h2 : EX f ≤ ∑ i ∈ T, EX (fun x => A.w i r x) := by
      unfold EX
      rw [← Finset.sum_div, Finset.sum_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum (fun x _ => h1 x)
    have h3 : ∑ i ∈ T, EX (fun x => A.w i r x) ≤ ∑ i ∈ T, η :=
      Finset.sum_le_sum (fun i _ => Ew_le A η hreg i r hr1 hrd)
    rw [Finset.sum_const, hT, nsmul_eq_mul] at h3
    have hmR : (1 : ℝ) ≤ m r := by exact_mod_cast hmr.1
    have h4 : (m r : ℝ) * η ≤ γ r / 4 := by
      rw [le_div_iff₀ (by positivity)] at hη
      nlinarith
    linarith
  -- Markov
  have hM : prX (fun x => γ r ≤ f x) ≤ 1 / 4 := by
    have := prX_markov f hf0 (γ r) hγ0
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hsub0 : prX (fun x => γ r ≤ f x ∧ x ∈ A.Good7 m γ (r - 1)) ≤ prX (fun x => γ r ≤ f x) :=
    prX_mono' _ _ (fun x hx => hx.1)
  set Z := c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3) with hZ
  by_cases hZ2 : Z ≤ Real.log 2
  · have : 1 / 2 ≤ Real.exp (-Z) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [not_le] at hZ2
  -- the typical set
  set S : Set (Cube N) := {y | f y ≤ γ r / 2} with hS
  have hSprob : 1 / 2 ≤ prSet S := by
    have h1 := prX_markov f hf0 (γ r / 2) (by positivity)
    have h2 : prX (fun x => γ r / 2 ≤ f x) ≤ 1 / 2 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have h3 : prX (fun x => ¬ (x ∈ S)) ≤ prX (fun x => γ r / 2 ≤ f x) := by
      apply prX_mono'
      intro x hx
      simp only [hS, Set.mem_setOf_eq, not_le] at hx
      exact hx.le
    have h4 := prX_compl (fun x => x ∈ S)
    unfold prSet
    linarith
  have hSne : S.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    have : prSet S = 0 := by unfold prSet prX; rw [hcon]; simp
    linarith
  have hT72 := h72 N (t * (r - 1) ^ 3) S (fun x => A.Dquad (r - 1) x)
    (fun x => Dquad_props_r A x (r - 1) (by omega)) (m (r - 1)) hmr1.1 hmr1.2
    (γ r / 384) (γ r / 192) (by positivity) (by linarith)
  -- inclusion
  have hincl : prX (fun x => γ r ≤ f x ∧ x ∈ A.Good7 m γ (r - 1)) ≤
      prX (fun x => γ r / 192 ≤ distDSet (A.Dquad (r - 1) x) x S ∧
        IsSpread (A.Dquad (r - 1) x) (m (r - 1)) (γ r / 384)) := by
    apply prX_mono'
    rintro x ⟨hx, hxG⟩
    refine ⟨?_, ?_⟩
    · unfold distDSet
      apply le_csInf (hSne.image _)
      rintro _ ⟨y, hy, rfl⟩
      have hyS : f y ≤ γ r / 2 := hy
      have hlip := sqrt_fT_lip A r T x y
      have hsx : Real.sqrt (γ r) ≤ Real.sqrt (f x) := Real.sqrt_le_sqrt hx
      have hsy : Real.sqrt (f y) ≤ 3 / 4 * Real.sqrt (γ r) := by
        have h1 : Real.sqrt (f y) ≤ Real.sqrt (γ r / 2) := Real.sqrt_le_sqrt hyS
        have h2 : Real.sqrt (γ r / 2) ≤ 3 / 4 * Real.sqrt (γ r) := by
          rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2)]
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          have : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have h0 := Real.sqrt_nonneg (γ r)
          nlinarith
        linarith
      have hgap : Real.sqrt (γ r) / 4 ≤ ‖A.psi r x - A.psi r y‖ := by
        rw [abs_le] at hlip
        simp only [hf] at hsx hsy
        linarith [hlip.2]
      have hchain := chain A x y r hr1 hrd
      have hIco : Finset.Ico 1 r = Finset.Icc 1 (r - 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco] at hchain
      have hsum : ∑ r' ∈ Finset.Icc 1 (r - 1), Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i)) =
          ∑ r' ∈ Finset.Icc 1 (r - 1), ‖projHit (delta x y) (A.psi r' x)‖ := by
        apply Finset.sum_congr rfl
        intro r' _
        rw [← projHit_sq_eq, Real.sqrt_sq (norm_nonneg _)]
      have h8 : Real.sqrt (γ r) / 8 ≤ ∑ r' ∈ Finset.Icc 1 (r - 1),
          Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i)) := by
        rw [hsum]; linarith
      have hsq : γ r / 64 ≤ (∑ r' ∈ Finset.Icc 1 (r - 1),
          Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i))) ^ 2 := by
        have h0 : 0 ≤ Real.sqrt (γ r) / 8 := by positivity
        have := pow_le_pow_left₀ h0 h8 2
        rw [div_pow, Real.sq_sqrt hγ0.le] at this
        linarith
      have hc76 := claim_7_6 N t d A x (r - 1) (by omega) (by omega) y
      have hmin : γ r / 64 ≤ min 1 ((∑ r' ∈ Finset.Icc 1 (r - 1),
          Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i))) ^ 2) :=
        le_min (by linarith) hsq
      have hdist : distD (A.Dquad (r - 1) x) x y =
          prS (A.Dquad (r - 1) x) (fun S => ∃ i ∈ S, x i ≠ y i) := by
        unfold distD
        apply prS_congr
        intro S
        constructor
        · rintro ⟨i, hi⟩
          rw [Finset.mem_inter] at hi
          exact ⟨i, hi.1, by unfold delta at hi; simpa using hi.2⟩
        · rintro ⟨i, hi, hne⟩
          exact ⟨i, Finset.mem_inter.mpr ⟨hi, by unfold delta; simp [hne]⟩⟩
      show γ r / 192 ≤ distD (A.Dquad (r - 1) x) x y
      rw [hdist]
      linarith
    · have hsp := proposition_7_7 N t d A m γ hm hmono (r - 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) x hxG
      apply spread_mono _ _ _ _ hsp
      have heq : ∑ r' ∈ Finset.Icc 1 (r - 1), γ r' * (((r - 1 : ℕ) : ℝ) - r' + 1) ^ 2 =
          ∑ r' ∈ Finset.Icc 1 (r - 1), γ r' * ((r : ℝ) - r') ^ 2 := by
        apply Finset.sum_congr rfl
        intro r' _
        rw [Nat.cast_sub hr1]; push_cast; ring
      rw [heq]
      linarith
  have hexpeq : -(c₇ * (γ r / 192 - γ r / 384) ^ 2 * (m (r - 1) : ℝ) /
      (γ r / 384 * ((t * (r - 1) ^ 3 : ℕ) : ℝ))) =
      -(c₇ / 384 * γ r * m (r - 1) / (t * ((r : ℝ) - 1) ^ 3)) := by
    push_cast [Nat.cast_sub hr1]
    have h1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    field_simp
    ring
  rw [hexpeq] at hT72
  have hprS0 : 0 < prSet S := by linarith
  have h0 : 0 ≤ prX (fun x => γ r / 192 ≤ distDSet (A.Dquad (r - 1) x) x S ∧
      IsSpread (A.Dquad (r - 1) x) (m (r - 1)) (γ r / 384)) := by unfold prX; positivity
  have hE2 : prX (fun x => γ r / 192 ≤ distDSet (A.Dquad (r - 1) x) x S ∧
      IsSpread (A.Dquad (r - 1) x) (m (r - 1)) (γ r / 384)) ≤
      2 * Real.exp (-(c₇ / 384 * γ r * m (r - 1) / (t * ((r : ℝ) - 1) ^ 3))) := by nlinarith
  have hexp2 : 2 * Real.exp (-(c₇ / 384 * γ r * m (r - 1) / (t * ((r : ℝ) - 1) ^ 3))) ≤
      Real.exp (-Z) := by
    have hY : 2 * Z ≤ c₇ / 384 * γ r * m (r - 1) / (t * ((r : ℝ) - 1) ^ 3) := by
      rw [hZ]
      have hr3 : ((r : ℝ) - 1) ^ 3 ≤ (r : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have hpos1 : 0 < t * ((r : ℝ) - 1) ^ 3 := by
        have : (0 : ℝ) < (r : ℝ) - 1 := by linarith
        positivity
      have hnum : 0 ≤ c₇ / 384 * γ r * m (r - 1) := by positivity
      rw [show 2 * (c₇ / 768 * γ r * ↑(m (r - 1)) / (↑t * ↑r ^ 3)) =
        c₇ / 384 * γ r * ↑(m (r - 1)) / (↑t * ↑r ^ 3) by ring]
      apply div_le_div_of_nonneg_left hnum hpos1
      exact mul_le_mul_of_nonneg_left hr3 (by positivity)
    calc 2 * Real.exp (-(c₇ / 384 * γ r * m (r - 1) / (t * ((r : ℝ) - 1) ^ 3)))
        ≤ 2 * Real.exp (-(2 * Z)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log 2 - 2 * Z) := by
          rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_neg]; field_simp
      _ ≤ Real.exp (-Z) := Real.exp_le_exp.mpr (by linarith)
  linarith

end L73
open C64 L62 L72 L74 L73 in
theorem L73.main7 (c₇ : ℝ) (hc₇ : 0 < c₇) (h72 : L72.Spec c₇) (N t d : ℕ) (A : ParallelQueryAlg N t d)
    (m : ℕ → ℕ) (γ : ℕ → ℝ) (hm : ∀ r ∈ Finset.Icc 1 d, 1 ≤ m r ∧ m r ≤ N)
    (hmono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ d → m r₂ ≤ m r₁)
    (r : ℕ) (hr2 : 2 ≤ r) (hrd : r ≤ d) (η : ℝ) (hreg : A.IsRegular η) (hη : η ≤ γ r / (4 * m r))
    (hC : 384 * ∑ r' ∈ Finset.Icc 1 (r - 1), γ r' * ((r : ℝ) - r') ^ 2 ≤ γ r) :
      prSet (A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) ≤
        (N.choose (m r) : ℝ) * Real.exp (-(c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3))) := by
  have hr1 : 1 ≤ r := by omega
  have hmr := hm r (Finset.mem_Icc.mpr ⟨hr1, hrd⟩)
  have hchoose : (1 : ℝ) ≤ (N.choose (m r) : ℝ) := by
    exact_mod_cast Nat.choose_pos hmr.2
  have hprob1 : prSet (A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) ≤ 1 := L74.prX_le_one _
  have htrivial : Real.exp (-(c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3))) = 1 →
      prSet (A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) ≤
        (N.choose (m r) : ℝ) * Real.exp (-(c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3))) := by
    intro h; rw [h, mul_one]; linarith
  -- t = 0
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · apply htrivial
    have : (t : ℝ) * (r : ℝ) ^ 3 = 0 := by rw [show (t : ℝ) = 0 by exact_mod_cast ht0]; ring
    rw [this, div_zero, neg_zero, Real.exp_zero]
  -- γ r ≤ 0
  have hNpos : 1 ≤ N := le_trans hmr.1 hmr.2
  have hEW0 : 0 ≤ η := by
    have i0 : Fin N := ⟨0, by omega⟩
    refine le_trans ?_ (hreg i0)
    unfold ParallelQueryAlg.EW EX ParallelQueryAlg.W
    apply div_nonneg (Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun r _ => w_nonneg A i0 r x)))
    positivity
  by_cases hγ0 : γ r ≤ 0
  · have hmR : (0 : ℝ) < m r := by exact_mod_cast hmr.1
    have hγz : γ r = 0 := by
      have h4 : 0 ≤ γ r / (4 * m r) := le_trans hEW0 hη
      have h6 : (0 : ℝ) < 4 * m r := by positivity
      have h5 : 0 ≤ γ r := by
        have := mul_nonneg h4 h6.le
        rwa [div_mul_cancel₀ _ h6.ne'] at this
      exact le_antisymm hγ0 h5
    apply htrivial
    rw [hγz]; simp
  rw [not_le] at hγ0
  -- γ r > 1: the bad set is empty
  by_cases hγ1 : 1 < γ r
  · have : prSet (A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) = 0 := by
      unfold prSet
      apply prX_eq_zero
      rintro x ⟨⟨T, _, hT⟩, _⟩
      have hle : prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) ≤ 1 := by
        have hDx := Dx_props A x r hr1 hrd
        calc prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) ≤ prS (A.Dx r x) (fun _ => True) :=
              prS_mono _ hDx.1.1 _ _ (fun _ _ => trivial)
          _ = 1 := by
              classical
              rw [prS_eq]; simp only [if_true]; exact hDx.1.2
      linarith
    rw [this]; positivity
  rw [not_lt] at hγ1
  -- union over the hitting sets
  have hsub : prSet (A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) ≤
      prX (fun x => ∃ T ∈ Finset.powersetCard (m r) (Finset.univ : Finset (Fin N)),
        γ r ≤ prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) ∧ x ∈ A.Good7 m γ (r - 1)) := by
    unfold prSet
    apply prX_mono'
    rintro x ⟨⟨T, hTc, hT⟩, hxG⟩
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩, hT, hxG⟩
  refine hsub.trans ((prX_exists_set _ _).trans ?_)
  calc ∑ T ∈ Finset.powersetCard (m r) (Finset.univ : Finset (Fin N)),
        prX (fun x => γ r ≤ prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) ∧ x ∈ A.Good7 m γ (r - 1))
      ≤ ∑ T ∈ Finset.powersetCard (m r) (Finset.univ : Finset (Fin N)),
          Real.exp (-(c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3))) := by
        apply Finset.sum_le_sum
        intro T hT
        exact perT c₇ hc₇ h72 A m γ hm hmono r hr2 hrd η hreg hη hC hγ0 hγ1 htpos T
          (Finset.mem_powersetCard.mp hT).2
    _ = (N.choose (m r) : ℝ) * Real.exp (-(c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3))) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

open C64 L62 L72 L74 in
theorem L74.main7 (c₇ : ℝ) (hc₇ : 0 < c₇) (h72 : L72.Spec c₇) (N t d : ℕ) (A : ParallelQueryAlg N t d)
    (m : ℕ → ℕ) (γ : ℕ → ℝ) (hm : ∀ r ∈ Finset.Icc 1 d, 1 ≤ m r ∧ m r ≤ N)
    (hmono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ d → m r₂ ≤ m r₁)
    (hsum : ∑ r ∈ Finset.Icc 1 d, ((d : ℝ) - r + 1) ^ 2 * γ r ≤ 1 / 864) :
      prSet A.AccSet * prSet (A.RejSet ∩ A.Good7 m γ d) ≤
        Real.exp (-(c₇ / 864 * m d / (t * (d : ℝ) ^ 3))) := by
  have hle1 : ∀ P : Cube N → Prop, prX P ≤ 1 := fun P => L74.prX_le_one P
  have hprA0 : 0 ≤ prSet A.AccSet := by unfold prSet prX; positivity
  have hprB0 : 0 ≤ prSet (A.RejSet ∩ A.Good7 m γ d) := by unfold prSet prX; positivity
  have htriv : prSet A.AccSet * prSet (A.RejSet ∩ A.Good7 m γ d) ≤ 1 := by
    have h1 : prSet A.AccSet ≤ 1 := hle1 (fun x => x ∈ A.AccSet)
    have h2 : prSet (A.RejSet ∩ A.Good7 m γ d) ≤ 1 := hle1 (fun x => x ∈ A.RejSet ∩ A.Good7 m γ d)
    exact mul_le_one₀ h1 hprB0 h2
  -- degenerate cases: the right-hand side equals 1
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · have : (t : ℝ) * (d : ℝ) ^ 3 = 0 := by rw [show (t : ℝ) = 0 by exact_mod_cast ht0]; ring
    rw [this, div_zero, neg_zero, Real.exp_zero]; exact htriv
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have : (t : ℝ) * (d : ℝ) ^ 3 = 0 := by rw [show (d : ℝ) = 0 by exact_mod_cast hd0]; ring
    rw [this, div_zero, neg_zero, Real.exp_zero]; exact htriv
  have hd : 1 ≤ d := hdpos
  rcases Set.eq_empty_or_nonempty A.AccSet with hA | hAne
  · have : prSet A.AccSet = 0 := by unfold prSet prX; rw [hA]; simp
    rw [this, zero_mul]; exact (Real.exp_pos _).le
  have hmd := hm d (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩)
  have hspread : ∑ r' ∈ Finset.Icc 1 d, γ r' * ((d : ℝ) - r' + 1) ^ 2 ≤ 1 / 864 := by
    rw [Finset.sum_congr rfl (fun r' _ => mul_comm (γ r') (((d : ℝ) - r' + 1) ^ 2))]
    exact hsum
  have h := h72 N (t * d ^ 3) A.AccSet (fun x => A.Dquad d x) (fun x => Dquad_props A x)
    (m d) hmd.1 hmd.2 (1 / 864) (1 / 432) (by norm_num) (by norm_num)
  have hincl : prSet (A.RejSet ∩ A.Good7 m γ d) ≤
      prX (fun x => 1 / 432 ≤ distDSet (A.Dquad d x) x A.AccSet ∧
        IsSpread (A.Dquad d x) (m d) (1 / 864)) := by
    unfold prSet
    apply prX_mono'
    rintro x ⟨hxR, hxG⟩
    refine ⟨?_, ?_⟩
    · unfold distDSet
      apply le_csInf (hAne.image _)
      rintro _ ⟨y, hy, rfl⟩
      exact key_sep A hd x y hxR hy
    · exact spread_mono _ _ _ _
        (proposition_7_7 N t d A m γ hm hmono d (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩) x hxG) hspread
  have hexp : -(c₇ * (1 / 432 - 1 / 864) ^ 2 * (m d : ℝ) / (1 / 864 * ((t * d ^ 3 : ℕ) : ℝ))) =
      -(c₇ / 864 * (m d : ℝ) / (t * (d : ℝ) ^ 3)) := by
    push_cast
    have htR : (0 : ℝ) < t := by exact_mod_cast htpos
    have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
    field_simp
    ring
  rw [hexp] at h
  calc prSet A.AccSet * prSet (A.RejSet ∩ A.Good7 m γ d)
      ≤ prSet A.AccSet * prX (fun x => 1 / 432 ≤ distDSet (A.Dquad d x) x A.AccSet ∧
          IsSpread (A.Dquad d x) (m d) (1 / 864)) := mul_le_mul_of_nonneg_left hincl hprA0
    _ ≤ _ := h

namespace T7

open C64 L62 L72 L74 L73

variable {N t d : ℕ}

lemma first_bad7 (A : ParallelQueryAlg N t d) (m : ℕ → ℕ) (γ : ℕ → ℝ) (x : Cube N)
    (h1 : x ∉ A.Bad7 m γ 1) (hd : x ∉ A.Good7 m γ d) :
    ∃ r ∈ Finset.Icc 2 d, x ∈ A.Bad7 m γ r ∩ A.Good7 m γ (r - 1) := by
  classical
  have hex : ∃ r, r ∈ Finset.Icc 1 d ∧ x ∈ A.Bad7 m γ r := by
    by_contra hcon
    push_neg at hcon
    exact hd (fun r hr => hcon r hr)
  obtain ⟨hr0mem, hr0bad⟩ := Nat.find_spec hex
  rw [Finset.mem_Icc] at hr0mem
  have hne1 : Nat.find hex ≠ 1 := by
    intro h; rw [h] at hr0bad; exact h1 hr0bad
  refine ⟨Nat.find hex, Finset.mem_Icc.mpr ⟨by omega, hr0mem.2⟩, hr0bad, ?_⟩
  intro r' hr'
  rw [Finset.mem_Icc] at hr'
  intro hbad
  have := Nat.find_min hex (show r' < Nat.find hex by omega)
  exact this ⟨Finset.mem_Icc.mpr ⟨hr'.1, by omega⟩, hbad⟩

lemma bad1_empty (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (m : ℕ → ℕ) (γ : ℕ → ℝ) (η : ℝ)
    (hw : ∀ i x, A.w i 1 x ≤ η) (hlt : (m 1 : ℝ) * η < γ 1) (x : Cube N) : x ∉ A.Bad7 m γ 1 := by
  rintro ⟨T, hT, hhit⟩
  have hD : ∀ S, 0 ≤ A.Dx 1 x S := fun S => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h1 := prS_union_bound (A.Dx 1 x) hD T
  have h2 : ∑ i ∈ T, pm (A.Dx 1 x) i ≤ ∑ i ∈ T, η := by
    apply Finset.sum_le_sum
    intro i _
    have := w_eq_prS A i 1 x
    unfold pm
    rw [← this]
    exact hw i x
  rw [Finset.sum_const, hT, nsmul_eq_mul] at h2
  linarith

lemma eta_lower (A : ParallelQueryAlg N t d) (ht : 1 ≤ t) (hd : 1 ≤ d) (η : ℝ) (hreg : A.IsRegular η) :
    1 ≤ (N : ℝ) * η := by
  -- the total round-1 weight is at least one
  have hx : ∀ x : Cube N, 1 ≤ ∑ i, A.w i 1 x := by
    intro x
    have hsum : ∑ b, ‖(A.psi 1 x) b‖ ^ 2 = 1 := by
      have hv := psi_norm A x 1 le_rfl hd
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hv; exact hv
    unfold ParallelQueryAlg.w
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm, ← hsum]
    apply Finset.sum_le_sum
    intro b _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hne : (Finset.univ.filter (fun i => i ∈ qset b)).Nonempty := by
      refine ⟨(b.1 ⟨0, by omega⟩).1, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold qset; simp
    have : (1 : ℝ) ≤ (Finset.univ.filter (fun i => i ∈ qset b)).card := by
      exact_mod_cast hne.card_pos
    have h0 := sq_nonneg ‖(A.psi 1 x) b‖
    nlinarith
  have hW : ∀ x : Cube N, 1 ≤ ∑ i, A.W i x := by
    intro x
    refine (hx x).trans (Finset.sum_le_sum (fun i _ => ?_))
    unfold ParallelQueryAlg.W
    exact Finset.single_le_sum (f := fun r => A.w i r x) (fun r _ => w_nonneg A i r x)
      (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)
  have hEW : 1 ≤ ∑ i, A.EW i := by
    unfold ParallelQueryAlg.EW EX
    rw [← Finset.sum_div, Finset.sum_comm, le_div_iff₀ (by positivity)]
    calc (1 : ℝ) * 2 ^ N = ∑ x : Cube N, (1 : ℝ) := by simp
      _ ≤ ∑ x : Cube N, ∑ i, A.W i x := Finset.sum_le_sum (fun x _ => hW x)
  calc (1 : ℝ) ≤ ∑ i, A.EW i := hEW
    _ ≤ ∑ i : Fin N, η := Finset.sum_le_sum (fun i _ => hreg i)
    _ = N * η := by simp

end T7

namespace T7

/-- the thresholds `γ_r = κ / B^(d-r)` with `B = 4096`, `κ = 1/1728` -/
noncomputable def gam (d r : ℕ) : ℝ := (1 / 1728) / (4096 : ℝ) ^ (d - r)

lemma gam_pos (d r : ℕ) : 0 < gam d r := by unfold gam; positivity

lemma gam_le (d r : ℕ) : gam d r ≤ 1 / 1728 := by
  unfold gam
  apply div_le_self (by norm_num)
  exact one_le_pow₀ (by norm_num)

lemma gam_mono (d r r' : ℕ) (h : r ≤ r') : gam d r ≤ gam d r' := by
  unfold gam
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma inv_gam_le (d r : ℕ) : 1 / gam d r ≤ 1728 * (4096 : ℝ) ^ d := by
  unfold gam
  rw [one_div_div]
  have : (4096 : ℝ) ^ (d - r) ≤ (4096 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

lemma refl_sum (n : ℕ) (f : ℕ → ℝ) : ∑ r ∈ Finset.Icc 1 n, f r = ∑ j ∈ Finset.range n, f (n - j) := by
  apply Finset.sum_bij' (fun r _ => n - r) (fun j _ => n - j)
  · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro r hr; rw [Finset.mem_Icc] at hr; omega
  · intro j hj; rw [Finset.mem_range] at hj; omega
  · intro r hr; rw [Finset.mem_Icc] at hr; congr 1; omega

lemma sq_le_four_pow (j : ℕ) : ((j : ℝ) + 1) ^ 2 ≤ 4 ^ j := by
  have h : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : ((j : ℝ) + 1) ≤ 2 ^ j := by exact_mod_cast h
  calc ((j : ℝ) + 1) ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma geom_le (n : ℕ) : ∑ j ∈ Finset.range n, ((4 : ℝ) / 4096) ^ j ≤ 4096 / 4092 := by
  rw [geom_sum_eq (by norm_num)]
  have h0 : 0 ≤ ((4 : ℝ) / 4096) ^ n := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  nlinarith

lemma sumH3 (d : ℕ) : ∑ r ∈ Finset.Icc 1 d, ((d : ℝ) - r + 1) ^ 2 * gam d r ≤ 1 / 864 := by
  rw [refl_sum]
  have hterm : ∀ j ∈ Finset.range d, ((d : ℝ) - ((d - j : ℕ) : ℝ) + 1) ^ 2 * gam d (d - j) ≤
      (1 / 1728) * ((4 : ℝ) / 4096) ^ j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.cast_sub hj.le]
    unfold gam
    rw [show d - (d - j) = j by omega]
    have h1 := sq_le_four_pow j
    rw [show ((d : ℝ) - (d - j) + 1) = (j : ℝ) + 1 by ring, div_pow]
    have h4 : (0 : ℝ) < (4096 : ℝ) ^ j := by positivity
    calc ((j : ℝ) + 1) ^ 2 * (1 / 1728 / 4096 ^ j) = (((j : ℝ) + 1) ^ 2 * (1 / 1728)) / 4096 ^ j := by
          ring
      _ ≤ ((1 / 1728) * 4 ^ j) / 4096 ^ j :=
          div_le_div_of_nonneg_right (by nlinarith) h4.le
      _ = 1 / 1728 * (4 ^ j / 4096 ^ j) := by ring
  calc ∑ j ∈ Finset.range d, ((d : ℝ) - ((d - j : ℕ) : ℝ) + 1) ^ 2 * gam d (d - j)
      ≤ ∑ j ∈ Finset.range d, (1 / 1728) * ((4 : ℝ) / 4096) ^ j := Finset.sum_le_sum hterm
    _ = (1 / 1728) * ∑ j ∈ Finset.range d, ((4 : ℝ) / 4096) ^ j := by rw [Finset.mul_sum]
    _ ≤ (1 / 1728) * (4096 / 4092) := by
        apply mul_le_mul_of_nonneg_left (geom_le d) (by norm_num)
    _ ≤ 1 / 864 := by norm_num

end T7

namespace T7

lemma sumH4 (d r : ℕ) (hr2 : 2 ≤ r) (hrd : r ≤ d) :
    384 * ∑ r' ∈ Finset.Icc 1 (r - 1), gam d r' * ((r : ℝ) - r') ^ 2 ≤ gam d r := by
  rw [refl_sum]
  have hterm : ∀ j ∈ Finset.range (r - 1), gam d (r - 1 - j) * ((r : ℝ) - ((r - 1 - j : ℕ) : ℝ)) ^ 2 ≤
      gam d r * ((1 / 4096) * ((4 : ℝ) / 4096) ^ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hcast : (r : ℝ) - ((r : ℝ) - 1 - j) = (j : ℝ) + 1 := by ring
    push_cast
    rw [hcast]
    unfold gam
    rw [show d - (r - 1 - j) = (d - r) + (j + 1) by omega, pow_add]
    have h1 := sq_le_four_pow j
    have hB : (0 : ℝ) < (4096 : ℝ) ^ (d - r) := by positivity
    have hBj : (0 : ℝ) < (4096 : ℝ) ^ (j + 1) := by positivity
    rw [div_pow, pow_succ]
    have hBj' : (0 : ℝ) < (4096 : ℝ) ^ j := by positivity
    rw [div_mul_div_comm, ← div_div]
    calc 1 / 1728 / (4096 : ℝ) ^ (d - r) / (4096 ^ j * 4096) * ((j : ℝ) + 1) ^ 2
        = (1 / 1728 / (4096 : ℝ) ^ (d - r)) * (((j : ℝ) + 1) ^ 2 / (4096 ^ j * 4096)) := by ring
      _ ≤ (1 / 1728 / (4096 : ℝ) ^ (d - r)) * (4 ^ j / (4096 ^ j * 4096)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right h1 (by positivity)
      _ = 1 / 1728 / 4096 ^ (d - r) * (1 * 4 ^ j / (4096 * 4096 ^ j)) := by ring
  calc 384 * ∑ j ∈ Finset.range (r - 1), gam d (r - 1 - j) * ((r : ℝ) - ((r - 1 - j : ℕ) : ℝ)) ^ 2
      ≤ 384 * ∑ j ∈ Finset.range (r - 1), gam d r * ((1 / 4096) * ((4 : ℝ) / 4096) ^ j) := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
    _ = 384 * (gam d r * (1 / 4096) * ∑ j ∈ Finset.range (r - 1), ((4 : ℝ) / 4096) ^ j) := by
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ ≤ 384 * (gam d r * (1 / 4096) * (4096 / 4092)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left (geom_le _) (by have := gam_pos d r; positivity)
    _ ≤ gam d r := by have := gam_pos d r; nlinarith

end T7

namespace T7

/-- the backward sequence of hitting-set sizes, indexed by `k = d - r` -/
noncomputable def mseq (c₇ : ℝ) (t d : ℕ) (L lam mu : ℝ) : ℕ → ℕ
  | 0 => ⌈864 / c₇ * t * (d : ℝ) ^ 3 * lam⌉₊ + 1
  | k + 1 => max (mseq c₇ t d L lam mu k)
      (⌈768 / c₇ * (t * ((d - k : ℕ) : ℝ) ^ 3 / gam d (d - k)) *
        (mseq c₇ t d L lam mu k * L + mu)⌉₊ + 1)

variable (c₇ : ℝ) (t d : ℕ) (L lam mu : ℝ)

lemma mseq_pos : ∀ k, 1 ≤ mseq c₇ t d L lam mu k
  | 0 => by simp [mseq]
  | k + 1 => by
      simp only [mseq]
      exact le_trans (mseq_pos k) (le_max_left _ _)

lemma mseq_mono : Monotone (mseq c₇ t d L lam mu) := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [mseq]
  exact le_max_left _ _

lemma mseq_zero_ge : 864 / c₇ * t * (d : ℝ) ^ 3 * lam ≤ mseq c₇ t d L lam mu 0 := by
  simp only [mseq]
  push_cast
  linarith [Nat.le_ceil (864 / c₇ * t * (d : ℝ) ^ 3 * lam)]

lemma mseq_step (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ d) :
    768 / c₇ * (t * (r : ℝ) ^ 3 / gam d r) * (mseq c₇ t d L lam mu (d - r) * L + mu) ≤
      mseq c₇ t d L lam mu (d - r + 1) := by
  simp only [mseq]
  rw [show d - (d - r) = r by omega]
  set v := 768 / c₇ * (t * ((r : ℕ) : ℝ) ^ 3 / gam d r) * (mseq c₇ t d L lam mu (d - r) * L + mu)
    with hv
  have h := Nat.le_ceil v
  have hb : (⌈v⌉₊ + 1 : ℕ) ≤ max (mseq c₇ t d L lam mu (d - r)) (⌈v⌉₊ + 1) := le_max_right _ _
  have hb' : ((⌈v⌉₊ + 1 : ℕ) : ℝ) ≤ ((max (mseq c₇ t d L lam mu (d - r)) (⌈v⌉₊ + 1) : ℕ) : ℝ) := by
    exact_mod_cast hb
  have hc : v ≤ ((⌈v⌉₊ + 1 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_one]; linarith
  linarith

lemma mseq_bound (hc : 0 < c₇) (hL : 0 ≤ L) (hmu : 0 ≤ mu) (Qb Rb : ℝ)
    (hQ : 1 + 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L ≤ Qb)
    (hR : 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * mu + 2 ≤ Rb) :
    ∀ k, (mseq c₇ t d L lam mu k : ℝ) ≤ Qb ^ k * (mseq c₇ t d L lam mu 0 + k * Rb)
  | 0 => by simp
  | k + 1 => by
      have ih := mseq_bound hc hL hmu Qb Rb hQ hR k
      set a := (mseq c₇ t d L lam mu k : ℝ) with ha
      have ha0 : 0 ≤ a := by positivity
      have hK0 : 0 ≤ 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) := by positivity
      have hQ1 : 1 ≤ Qb := by nlinarith [mul_nonneg hK0 hL]
      have hR0 : 0 ≤ Rb := by nlinarith [mul_nonneg hK0 hmu]
      -- one step of the recursion
      have hv : 768 / c₇ * (t * ((d - k : ℕ) : ℝ) ^ 3 / gam d (d - k)) * (a * L + mu) ≤
          768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * (a * L + mu) := by
        have hd3 : ((d - k : ℕ) : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.sub_le d k)) 3
        have hg := inv_gam_le d (d - k)
        have hgp := gam_pos d (d - k)
        have h1 : t * ((d - k : ℕ) : ℝ) ^ 3 / gam d (d - k) ≤ t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) := by
          rw [div_eq_mul_one_div]
          apply mul_le_mul (mul_le_mul_of_nonneg_left hd3 (by positivity)) hg (by positivity) (by positivity)
        have h2 : 0 ≤ a * L + mu := by positivity
        have h3 : 0 ≤ 768 / c₇ := by positivity
        calc 768 / c₇ * (t * ((d - k : ℕ) : ℝ) ^ 3 / gam d (d - k)) * (a * L + mu)
            ≤ 768 / c₇ * (t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d)) * (a * L + mu) := by
              apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h3) h2
          _ = 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * (a * L + mu) := by ring
      have hstep : (mseq c₇ t d L lam mu (k + 1) : ℝ) ≤ Qb * a + Rb := by
        simp only [mseq]
        rw [← ha]
        have hmax : ((max (mseq c₇ t d L lam mu k) (⌈768 / c₇ * (t * ((d - k : ℕ) : ℝ) ^ 3 / gam d (d - k)) *
            (a * L + mu)⌉₊ + 1) : ℕ) : ℝ) ≤ a + ((⌈768 / c₇ * (t * ((d - k : ℕ) : ℝ) ^ 3 / gam d (d - k)) *
            (a * L + mu)⌉₊ : ℕ) : ℝ) + 1 := by
          rw [ha]
          have := max_le_add_of_nonneg (Nat.zero_le (mseq c₇ t d L lam mu k))
            (Nat.zero_le (⌈768 / c₇ * (t * ((d - k : ℕ) : ℝ) ^ 3 / gam d (d - k)) *
              ((mseq c₇ t d L lam mu k : ℝ) * L + mu)⌉₊ + 1))
          exact_mod_cast (by omega : max (mseq c₇ t d L lam mu k) (⌈768 / c₇ * (t * ((d - k : ℕ) : ℝ) ^ 3 / gam d (d - k)) *
              ((mseq c₇ t d L lam mu k : ℝ) * L + mu)⌉₊ + 1) ≤ mseq c₇ t d L lam mu k + ⌈768 / c₇ * (t * ((d - k : ℕ) : ℝ) ^ 3 / gam d (d - k)) *
              ((mseq c₇ t d L lam mu k : ℝ) * L + mu)⌉₊ + 1)
        have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 768 / c₇ * (t * ((d - k : ℕ) : ℝ) ^ 3 / gam d (d - k)) *
            (a * L + mu) by have := gam_pos d (d - k); positivity)
        have hfin : a + (768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * (a * L + mu) + 1) + 1 ≤ Qb * a + Rb := by
          nlinarith [mul_le_mul_of_nonneg_right hQ ha0]
        linarith
      have hpow : Qb ^ (k + 1) = Qb * Qb ^ k := by ring
      have hQk : 1 ≤ Qb ^ (k + 1) := one_le_pow₀ hQ1
      calc (mseq c₇ t d L lam mu (k + 1) : ℝ) ≤ Qb * a + Rb := hstep
        _ ≤ Qb * (Qb ^ k * (mseq c₇ t d L lam mu 0 + k * Rb)) + Qb ^ (k + 1) * Rb := by
            have := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ Qb)
            nlinarith
        _ = Qb ^ (k + 1) * (mseq c₇ t d L lam mu 0 + ((k + 1 : ℕ) : ℝ) * Rb) := by push_cast; ring

end T7

namespace T7

lemma d_le_two_pow (d : ℕ) : (d : ℝ) ≤ 2 ^ d := by
  have : d < 2 ^ d := Nat.lt_two_pow_self
  exact_mod_cast this.le

set_option maxHeartbeats 4000000 in
lemma numeric (c₇ : ℝ) (hc : 0 < c₇) : ∃ k : ℕ, ∀ (t d : ℕ) (L ℓ lam mu : ℝ), 1 ≤ t → 1 ≤ d → 1 ≤ L → 1 ≤ ℓ →
    0 ≤ lam → lam ≤ 2 * ℓ → 0 ≤ mu → mu ≤ d + 2 * ℓ →
    4 * (1728 * (4096 : ℝ) ^ d) * (1 + 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L) ^ d *
      ((864 / c₇ * t * (d : ℝ) ^ 3 * lam + 2) +
        d * (768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * mu + 2)) ≤
      (2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * ((t : ℝ) * L) ^ (2 * d) * ℓ := by
  set K : ℝ := 768 / c₇ + 864 / c₇ + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; have : 0 < 768 / c₇ := by positivity
                         have : 0 < 864 / c₇ := by positivity
                         linarith
  have h768 : 768 / c₇ ≤ K := by rw [hK]; have : 0 < 864 / c₇ := by positivity
                                 linarith
  have h864 : 864 / c₇ ≤ K := by rw [hK]; have : 0 < 768 / c₇ := by positivity
                                 linarith
  set G : ℝ := max (3456 * K) (6912 * (5188 * K + 2)) with hG
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt G (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, ?_⟩
  intro t d L ℓ lam mu ht hd hL hℓ hlam0 hlam hmu0 hmu
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 := d_le_two_pow d
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hd3 : (d : ℝ) ^ 3 ≤ 2 ^ (3 * d) := by
    rw [pow_mul']; exact pow_le_pow_left₀ (by positivity) hd2 3
  have h4096 : (4096 : ℝ) ^ d = 2 ^ (12 * d) := by rw [pow_mul]; norm_num
  have hG1 : 3456 * K ≤ 2 ^ k := le_trans (le_max_left _ _) hk.le
  have hG2 : 6912 * (5188 * K + 2) ≤ 2 ^ k := le_trans (le_max_right _ _) hk.le
  -- bound on Qb
  have hQ : 1 + 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L ≤
      3456 * K * (t * L) * 2 ^ (15 * d) := by
    have h1 : 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L ≤
        K * t * 2 ^ (3 * d) * (1728 * 2 ^ (12 * d)) * L := by
      rw [h4096]
      have : 0 ≤ (t : ℝ) := by positivity
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply mul_le_mul _ le_rfl (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right h768 this) hd3 (by positivity) (by positivity)
    have h2 : K * t * 2 ^ (3 * d) * (1728 * 2 ^ (12 * d)) * L = 1728 * K * (t * L) * 2 ^ (15 * d) := by
      rw [show 15 * d = 3 * d + 12 * d by ring, pow_add]; ring
    have h3 : 1 ≤ 1728 * K * (t * L) * 2 ^ (15 * d) := by
      have : (1 : ℝ) ≤ t * L := one_le_mul_of_one_le_of_one_le htR hL
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (15 * d) := one_le_pow₀ (by norm_num)
      have : (1 : ℝ) ≤ 1728 * K := by linarith
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ 1728 * K * (t * L) * 2 ^ (15 * d) := by
            apply mul_le_mul (mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity))
              (by linarith) (by norm_num) (by positivity)
    linarith
  -- bound on the additive part
  have hA : (864 / c₇ * t * (d : ℝ) ^ 3 * lam + 2) +
      d * (768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * mu + 2) ≤
      (5188 * K + 2) * t * 2 ^ (17 * d) * ℓ := by
    have hP : (0 : ℝ) ≤ t * 2 ^ (3 * d) := by positivity
    have e1 : 864 / c₇ * t * (d : ℝ) ^ 3 * lam ≤ K * (t * 2 ^ (3 * d)) * (2 * ℓ) := by
      have : 864 / c₇ * t * (d : ℝ) ^ 3 ≤ K * (t * 2 ^ (3 * d)) := by
        calc 864 / c₇ * t * (d : ℝ) ^ 3 = 864 / c₇ * (t * (d : ℝ) ^ 3) := by ring
          _ ≤ K * (t * 2 ^ (3 * d)) :=
            mul_le_mul h864 (mul_le_mul_of_nonneg_left hd3 (by positivity)) (by positivity) (by linarith)
      exact mul_le_mul this hlam hlam0 (by positivity)
    have e2 : 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * mu ≤
        K * (t * 2 ^ (3 * d)) * (1728 * 2 ^ (12 * d)) * (3 * 2 ^ d * ℓ) := by
      rw [h4096]
      have hmu' : mu ≤ 3 * 2 ^ d * ℓ := by
        have a1 := mul_le_mul_of_nonneg_left hℓ (by positivity : (0 : ℝ) ≤ 2 ^ d)
        have a2 := mul_le_mul_of_nonneg_right h2d (by linarith : (0 : ℝ) ≤ ℓ)
        linarith
      have : 768 / c₇ * t * (d : ℝ) ^ 3 ≤ K * (t * 2 ^ (3 * d)) := by
        calc 768 / c₇ * t * (d : ℝ) ^ 3 = 768 / c₇ * (t * (d : ℝ) ^ 3) := by ring
          _ ≤ K * (t * 2 ^ (3 * d)) :=
            mul_le_mul h768 (mul_le_mul_of_nonneg_left hd3 (by positivity)) (by positivity) (by linarith)
      exact mul_le_mul (mul_le_mul_of_nonneg_right this (by positivity)) hmu' hmu0 (by positivity)
    have e3 : (d : ℝ) * (K * (t * 2 ^ (3 * d)) * (1728 * 2 ^ (12 * d)) * (3 * 2 ^ d * ℓ) + 2) ≤
        2 ^ d * (5184 * K * t * 2 ^ (16 * d) * ℓ + 2) := by
      have heq : K * (t * 2 ^ (3 * d)) * (1728 * 2 ^ (12 * d)) * (3 * 2 ^ d * ℓ) =
          5184 * K * t * 2 ^ (16 * d) * ℓ := by
        rw [show 16 * d = 3 * d + 12 * d + d by ring, pow_add, pow_add]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hd2 (by positivity)
    have e4 : (K * (t * 2 ^ (3 * d)) * (2 * ℓ) + 2) + 2 ^ d * (5184 * K * t * 2 ^ (16 * d) * ℓ + 2) ≤
        (5188 * K + 2) * t * 2 ^ (17 * d) * ℓ := by
      have h3d : (2 : ℝ) ^ (3 * d) ≤ 2 ^ (17 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h17 : (2 : ℝ) ^ d * 2 ^ (16 * d) = 2 ^ (17 * d) := by
        rw [← pow_add]; congr 1; ring
      have hd17 : (2 : ℝ) ^ d ≤ 2 ^ (17 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hone : (1 : ℝ) ≤ t * 2 ^ (17 * d) * ℓ := by
        have : (1 : ℝ) ≤ 2 ^ (17 * d) := one_le_pow₀ (by norm_num)
        have h17' : (1 : ℝ) ≤ t * 2 ^ (17 * d) := one_le_mul_of_one_le_of_one_le htR this
        exact one_le_mul_of_one_le_of_one_le h17' hℓ
      have hA1 : K * (t * 2 ^ (3 * d)) * (2 * ℓ) ≤ 2 * K * (t * 2 ^ (17 * d) * ℓ) := by
        have h1 : (t : ℝ) * 2 ^ (3 * d) ≤ t * 2 ^ (17 * d) := mul_le_mul_of_nonneg_left h3d (by positivity)
        calc K * (t * 2 ^ (3 * d)) * (2 * ℓ) = (2 * K * ℓ) * (t * 2 ^ (3 * d)) := by ring
          _ ≤ (2 * K * ℓ) * (t * 2 ^ (17 * d)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * K * (t * 2 ^ (17 * d) * ℓ) := by ring
      have hA2 : (2 : ℝ) ^ d * (5184 * K * t * 2 ^ (16 * d) * ℓ) = 5184 * K * (t * 2 ^ (17 * d) * ℓ) := by
        rw [← h17]; ring
      have hA3 : (2 : ℝ) ^ d * 2 ≤ 2 * (t * 2 ^ (17 * d) * ℓ) := by
        have h1 : (2 : ℝ) ^ (17 * d) ≤ t * 2 ^ (17 * d) := by
          have := mul_le_mul_of_nonneg_right htR (by positivity : (0 : ℝ) ≤ 2 ^ (17 * d))
          linarith
        have h2 : (t : ℝ) * 2 ^ (17 * d) ≤ t * 2 ^ (17 * d) * ℓ := by
          have := mul_le_mul_of_nonneg_left hℓ (by positivity : (0 : ℝ) ≤ t * 2 ^ (17 * d))
          linarith
        linarith
      have hKP := mul_le_mul_of_nonneg_right hK1 (by positivity : (0 : ℝ) ≤ t * 2 ^ (17 * d) * ℓ)
      linarith
    calc (864 / c₇ * t * (d : ℝ) ^ 3 * lam + 2) +
          d * (768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * mu + 2)
        ≤ (K * (t * 2 ^ (3 * d)) * (2 * ℓ) + 2) +
          d * (K * (t * 2 ^ (3 * d)) * (1728 * 2 ^ (12 * d)) * (3 * 2 ^ d * ℓ) + 2) := by
          have := mul_le_mul_of_nonneg_left (add_le_add_right e2 2) (by positivity : (0 : ℝ) ≤ d)
          linarith
      _ ≤ (K * (t * 2 ^ (3 * d)) * (2 * ℓ) + 2) + 2 ^ d * (5184 * K * t * 2 ^ (16 * d) * ℓ + 2) := by
          linarith
      _ ≤ (5188 * K + 2) * t * 2 ^ (17 * d) * ℓ := e4
  -- combine
  have hQd : (1 + 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L) ^ d ≤
      (2 : ℝ) ^ (k * d) * (t * L) ^ d * 2 ^ (15 * d * d) := by
    have h1 : 3456 * K * (t * L) * 2 ^ (15 * d) ≤ 2 ^ k * (t * L) * 2 ^ (15 * d) := by
      have : (0 : ℝ) ≤ (t * L) * 2 ^ (15 * d) := by positivity
      have := mul_le_mul_of_nonneg_right hG1 this
      linarith
    calc (1 + 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L) ^ d
        ≤ (2 ^ k * (t * L) * 2 ^ (15 * d)) ^ d :=
          pow_le_pow_left₀ (by positivity) (hQ.trans h1) d
      _ = (2 : ℝ) ^ (k * d) * (t * L) ^ d * 2 ^ (15 * d * d) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have htL : (1 : ℝ) ≤ t * L := one_le_mul_of_one_le_of_one_le htR hL
  have hfinal : 4 * (1728 * (4096 : ℝ) ^ d) * ((2 : ℝ) ^ (k * d) * (t * L) ^ d * 2 ^ (15 * d * d)) *
      ((5188 * K + 2) * t * 2 ^ (17 * d) * ℓ) ≤
      (2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * ((t : ℝ) * L) ^ (2 * d) * ℓ := by
    rw [h4096]
    have hc1 : 4 * 1728 * (5188 * K + 2) ≤ (2 : ℝ) ^ k := by linarith
    have hexp : k + k * d + 15 * d * d + 29 * d ≤ (2 * k + 44) * d ^ 2 := by
      have hdd : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
      have hk1 : k ≤ k * d ^ 2 := Nat.le_mul_of_pos_right k (by positivity)
      have hk2 : k * d ≤ k * d ^ 2 := Nat.mul_le_mul_left k hdd
      have e1 : (2 * k + 44) * d ^ 2 = 2 * (k * d ^ 2) + 44 * d ^ 2 := by ring
      have e2 : 15 * d * d = 15 * d ^ 2 := by ring
      rw [e1, e2]
      linarith
    have htpow : (t : ℝ) * (t * L) ^ d ≤ (t * L) ^ (2 * d) := by
      have h1 : (t : ℝ) ≤ t * L := le_mul_of_one_le_right (by linarith) hL
      have h2 : (t * L : ℝ) * (t * L) ^ d ≤ (t * L) ^ (2 * d) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ htL (by omega)
      have : (0 : ℝ) ≤ (t * L) ^ d := by positivity
      have := mul_le_mul_of_nonneg_right h1 this
      linarith
    have h2pow : (2 : ℝ) ^ k * (2 ^ (12 * d) * (2 ^ (k * d) * 2 ^ (15 * d * d)) * 2 ^ (17 * d)) ≤
        (2 : ℝ) ^ ((2 * k + 44) * d ^ 2) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by linarith [hexp])
    calc 4 * (1728 * 2 ^ (12 * d)) * (2 ^ (k * d) * (↑t * L) ^ d * 2 ^ (15 * d * d)) *
          ((5188 * K + 2) * ↑t * 2 ^ (17 * d) * ℓ)
        = (4 * 1728 * (5188 * K + 2)) * (2 ^ (12 * d) * (2 ^ (k * d) * 2 ^ (15 * d * d)) * 2 ^ (17 * d)) *
          ((t : ℝ) * (t * L) ^ d) * ℓ := by ring
      _ ≤ (2 : ℝ) ^ k * (2 ^ (12 * d) * (2 ^ (k * d) * 2 ^ (15 * d * d)) * 2 ^ (17 * d)) *
          ((t * L) ^ (2 * d)) * ℓ := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          apply mul_le_mul (mul_le_mul_of_nonneg_right hc1 (by positivity)) htpow (by positivity)
            (by positivity)
      _ ≤ (2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * ((t : ℝ) * L) ^ (2 * d) * ℓ := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          apply mul_le_mul_of_nonneg_right h2pow (by positivity)
  calc 4 * (1728 * (4096 : ℝ) ^ d) * (1 + 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L) ^ d *
        ((864 / c₇ * t * (d : ℝ) ^ 3 * lam + 2) +
          d * (768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * mu + 2))
      ≤ 4 * (1728 * (4096 : ℝ) ^ d) * ((2 : ℝ) ^ (k * d) * (t * L) ^ d * 2 ^ (15 * d * d)) *
        ((5188 * K + 2) * t * 2 ^ (17 * d) * ℓ) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hQd (by positivity)) hA (by positivity) (by positivity)
    _ ≤ _ := hfinal

end T7

namespace T7

open C64 L62 L72 L74 L73

lemma w1_le {N t d : ℕ} (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (η : ℝ) (hreg : A.IsRegular η)
    (i : Fin N) (x : Cube N) : A.w i 1 x ≤ η := by
  have hconst : ∀ y, A.w i 1 y = A.w i 1 x := by
    intro y
    have h := (proposition_B_1 N t d A y x).1
    have : A.psi 1 y = A.psi 1 x := by rw [← sub_eq_zero]; exact norm_eq_zero.mp h
    unfold ParallelQueryAlg.w; rw [this]
  have hle : ∀ y, A.w i 1 x ≤ A.W i y := by
    intro y
    rw [← hconst y]
    unfold ParallelQueryAlg.W
    exact Finset.single_le_sum (f := fun r => A.w i r y) (fun r _ => w_nonneg A i r y)
      (Finset.mem_Icc.mpr ⟨le_refl 1, hd⟩)
  have h1 : A.w i 1 x ≤ A.EW i := by
    unfold ParallelQueryAlg.EW EX
    rw [le_div_iff₀ (by positivity)]
    calc A.w i 1 x * 2 ^ N = ∑ y : Cube N, A.w i 1 x := by
          rw [Finset.sum_const, Finset.card_univ]; simp [mul_comm]
      _ ≤ ∑ y, A.W i y := Finset.sum_le_sum (fun y _ => hle y)
  exact h1.trans (hreg i)

lemma prX_union2 {N : ℕ} (P Q R : Cube N → Prop) (h : ∀ x, P x → Q x ∨ R x) :
    prX P ≤ prX Q + prX R := by
  classical
  rw [prX_eq, prX_eq, prX_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : Finset.univ.filter P ⊆ Finset.univ.filter Q ∪ Finset.univ.filter R := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact h x hx
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  exact_mod_cast h2

end T7


namespace T7

set_option maxHeartbeats 4000000 in
lemma numericR (c₇ : ℝ) (hc : 0 < c₇) : ∃ k : ℕ, ∀ t (d : ℕ) (L ℓ lam mu : ℝ), 1 ≤ t → 1 ≤ d → 1 ≤ L → 1 ≤ ℓ →
    0 ≤ lam → lam ≤ 2 * ℓ → 0 ≤ mu → mu ≤ d + 2 * ℓ →
    4 * (1728 * (4096 : ℝ) ^ d) * (1 + 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L) ^ d *
      ((864 / c₇ * t * (d : ℝ) ^ 3 * lam + 2) +
        d * (768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * mu + 2)) ≤
      (2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * (t * L) ^ (2 * d) * ℓ := by
  set K : ℝ := 768 / c₇ + 864 / c₇ + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; have : 0 < 768 / c₇ := by positivity
                         have : 0 < 864 / c₇ := by positivity
                         linarith
  have h768 : 768 / c₇ ≤ K := by rw [hK]; have : 0 < 864 / c₇ := by positivity
                                 linarith
  have h864 : 864 / c₇ ≤ K := by rw [hK]; have : 0 < 768 / c₇ := by positivity
                                 linarith
  set G : ℝ := max (3456 * K) (6912 * (5188 * K + 2)) with hG
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt G (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, ?_⟩
  intro t d L ℓ lam mu ht hd hL hℓ hlam0 hlam hmu0 hmu
  have htR : (1 : ℝ) ≤ t := ht
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 := d_le_two_pow d
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hd3 : (d : ℝ) ^ 3 ≤ 2 ^ (3 * d) := by
    rw [pow_mul']; exact pow_le_pow_left₀ (by positivity) hd2 3
  have h4096 : (4096 : ℝ) ^ d = 2 ^ (12 * d) := by rw [pow_mul]; norm_num
  have hG1 : 3456 * K ≤ 2 ^ k := le_trans (le_max_left _ _) hk.le
  have hG2 : 6912 * (5188 * K + 2) ≤ 2 ^ k := le_trans (le_max_right _ _) hk.le
  -- bound on Qb
  have hQ : 1 + 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L ≤
      3456 * K * (t * L) * 2 ^ (15 * d) := by
    have h1 : 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L ≤
        K * t * 2 ^ (3 * d) * (1728 * 2 ^ (12 * d)) * L := by
      rw [h4096]
      have : 0 ≤ t := by positivity
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      apply mul_le_mul _ le_rfl (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right h768 this) hd3 (by positivity) (by positivity)
    have h2 : K * t * 2 ^ (3 * d) * (1728 * 2 ^ (12 * d)) * L = 1728 * K * (t * L) * 2 ^ (15 * d) := by
      rw [show 15 * d = 3 * d + 12 * d by ring, pow_add]; ring
    have h3 : 1 ≤ 1728 * K * (t * L) * 2 ^ (15 * d) := by
      have : (1 : ℝ) ≤ t * L := one_le_mul_of_one_le_of_one_le htR hL
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (15 * d) := one_le_pow₀ (by norm_num)
      have : (1 : ℝ) ≤ 1728 * K := by linarith
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ 1728 * K * (t * L) * 2 ^ (15 * d) := by
            apply mul_le_mul (mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity))
              (by linarith) (by norm_num) (by positivity)
    linarith
  -- bound on the additive part
  have hA : (864 / c₇ * t * (d : ℝ) ^ 3 * lam + 2) +
      d * (768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * mu + 2) ≤
      (5188 * K + 2) * t * 2 ^ (17 * d) * ℓ := by
    have hP : (0 : ℝ) ≤ t * 2 ^ (3 * d) := by positivity
    have e1 : 864 / c₇ * t * (d : ℝ) ^ 3 * lam ≤ K * (t * 2 ^ (3 * d)) * (2 * ℓ) := by
      have : 864 / c₇ * t * (d : ℝ) ^ 3 ≤ K * (t * 2 ^ (3 * d)) := by
        calc 864 / c₇ * t * (d : ℝ) ^ 3 = 864 / c₇ * (t * (d : ℝ) ^ 3) := by ring
          _ ≤ K * (t * 2 ^ (3 * d)) :=
            mul_le_mul h864 (mul_le_mul_of_nonneg_left hd3 (by positivity)) (by positivity) (by linarith)
      exact mul_le_mul this hlam hlam0 (by positivity)
    have e2 : 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * mu ≤
        K * (t * 2 ^ (3 * d)) * (1728 * 2 ^ (12 * d)) * (3 * 2 ^ d * ℓ) := by
      rw [h4096]
      have hmu' : mu ≤ 3 * 2 ^ d * ℓ := by
        have a1 := mul_le_mul_of_nonneg_left hℓ (by positivity : (0 : ℝ) ≤ 2 ^ d)
        have a2 := mul_le_mul_of_nonneg_right h2d (by linarith : (0 : ℝ) ≤ ℓ)
        linarith
      have : 768 / c₇ * t * (d : ℝ) ^ 3 ≤ K * (t * 2 ^ (3 * d)) := by
        calc 768 / c₇ * t * (d : ℝ) ^ 3 = 768 / c₇ * (t * (d : ℝ) ^ 3) := by ring
          _ ≤ K * (t * 2 ^ (3 * d)) :=
            mul_le_mul h768 (mul_le_mul_of_nonneg_left hd3 (by positivity)) (by positivity) (by linarith)
      exact mul_le_mul (mul_le_mul_of_nonneg_right this (by positivity)) hmu' hmu0 (by positivity)
    have e3 : (d : ℝ) * (K * (t * 2 ^ (3 * d)) * (1728 * 2 ^ (12 * d)) * (3 * 2 ^ d * ℓ) + 2) ≤
        2 ^ d * (5184 * K * t * 2 ^ (16 * d) * ℓ + 2) := by
      have heq : K * (t * 2 ^ (3 * d)) * (1728 * 2 ^ (12 * d)) * (3 * 2 ^ d * ℓ) =
          5184 * K * t * 2 ^ (16 * d) * ℓ := by
        rw [show 16 * d = 3 * d + 12 * d + d by ring, pow_add, pow_add]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hd2 (by positivity)
    have e4 : (K * (t * 2 ^ (3 * d)) * (2 * ℓ) + 2) + 2 ^ d * (5184 * K * t * 2 ^ (16 * d) * ℓ + 2) ≤
        (5188 * K + 2) * t * 2 ^ (17 * d) * ℓ := by
      have h3d : (2 : ℝ) ^ (3 * d) ≤ 2 ^ (17 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h17 : (2 : ℝ) ^ d * 2 ^ (16 * d) = 2 ^ (17 * d) := by
        rw [← pow_add]; congr 1; ring
      have hd17 : (2 : ℝ) ^ d ≤ 2 ^ (17 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hone : (1 : ℝ) ≤ t * 2 ^ (17 * d) * ℓ := by
        have : (1 : ℝ) ≤ 2 ^ (17 * d) := one_le_pow₀ (by norm_num)
        have h17' : (1 : ℝ) ≤ t * 2 ^ (17 * d) := one_le_mul_of_one_le_of_one_le htR this
        exact one_le_mul_of_one_le_of_one_le h17' hℓ
      have hA1 : K * (t * 2 ^ (3 * d)) * (2 * ℓ) ≤ 2 * K * (t * 2 ^ (17 * d) * ℓ) := by
        have h1 : t * 2 ^ (3 * d) ≤ t * 2 ^ (17 * d) := mul_le_mul_of_nonneg_left h3d (by positivity)
        calc K * (t * 2 ^ (3 * d)) * (2 * ℓ) = (2 * K * ℓ) * (t * 2 ^ (3 * d)) := by ring
          _ ≤ (2 * K * ℓ) * (t * 2 ^ (17 * d)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * K * (t * 2 ^ (17 * d) * ℓ) := by ring
      have hA2 : (2 : ℝ) ^ d * (5184 * K * t * 2 ^ (16 * d) * ℓ) = 5184 * K * (t * 2 ^ (17 * d) * ℓ) := by
        rw [← h17]; ring
      have hA3 : (2 : ℝ) ^ d * 2 ≤ 2 * (t * 2 ^ (17 * d) * ℓ) := by
        have h1 : (2 : ℝ) ^ (17 * d) ≤ t * 2 ^ (17 * d) := by
          have := mul_le_mul_of_nonneg_right htR (by positivity : (0 : ℝ) ≤ 2 ^ (17 * d))
          linarith
        have h2 : t * 2 ^ (17 * d) ≤ t * 2 ^ (17 * d) * ℓ := by
          have := mul_le_mul_of_nonneg_left hℓ (by positivity : (0 : ℝ) ≤ t * 2 ^ (17 * d))
          linarith
        linarith
      have hKP := mul_le_mul_of_nonneg_right hK1 (by positivity : (0 : ℝ) ≤ t * 2 ^ (17 * d) * ℓ)
      linarith
    calc (864 / c₇ * t * (d : ℝ) ^ 3 * lam + 2) +
          d * (768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * mu + 2)
        ≤ (K * (t * 2 ^ (3 * d)) * (2 * ℓ) + 2) +
          d * (K * (t * 2 ^ (3 * d)) * (1728 * 2 ^ (12 * d)) * (3 * 2 ^ d * ℓ) + 2) := by
          have := mul_le_mul_of_nonneg_left (add_le_add_right e2 2) (by positivity : (0 : ℝ) ≤ d)
          linarith
      _ ≤ (K * (t * 2 ^ (3 * d)) * (2 * ℓ) + 2) + 2 ^ d * (5184 * K * t * 2 ^ (16 * d) * ℓ + 2) := by
          linarith
      _ ≤ (5188 * K + 2) * t * 2 ^ (17 * d) * ℓ := e4
  -- combine
  have hQd : (1 + 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L) ^ d ≤
      (2 : ℝ) ^ (k * d) * (t * L) ^ d * 2 ^ (15 * d * d) := by
    have h1 : 3456 * K * (t * L) * 2 ^ (15 * d) ≤ 2 ^ k * (t * L) * 2 ^ (15 * d) := by
      have : (0 : ℝ) ≤ (t * L) * 2 ^ (15 * d) := by positivity
      have := mul_le_mul_of_nonneg_right hG1 this
      linarith
    calc (1 + 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L) ^ d
        ≤ (2 ^ k * (t * L) * 2 ^ (15 * d)) ^ d :=
          pow_le_pow_left₀ (by positivity) (hQ.trans h1) d
      _ = (2 : ℝ) ^ (k * d) * (t * L) ^ d * 2 ^ (15 * d * d) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have htL : (1 : ℝ) ≤ t * L := one_le_mul_of_one_le_of_one_le htR hL
  have hfinal : 4 * (1728 * (4096 : ℝ) ^ d) * ((2 : ℝ) ^ (k * d) * (t * L) ^ d * 2 ^ (15 * d * d)) *
      ((5188 * K + 2) * t * 2 ^ (17 * d) * ℓ) ≤
      (2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * (t * L) ^ (2 * d) * ℓ := by
    rw [h4096]
    have hc1 : 4 * 1728 * (5188 * K + 2) ≤ (2 : ℝ) ^ k := by linarith
    have hexp : k + k * d + 15 * d * d + 29 * d ≤ (2 * k + 44) * d ^ 2 := by
      have hdd : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
      have hk1 : k ≤ k * d ^ 2 := Nat.le_mul_of_pos_right k (by positivity)
      have hk2 : k * d ≤ k * d ^ 2 := Nat.mul_le_mul_left k hdd
      have e1 : (2 * k + 44) * d ^ 2 = 2 * (k * d ^ 2) + 44 * d ^ 2 := by ring
      have e2 : 15 * d * d = 15 * d ^ 2 := by ring
      rw [e1, e2]
      linarith
    have htpow : t * (t * L) ^ d ≤ (t * L) ^ (2 * d) := by
      have h1 : t ≤ t * L := le_mul_of_one_le_right (by linarith) hL
      have h2 : (t * L : ℝ) * (t * L) ^ d ≤ (t * L) ^ (2 * d) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ htL (by omega)
      have : (0 : ℝ) ≤ (t * L) ^ d := by positivity
      have := mul_le_mul_of_nonneg_right h1 this
      linarith
    have h2pow : (2 : ℝ) ^ k * (2 ^ (12 * d) * (2 ^ (k * d) * 2 ^ (15 * d * d)) * 2 ^ (17 * d)) ≤
        (2 : ℝ) ^ ((2 * k + 44) * d ^ 2) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by linarith [hexp])
    calc 4 * (1728 * 2 ^ (12 * d)) * (2 ^ (k * d) * (t * L) ^ d * 2 ^ (15 * d * d)) *
          ((5188 * K + 2) * t * 2 ^ (17 * d) * ℓ)
        = (4 * 1728 * (5188 * K + 2)) * (2 ^ (12 * d) * (2 ^ (k * d) * 2 ^ (15 * d * d)) * 2 ^ (17 * d)) *
          (t * (t * L) ^ d) * ℓ := by ring
      _ ≤ (2 : ℝ) ^ k * (2 ^ (12 * d) * (2 ^ (k * d) * 2 ^ (15 * d * d)) * 2 ^ (17 * d)) *
          ((t * L) ^ (2 * d)) * ℓ := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          apply mul_le_mul (mul_le_mul_of_nonneg_right hc1 (by positivity)) htpow (by positivity)
            (by positivity)
      _ ≤ (2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * (t * L) ^ (2 * d) * ℓ := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          apply mul_le_mul_of_nonneg_right h2pow (by positivity)
  calc 4 * (1728 * (4096 : ℝ) ^ d) * (1 + 768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L) ^ d *
        ((864 / c₇ * t * (d : ℝ) ^ 3 * lam + 2) +
          d * (768 / c₇ * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * mu + 2))
      ≤ 4 * (1728 * (4096 : ℝ) ^ d) * ((2 : ℝ) ^ (k * d) * (t * L) ^ d * 2 ^ (15 * d * d)) *
        ((5188 * K + 2) * t * 2 ^ (17 * d) * ℓ) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hQd (by positivity)) hA (by positivity) (by positivity)
    _ ≤ _ := hfinal

end T7

namespace C84

open C64 L62 L72 L74 L73 T7

variable {N t d : ℕ}

lemma key_sep_gen (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x y : Cube N) (s : ℝ) (hs0 : 0 < s)
    (hs2 : s ≤ 2) (hsep : s ≤ ‖A.finalState x - A.finalState y‖) :
    s ^ 2 / 12 ≤ distD (A.Dquad d x) x y := by
  have hc76 := claim_7_6 N t d A x d hd le_rfl y
  have hdist : distD (A.Dquad d x) x y = prS (A.Dquad d x) (fun S => ∃ i ∈ S, x i ≠ y i) := by
    unfold distD
    apply prS_congr
    intro S
    constructor
    · rintro ⟨i, hi⟩
      rw [Finset.mem_inter] at hi
      exact ⟨i, hi.1, by unfold delta at hi; simpa using hi.2⟩
    · rintro ⟨i, hi, hne⟩
      exact ⟨i, Finset.mem_inter.mpr ⟨hi, by unfold delta; simp [hne]⟩⟩
  rw [hdist]
  have hsum : ∑ r' ∈ Finset.Icc 1 d, Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i)) =
      ∑ r' ∈ Finset.Icc 1 d, ‖projHit (delta x y) (A.psi r' x)‖ := by
    apply Finset.sum_congr rfl
    intro r' _
    rw [← projHit_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  have h1 := final_chain A hd x y
  have h4 : s / 2 ≤ ∑ r' ∈ Finset.Icc 1 d, Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i)) := by
    rw [hsum]; linarith
  have h5 : s ^ 2 / 4 ≤ min 1 ((∑ r' ∈ Finset.Icc 1 d,
      Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i))) ^ 2) := by
    apply le_min (by nlinarith)
    have h0 : 0 ≤ s / 2 := by positivity
    have := pow_le_pow_left₀ h0 h4 2
    nlinarith
  linarith

theorem gen74 (c₇ : ℝ) (hc₇ : 0 < c₇) (h72 : L72.Spec c₇) (A : ParallelQueryAlg N t d)
    (hd : 1 ≤ d) (ht : 1 ≤ t)
    (m : ℕ → ℕ) (γ : ℕ → ℝ) (hm : ∀ r ∈ Finset.Icc 1 d, 1 ≤ m r ∧ m r ≤ N)
    (hmono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ d → m r₂ ≤ m r₁)
    (s : ℝ) (hs0 : 0 < s) (hs2 : s ≤ 2)
    (hsum : ∑ r ∈ Finset.Icc 1 d, ((d : ℝ) - r + 1) ^ 2 * γ r ≤ s ^ 2 / 24)
    (Lo Hi : Set (Cube N)) (hsep : ∀ x ∈ Lo, ∀ y ∈ Hi, s ≤ ‖A.finalState x - A.finalState y‖) :
    prSet Hi * prSet (Lo ∩ A.Good7 m γ d) ≤ Real.exp (-(c₇ * s ^ 2 * m d / (24 * t * (d : ℝ) ^ 3))) := by
  have hprA0 : 0 ≤ prSet Hi := by unfold prSet prX; positivity
  rcases Set.eq_empty_or_nonempty Hi with hA | hAne
  · have : prSet Hi = 0 := by unfold prSet prX; rw [hA]; simp
    rw [this, zero_mul]; exact (Real.exp_pos _).le
  have hmd := hm d (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩)
  have hspread : ∑ r' ∈ Finset.Icc 1 d, γ r' * ((d : ℝ) - r' + 1) ^ 2 ≤ s ^ 2 / 24 := by
    rw [Finset.sum_congr rfl (fun r' _ => mul_comm (γ r') (((d : ℝ) - r' + 1) ^ 2))]
    exact hsum
  have h := h72 N (t * d ^ 3) Hi (fun x => A.Dquad d x) (fun x => Dquad_props A x)
    (m d) hmd.1 hmd.2 (s ^ 2 / 24) (s ^ 2 / 12) (by positivity) (by nlinarith)
  have hincl : prSet (Lo ∩ A.Good7 m γ d) ≤
      prX (fun x => s ^ 2 / 12 ≤ distDSet (A.Dquad d x) x Hi ∧
        IsSpread (A.Dquad d x) (m d) (s ^ 2 / 24)) := by
    unfold prSet
    apply prX_mono'
    rintro x ⟨hxL, hxG⟩
    refine ⟨?_, ?_⟩
    · unfold distDSet
      apply le_csInf (hAne.image _)
      rintro _ ⟨y, hy, rfl⟩
      exact key_sep_gen A hd x y s hs0 hs2 (hsep x hxL y hy)
    · exact spread_mono _ _ _ _
        (proposition_7_7 N t d A m γ hm hmono d (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩) x hxG) hspread
  have hexp : -(c₇ * (s ^ 2 / 12 - s ^ 2 / 24) ^ 2 * (m d : ℝ) / (s ^ 2 / 24 * ((t * d ^ 3 : ℕ) : ℝ))) =
      -(c₇ * s ^ 2 * m d / (24 * t * (d : ℝ) ^ 3)) := by
    push_cast
    have htR : (0 : ℝ) < t := by exact_mod_cast ht
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    field_simp
    ring
  rw [hexp] at h
  calc prSet Hi * prSet (Lo ∩ A.Good7 m γ d)
      ≤ prSet Hi * prX (fun x => s ^ 2 / 12 ≤ distDSet (A.Dquad d x) x Hi ∧
          IsSpread (A.Dquad d x) (m d) (s ^ 2 / 24)) := mul_le_mul_of_nonneg_left hincl hprA0
    _ ≤ _ := h

end C84

namespace C84

open MeasureTheory C64

lemma P_integral (N : ℕ) (f : Cube N → ℝ) :
    ∫ x, f x ∂(Measure.pi (fun _ : Fin N => μB)) = EX f := by
  rw [integral_fintype (Integrable.of_finite)]
  unfold EX
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [Measure.real, P_singleton, smul_eq_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]
  simp [div_eq_mul_inv, mul_comm]

lemma prop82_count {N : ℕ} (p : Cube N → ℝ) (hp01 : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (ε : ℝ) :
    ∃ a b : ℝ, b - a = ε / 2 ∧
      min (ε / 2) (prX (fun x => ε ≤ |p x - EX p|) / 2) ≤
        min (prX (fun x => p x ≤ a)) (prX (fun x => b ≤ p x)) := by
  obtain ⟨a, b, hab, h⟩ := proposition_8_2 (Measure.pi (fun _ : Fin N => μB)) p
    (Measurable.of_discrete) hp01 ε
  refine ⟨a, b, hab, ?_⟩
  rw [P_integral] at h
  simp only [Measure.real] at h
  rw [P_set, P_set, P_set] at h
  exact h

end C84

namespace C84

open C64 L62 L72 L74 L73 T7

lemma sep84 {N t d : ℕ} (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x y : Cube N) (a b ε : ℝ)
    (hε : 0 < ε) (hab : b - a = ε / 2) (hx : A.acc x ≤ a) (hy : b ≤ A.acc y) :
    ε / 4 ≤ ‖A.finalState x - A.finalState y‖ := by
  have hB := (proposition_B_1 N t d A x y).2.2
  have hx0' := acc_nonneg A x
  have hx1 := acc_le_one A hd x
  have hy0 := acc_nonneg A y
  have hy1 := acc_le_one A hd y
  set sx := Real.sqrt (A.acc x) with hsx
  set sy := Real.sqrt (A.acc y) with hsy
  have hsx0 : 0 ≤ sx := Real.sqrt_nonneg _
  have hsy0 : 0 ≤ sy := Real.sqrt_nonneg _
  have hsx2 : sx ^ 2 = A.acc x := Real.sq_sqrt hx0'
  have hsy2 : sy ^ 2 = A.acc y := Real.sq_sqrt hy0
  have hsx1 : sx ≤ 1 := by
    rw [hsx]; calc Real.sqrt (A.acc x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx1
      _ = 1 := Real.sqrt_one
  have hsy1 : sy ≤ 1 := by
    rw [hsy]; calc Real.sqrt (A.acc y) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hy1
      _ = 1 := Real.sqrt_one
  have hgap : ε / 2 ≤ A.acc y - A.acc x := by linarith
  have hsypos : 0 < sy := by
    rw [hsy]; apply Real.sqrt_pos.mpr; linarith
  have hsum_pos : 0 < sy + sx := by linarith
  have hprod : (sy - sx) * (sy + sx) = A.acc y - A.acc x := by rw [← hsx2, ← hsy2]; ring
  have hdiff : ε / 4 ≤ sy - sx := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : (sy - sx) * (sy + sx) < ε / 4 * (sy + sx) := mul_lt_mul_of_pos_right hlt hsum_pos
    have h2 : ε / 4 * (sy + sx) ≤ ε / 4 * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h2 : 0 ≤ (Real.sqrt (1 - A.acc x) - Real.sqrt (1 - A.acc y)) ^ 2 := sq_nonneg _
  have hε0 : 0 ≤ ε / 4 := by positivity
  have hsq1 : (ε / 4) ^ 2 ≤ (sy - sx) ^ 2 := pow_le_pow_left₀ hε0 hdiff 2
  have hsq2 : (sx - sy) ^ 2 = (sy - sx) ^ 2 := by ring
  have hsq : (ε / 4) ^ 2 ≤ ‖A.finalState x - A.finalState y‖ ^ 2 := by linarith
  have h0 := norm_nonneg (A.finalState x - A.finalState y)
  exact (pow_le_pow_iff_left₀ hε0 h0 (by norm_num)).mp hsq

lemma lam84 (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (1 / ((min (ε / 2) (δ / 2)) ^ 2 / 4)) ≤ 2 * ((1 + Real.log (1 / δ)) + 3 + 1 / ε) := by
  set δ₀ := min (ε / 2) (δ / 2) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hδ₀inv : 1 / δ₀ ≤ (2 / ε) * (2 / δ) := by
    rw [hδ₀]
    rcases le_total (ε / 2) (δ / 2) with h | h
    · rw [min_eq_left h, one_div_div]
      have : (1 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
      have : 0 ≤ 2 / ε := by positivity
      nlinarith
    · rw [min_eq_right h, one_div_div]
      have : (1 : ℝ) ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
      have : 0 ≤ 2 / δ := by positivity
      nlinarith
  have hlogδ₀ : Real.log (1 / δ₀) ≤ 2 * Real.log 2 + Real.log (1 / ε) + Real.log (1 / δ) := by
    have h1 : Real.log (1 / δ₀) ≤ Real.log ((2 / ε) * (2 / δ)) :=
      Real.log_le_log (by positivity) hδ₀inv
    rw [Real.log_mul (by positivity) (by positivity), div_eq_mul_one_div 2 ε,
      div_eq_mul_one_div 2 δ, Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by positivity)] at h1
    linarith
  have hlogε : Real.log (1 / ε) ≤ 1 / ε := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / ε by positivity); linarith
  have heq : (1 : ℝ) / (δ₀ ^ 2 / 4) = 4 * (1 / δ₀) ^ 2 := by field_simp
  rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h4 : Real.log 4 < 2 := by
    have := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  push_cast
  linarith

lemma final84 (k d t : ℕ) (hd : 1 ≤ d) (ht : 1 ≤ t) (ε L ℓ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : 1 ≤ L) (hℓ : 1 ≤ ℓ) :
    (16 / ε ^ 2) * ((2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * ((16 * t / ε ^ 2) * L) ^ (2 * d) *
      (ℓ + 3 + 1 / ε)) ≤
    (2 : ℝ) ^ ((2 * k + 60) * d ^ 2) * ((t : ℝ) * L / ε) ^ ((2 * k + 60) * d) * ℓ := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hεinv : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hℓ'5 : ℓ + 3 + 1 / ε ≤ 5 * ℓ / ε := by
    rw [le_div_iff₀ hε]
    have h1 : ℓ * ε ≤ ℓ := by nlinarith
    have h2 : 3 * ε ≤ 3 * ℓ := by nlinarith
    have h3 : 1 / ε * ε = 1 := by field_simp
    nlinarith
  set Y := (t : ℝ) * L / ε with hY
  have hY1 : 1 ≤ Y := by
    rw [hY, le_div_iff₀ hε]
    have : (1 : ℝ) ≤ t * L := one_le_mul_of_one_le_of_one_le htR hL
    linarith
  have htεL : (16 * t / ε ^ 2) * L = 16 * Y * (1 / ε) := by rw [hY]; field_simp
  have hpow1 : ((16 * t / ε ^ 2) * L) ^ (2 * d) = (16 : ℝ) ^ (2 * d) * Y ^ (2 * d) * (1 / ε) ^ (2 * d) := by
    rw [htεL, mul_pow, mul_pow]
  have hfac : (16 / ε ^ 2) * (16 : ℝ) ^ (2 * d) * (1 / ε) ^ (2 * d) * (5 / ε) ≤
      (2 : ℝ) ^ (16 * d ^ 2) * (1 / ε) ^ (5 * d) := by
    have he1 : (16 / ε ^ 2) * (16 : ℝ) ^ (2 * d) * (1 / ε) ^ (2 * d) * (5 / ε) =
        (80 * 16 ^ (2 * d)) * (1 / ε) ^ (2 * d + 3) := by
      rw [pow_add]; field_simp; ring
    rw [he1]
    have h16 : (80 : ℝ) * 16 ^ (2 * d) ≤ 2 ^ (16 * d ^ 2) := by
      have : (80 : ℝ) ≤ 2 ^ 7 := by norm_num
      have h162 : (16 : ℝ) ^ (2 * d) = 2 ^ (8 * d) := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]; congr 1; ring
      rw [h162]
      have hexp : 7 + 8 * d ≤ 16 * d ^ 2 := by nlinarith
      calc (80 : ℝ) * 2 ^ (8 * d) ≤ 2 ^ 7 * 2 ^ (8 * d) :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = 2 ^ (7 + 8 * d) := by rw [← pow_add]
        _ ≤ 2 ^ (16 * d ^ 2) := pow_le_pow_right₀ (by norm_num) hexp
    have hε5 : (1 / ε) ^ (2 * d + 3) ≤ (1 / ε) ^ (5 * d) := pow_le_pow_right₀ hεinv (by omega)
    exact mul_le_mul h16 hε5 (by positivity) (by positivity)
  have hY2 : Y ^ (2 * d) * (1 / ε) ^ (5 * d) ≤ Y ^ ((2 * k + 60) * d) := by
    have h1 : (1 / ε) ≤ Y := by
      rw [hY, div_le_div_iff_of_pos_right hε]
      exact one_le_mul_of_one_le_of_one_le htR hL
    have h2 : (1 / ε) ^ (5 * d) ≤ Y ^ (5 * d) := pow_le_pow_left₀ (by positivity) h1 _
    have hexp : 2 * d + 5 * d ≤ (2 * k + 60) * d := by nlinarith
    have h3 : Y ^ (2 * d) * Y ^ (5 * d) ≤ Y ^ ((2 * k + 60) * d) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hY1 hexp
    calc Y ^ (2 * d) * (1 / ε) ^ (5 * d) ≤ Y ^ (2 * d) * Y ^ (5 * d) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := h3
  have h2pow : (2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * 2 ^ (16 * d ^ 2) = 2 ^ ((2 * k + 60) * d ^ 2) := by
    rw [← pow_add]; congr 1; ring
  calc (16 / ε ^ 2) * ((2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * ((16 * t / ε ^ 2) * L) ^ (2 * d) * (ℓ + 3 + 1 / ε))
      ≤ (16 / ε ^ 2) * ((2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * ((16 * t / ε ^ 2) * L) ^ (2 * d) * (5 * ℓ / ε)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hℓ'5 (by positivity)
    _ = (2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * Y ^ (2 * d) *
          ((16 / ε ^ 2) * (16 : ℝ) ^ (2 * d) * (1 / ε) ^ (2 * d) * (5 / ε)) * ℓ := by
        rw [hpow1]; ring
    _ ≤ (2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * Y ^ (2 * d) *
          ((2 : ℝ) ^ (16 * d ^ 2) * (1 / ε) ^ (5 * d)) * ℓ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = ((2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * 2 ^ (16 * d ^ 2)) *
          (Y ^ (2 * d) * (1 / ε) ^ (5 * d)) * ℓ := by ring
    _ ≤ (2 : ℝ) ^ ((2 * k + 60) * d ^ 2) * Y ^ ((2 * k + 60) * d) * ℓ := by
        rw [h2pow]
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_left hY2 (by positivity)

end C84

set_option maxHeartbeats 4000000 in
open C64 L62 L72 L74 L73 T7 C84 in
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d →
    ∀ (A : ParallelQueryAlg N t d) (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ 1 → ∀ η : ℝ, A.IsRegular η →
      η ≤ (2 : ℝ) ^ (-(C * (d : ℝ) ^ 2)) * ((t : ℝ) * (1 + Real.log N) / ε) ^ (-(C * d)) *
        (1 + Real.log (1 / δ))⁻¹ →
      A.devProb ε ≤ δ := by
  obtain ⟨c₇, hc₇, h72⟩ := L72.main
  obtain ⟨k, hk⟩ := numericR c₇ hc₇
  refine ⟨((2 * k + 60 : ℕ) : ℝ), by positivity, ?_⟩
  intro N t d ht hd A ε δ hε hδ0 hδ1 η hreg hη
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hacc01 : ∀ x, 0 ≤ A.acc x ∧ A.acc x ≤ 1 := fun x => ⟨acc_nonneg A x, acc_le_one A hd x⟩
  have hE01 : 0 ≤ EX A.acc ∧ EX A.acc ≤ 1 := by
    unfold EX
    constructor
    · exact div_nonneg (Finset.sum_nonneg (fun x _ => (hacc01 x).1)) (by positivity)
    · rw [div_le_one (by positivity)]
      calc ∑ x, A.acc x ≤ ∑ x : Cube N, (1 : ℝ) := Finset.sum_le_sum (fun x _ => (hacc01 x).2)
        _ = 2 ^ N := by simp
  -- large ε: no deviation is possible
  by_cases hε1 : 1 < ε
  · have : A.devProb ε = 0 := by
      unfold ParallelQueryAlg.devProb
      apply prX_eq_zero
      intro x hx
      have h1 := hacc01 x
      have : |A.acc x - EX A.acc| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hE01.1, hE01.2, h1.1, h1.2]
      linarith
    rw [this]; exact hδ0.le
  rw [not_lt] at hε1
  by_contra hcon
  rw [not_le] at hcon
  -- thresholds splitting the deviation
  obtain ⟨a, b, hab, hsplit⟩ := prop82_count A.acc hacc01 ε
  set δ₀ := min (ε / 2) (δ / 2) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hδ₀le : δ₀ ≤ 1 / 2 := le_trans (min_le_right _ _) (by linarith)
  have hmin : δ₀ ≤ min (ε / 2) (prX (fun x => ε ≤ |A.acc x - EX A.acc|) / 2) := by
    apply min_le_min le_rfl
    have : δ < prX (fun x => ε ≤ |A.acc x - EX A.acc|) := hcon
    linarith
  have hLo : δ₀ ≤ prX (fun x => A.acc x ≤ a) := (hmin.trans hsplit).trans (min_le_left _ _)
  have hHi : δ₀ ≤ prX (fun x => b ≤ A.acc x) := (hmin.trans hsplit).trans (min_le_right _ _)
  set Lo : Set (Cube N) := {x | A.acc x ≤ a} with hLoDef
  set Hi : Set (Cube N) := {x | b ≤ A.acc x} with hHiDef
  have hpLo : δ₀ ≤ prSet Lo := hLo
  have hpHi : δ₀ ≤ prSet Hi := hHi
  have hex : ∀ (P : Cube N → Prop), 0 < prX P → ∃ x, P x := by
    intro P hP
    by_contra hc
    rw [not_exists] at hc
    have := prX_eq_zero P hc
    linarith
  obtain ⟨x0, hx0⟩ := hex _ (lt_of_lt_of_le hδ₀pos hLo)
  obtain ⟨y0, hy0⟩ := hex _ (lt_of_lt_of_le hδ₀pos hHi)
  have hNpos : 1 ≤ N := by
    by_contra hN
    have hN0 : N = 0 := by omega
    subst hN0
    have : x0 = y0 := funext (fun i => i.elim0)
    rw [this] at hx0
    have : A.acc y0 ≤ a := hx0
    have : b ≤ A.acc y0 := hy0
    linarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  -- separation
  set s := ε / 4 with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ≤ 2 := by rw [hs]; linarith
  have hsep : ∀ x ∈ Lo, ∀ y ∈ Hi, s ≤ ‖A.finalState x - A.finalState y‖ := by
    intro x hx y hy
    exact sep84 A hd x y a b ε hε hab hx hy
  -- parameters
  set δ' := δ₀ ^ 2 / 4 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ₀sq : δ₀ ^ 2 ≤ δ₀ := by
    rw [sq]; exact mul_le_of_le_one_right hδ₀pos.le (by linarith)
  have hδ'1 : δ' < 1 := by rw [hδ']; linarith
  set L := 1 + Real.log N with hL
  set ℓ := 1 + Real.log (1 / δ) with hℓ
  set ℓ' := ℓ + 3 + 1 / ε with hℓ'
  set lam := Real.log (1 / δ') with hlam
  set mu := Real.log (d / δ') with hmu
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hNR
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  have hlogδ : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; linarith
  have hεinv : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hℓ'1 : 1 ≤ ℓ' := by rw [hℓ']; linarith
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by rw [le_div_iff₀ hδ'0]; linarith)
  have hlamℓ : lam ≤ 2 * ℓ' := by
    rw [hlam, hδ', hδ₀, hℓ', hℓ]
    exact lam84 ε δ hε hε1 hδ0 hδ1
  have hmu0 : 0 ≤ mu := Real.log_nonneg (by rw [le_div_iff₀ hδ'0]; linarith)
  have hmud : mu ≤ d + 2 * ℓ' := by
    rw [hmu, div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d by linarith)
    rw [← hlam]; linarith
  set c₇' := c₇ * ε ^ 2 / 16 with hc₇'
  have hc₇'pos : 0 < c₇' := by positivity
  set γ : ℕ → ℝ := fun r => ε ^ 2 / 16 * gam d r with hγ
  have hγpos : ∀ r, 0 < γ r := fun r => by have := gam_pos d r; positivity
  set m : ℕ → ℕ := fun r => mseq c₇' t d L lam mu (d - r) with hm
  -- the upper bound on m 1
  set tε : ℝ := 16 * t / ε ^ 2 with htε
  have htε1 : 1 ≤ tε := by
    rw [htε, le_div_iff₀ (by positivity)]
    have : ε ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one₀ hε1 hε.le hε1
    linarith
  set Qb := 1 + 768 / c₇' * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L with hQb
  set Rb := 768 / c₇' * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * mu + 2 with hRb
  have hQbeq : Qb = 1 + 768 / c₇ * tε * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * L := by
    rw [hQb, hc₇', htε]; field_simp
  have hRbeq : Rb = 768 / c₇ * tε * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) * mu + 2 := by
    rw [hRb, hc₇', htε]; field_simp
  have hK0 : 0 ≤ 768 / c₇' * t * (d : ℝ) ^ 3 * (1728 * (4096 : ℝ) ^ d) := by positivity
  have hQ1 : 1 ≤ Qb := by rw [hQb]; linarith [mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ L)]
  have hR0 : 0 ≤ Rb := by rw [hRb]; linarith [mul_nonneg hK0 hmu0]
  have hmb := mseq_bound c₇' t d L lam mu hc₇'pos (by linarith) hmu0 Qb Rb le_rfl le_rfl (d - 1)
  have hm0 : (mseq c₇' t d L lam mu 0 : ℝ) ≤ 864 / c₇ * tε * (d : ℝ) ^ 3 * lam + 2 := by
    simp only [mseq]
    push_cast
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 864 / c₇' * t * (d : ℝ) ^ 3 * lam by positivity)
    have heq : 864 / c₇' * t * (d : ℝ) ^ 3 * lam = 864 / c₇ * tε * (d : ℝ) ^ 3 * lam := by
      rw [hc₇', htε]; field_simp
    linarith
  have hm1 : (m 1 : ℝ) ≤ Qb ^ d * ((864 / c₇ * tε * (d : ℝ) ^ 3 * lam + 2) + d * Rb) := by
    show (mseq c₇' t d L lam mu (d - 1) : ℝ) ≤ _
    refine hmb.trans ?_
    have hpow : Qb ^ (d - 1) ≤ Qb ^ d := pow_le_pow_right₀ hQ1 (by omega)
    have hcast : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
    have h1 : (mseq c₇' t d L lam mu 0 : ℝ) + ((d - 1 : ℕ) : ℝ) * Rb ≤
        (864 / c₇ * tε * (d : ℝ) ^ 3 * lam + 2) + d * Rb := by
      have := mul_le_mul_of_nonneg_right hcast hR0
      linarith
    have h2 : 0 ≤ (mseq c₇' t d L lam mu 0 : ℝ) + ((d - 1 : ℕ) : ℝ) * Rb := by positivity
    calc Qb ^ (d - 1) * ((mseq c₇' t d L lam mu 0 : ℝ) + ((d - 1 : ℕ) : ℝ) * Rb)
        ≤ Qb ^ d * ((mseq c₇' t d L lam mu 0 : ℝ) + ((d - 1 : ℕ) : ℝ) * Rb) :=
          mul_le_mul_of_nonneg_right hpow h2
      _ ≤ Qb ^ d * ((864 / c₇ * tε * (d : ℝ) ^ 3 * lam + 2) + d * Rb) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hnum := hk tε d L ℓ' lam mu htε1 hd hL1 hℓ'1 hlam0 hlamℓ hmu0 hmud
  rw [← hQbeq, ← hRbeq] at hnum
  -- the threshold
  set X := (2 : ℝ) ^ ((2 * k + 60) * d ^ 2) * ((t : ℝ) * L / ε) ^ ((2 * k + 60) * d) * ℓ with hX
  have htL : (1 : ℝ) ≤ t * L := one_le_mul_of_one_le_of_one_le htR hL1
  have htLε : (1 : ℝ) ≤ t * L / ε := by rw [le_div_iff₀ hε]; linarith
  have hXpos : 0 < X := by rw [hX]; positivity
  have hthr : (2 : ℝ) ^ (-(((2 * k + 60 : ℕ) : ℝ) * (d : ℝ) ^ 2)) *
      ((t : ℝ) * (1 + Real.log N) / ε) ^ (-(((2 * k + 60 : ℕ) : ℝ) * d)) * (1 + Real.log (1 / δ))⁻¹ =
        1 / X := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by positivity)]
    rw [show ((2 * k + 60 : ℕ) : ℝ) * (d : ℝ) ^ 2 = (((2 * k + 60) * d ^ 2 : ℕ) : ℝ) by push_cast; ring,
      show ((2 * k + 60 : ℕ) : ℝ) * (d : ℝ) = (((2 * k + 60) * d : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast]
    rw [hX, ← hL, ← hℓ]
    field_simp
  rw [hthr] at hη
  have hXbig : 4 * (m 1 : ℝ) / γ 1 ≤ X := by
    have h1 : 1 / gam d 1 ≤ 1728 * (4096 : ℝ) ^ d := inv_gam_le d 1
    have hg := gam_pos d 1
    have h2 : 4 * (m 1 : ℝ) / γ 1 = (16 / ε ^ 2) * (4 * (m 1 : ℝ) / gam d 1) := by
      rw [hγ]; field_simp
    have h3 : 4 * (m 1 : ℝ) / gam d 1 ≤ 4 * (1728 * (4096 : ℝ) ^ d) * (m 1 : ℝ) := by
      rw [div_eq_mul_one_div]
      have : (0 : ℝ) ≤ 4 * (m 1 : ℝ) := by positivity
      calc 4 * (m 1 : ℝ) * (1 / gam d 1) ≤ 4 * (m 1 : ℝ) * (1728 * (4096 : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left h1 this
        _ = 4 * (1728 * (4096 : ℝ) ^ d) * (m 1 : ℝ) := by ring
    have h4 : 4 * (1728 * (4096 : ℝ) ^ d) * (m 1 : ℝ) ≤ 4 * (1728 * (4096 : ℝ) ^ d) * Qb ^ d *
        ((864 / c₇ * tε * (d : ℝ) ^ 3 * lam + 2) + d * Rb) := by
      rw [mul_assoc (4 * (1728 * (4096 : ℝ) ^ d))]
      exact mul_le_mul_of_nonneg_left hm1 (by positivity)
    -- the final comparison
    have h5 : (16 / ε ^ 2) * ((2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * (tε * L) ^ (2 * d) * ℓ') ≤ X := by
      rw [hX, htε, hℓ']
      exact final84 k d t hd ht ε L ℓ hε hε1 hL1 hℓ1
    have h6 : 4 * (1728 * (4096 : ℝ) ^ d) * Qb ^ d * ((864 / c₇ * tε * (d : ℝ) ^ 3 * lam + 2) + d * Rb) ≤
        (2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * (tε * L) ^ (2 * d) * ℓ' := hnum
    rw [h2]
    calc (16 / ε ^ 2) * (4 * (m 1 : ℝ) / gam d 1)
        ≤ (16 / ε ^ 2) * ((2 : ℝ) ^ ((2 * k + 44) * d ^ 2) * (tε * L) ^ (2 * d) * ℓ') := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ ≤ X := h5
  have hγ1 := hγpos 1
  have hm1pos : (1 : ℝ) ≤ m 1 := by exact_mod_cast mseq_pos c₇' t d L lam mu (d - 1)
  have hη0 : 0 ≤ η := by
    have := eta_lower A ht hd η hreg
    by_contra h; rw [not_le] at h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N : (0 : ℝ) ≤ N) h.le; linarith
  have hηm : η * (4 * m 1) ≤ γ 1 := by
    have h1 : 4 * (m 1 : ℝ) ≤ X * γ 1 := by
      rw [div_le_iff₀ hγ1] at hXbig; linarith
    calc η * (4 * m 1) ≤ (1 / X) * (X * γ 1) := mul_le_mul hη h1 (by positivity) (by positivity)
      _ = γ 1 := by field_simp
  have hγle : γ 1 ≤ 1 := by
    have hg1 := gam_le d 1
    have hg0 := gam_pos d 1
    have he : ε ^ 2 / 16 ≤ 1 := by
      have : ε ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one₀ hε1 hε.le hε1
      linarith
    show ε ^ 2 / 16 * gam d 1 ≤ 1
    calc ε ^ 2 / 16 * gam d 1 ≤ 1 * gam d 1 := mul_le_mul_of_nonneg_right he hg0.le
      _ ≤ 1 := by linarith
  -- N is large
  have hNm : ∀ r ∈ Finset.Icc 1 d, 1 ≤ m r ∧ m r ≤ N := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    refine ⟨mseq_pos c₇' t d L lam mu (d - r), ?_⟩
    have hmr : m r ≤ m 1 := mseq_mono c₇' t d L lam mu (by omega : d - r ≤ d - 1)
    have hNη := eta_lower A ht hd η hreg
    have : (m 1 : ℝ) ≤ N := by
      have h1 : (4 * m 1 : ℝ) ≤ (4 * m 1) * (N * η) := by
        have : (0 : ℝ) ≤ 4 * m 1 := by positivity
        exact le_mul_of_one_le_right this hNη
      have h2 : (4 * m 1 : ℝ) * (N * η) = N * (η * (4 * m 1)) := by ring
      have h3 : (N : ℝ) * (η * (4 * m 1)) ≤ N * 1 := by
        apply mul_le_mul_of_nonneg_left (hηm.trans hγle) (by positivity)
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    exact le_trans hmr (by exact_mod_cast this)
  have hmono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ d → m r₂ ≤ m r₁ := by
    intro r₁ r₂ h1 h2 h3
    exact mseq_mono c₇' t d L lam mu (by omega : d - r₂ ≤ d - r₁)
  -- round 1 is never bad
  have hbad1 : ∀ x, x ∉ A.Bad7 m γ 1 := by
    intro x
    apply bad1_empty A hd m γ η (fun i x => w1_le A hd η hreg i x)
    have h1 : (m 1 : ℝ) * η = η * (4 * m 1) / 4 := by ring
    rw [h1]; linarith
  -- the sums
  have hH3 : ∑ r ∈ Finset.Icc 1 d, ((d : ℝ) - r + 1) ^ 2 * γ r ≤ s ^ 2 / 24 := by
    have h := sumH3 d
    have heq : ∑ r ∈ Finset.Icc 1 d, ((d : ℝ) - r + 1) ^ 2 * γ r =
        ε ^ 2 / 16 * ∑ r ∈ Finset.Icc 1 d, ((d : ℝ) - r + 1) ^ 2 * gam d r := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; rw [hγ]; ring
    rw [heq, hs]
    have : ε ^ 2 / 16 * ∑ r ∈ Finset.Icc 1 d, ((d : ℝ) - r + 1) ^ 2 * gam d r ≤ ε ^ 2 / 16 * (1 / 864) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    linarith
  have hH4 : ∀ r, 2 ≤ r → r ≤ d → 384 * ∑ r' ∈ Finset.Icc 1 (r - 1), γ r' * ((r : ℝ) - r') ^ 2 ≤ γ r := by
    intro r h2 hrd
    have h := sumH4 d r h2 hrd
    have heq : ∑ r' ∈ Finset.Icc 1 (r - 1), γ r' * ((r : ℝ) - r') ^ 2 =
        ε ^ 2 / 16 * ∑ r' ∈ Finset.Icc 1 (r - 1), gam d r' * ((r : ℝ) - r') ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r' _; rw [hγ]; ring
    rw [heq]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ ε ^ 2 / 16)
    rw [hγ]; simp only
    linarith
  -- bounds from Lemmas 7.3 and 7.4
  have h73 : ∀ r ∈ Finset.Icc 2 d, prSet (A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) ≤ δ' / d := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hηr : η ≤ γ r / (4 * m r) := by
      have hmr : (m r : ℝ) ≤ m 1 := by exact_mod_cast mseq_mono c₇' t d L lam mu (by omega : d - r ≤ d - 1)
      have hmr1 : (1 : ℝ) ≤ m r := by exact_mod_cast mseq_pos c₇' t d L lam mu (d - r)
      have hg : γ 1 ≤ γ r := by
        rw [hγ]; simp only
        exact mul_le_mul_of_nonneg_left (gam_mono d 1 r (by omega)) (by positivity)
      rw [le_div_iff₀ (by positivity)]
      have : η * (4 * m r) ≤ η * (4 * m 1) := mul_le_mul_of_nonneg_left (by linarith) hη0
      linarith
    have hb := L73.main7 c₇ hc₇ h72 N t d A m γ hNm hmono r hr.1 hr.2 η hreg hηr (hH4 r hr.1 hr.2)
    refine hb.trans ?_
    have hstep := mseq_step c₇' t d L lam mu r (by omega) hr.2
    have hmr1 : m (r - 1) = mseq c₇' t d L lam mu (d - r + 1) := by
      show mseq c₇' t d L lam mu (d - (r - 1)) = _
      congr 1; omega
    have hrR : (0 : ℝ) < r := by have : (2 : ℝ) ≤ r := by exact_mod_cast hr.1
                                 linarith
    have hgr := gam_pos d r
    have hexp : (m r : ℝ) * L + mu ≤ c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3) := by
      rw [hmr1, le_div_iff₀ (by positivity)]
      have : 768 / c₇' * (t * (r : ℝ) ^ 3 / gam d r) * ((m r : ℝ) * L + mu) ≤
          (mseq c₇' t d L lam mu (d - r + 1) : ℝ) := hstep
      have hc : c₇ / 768 * γ r * (768 / c₇' * (t * (r : ℝ) ^ 3 / gam d r) * ((m r : ℝ) * L + mu)) =
          ((m r : ℝ) * L + mu) * (t * (r : ℝ) ^ 3) := by
        rw [hγ, hc₇']; field_simp
      have hpos : 0 ≤ c₇ / 768 * γ r := by have := hγpos r; positivity
      have := mul_le_mul_of_nonneg_left this hpos
      linarith
    have hchoose : (N.choose (m r) : ℝ) ≤ Real.exp ((m r : ℝ) * L) := by
      have h1 : (N.choose (m r) : ℝ) ≤ (N : ℝ) ^ (m r) := by exact_mod_cast Nat.choose_le_pow N (m r)
      have h2 : (N : ℝ) ^ (m r) = Real.exp ((m r : ℝ) * Real.log N) := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < (N : ℝ) ^ (m r)), Real.log_pow]
      have h3 : Real.exp ((m r : ℝ) * Real.log N) ≤ Real.exp ((m r : ℝ) * L) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left (by rw [hL]; linarith) (by positivity)
      linarith
    calc (N.choose (m r) : ℝ) * Real.exp (-(c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3)))
        ≤ Real.exp ((m r : ℝ) * L) * Real.exp (-((m r : ℝ) * L + mu)) := by
          apply mul_le_mul hchoose (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
      _ = Real.exp (-mu) := by rw [← Real.exp_add]; congr 1; ring
      _ = δ' / d := by
          rw [Real.exp_neg, hmu, Real.exp_log (by positivity)]; field_simp
  have h74 := gen74 c₇ hc₇ h72 A hd ht m γ hNm hmono s hs0 hs2 hH3 Lo Hi hsep
  have h74' : prSet Hi * prSet (Lo ∩ A.Good7 m γ d) ≤ δ' := by
    refine h74.trans ?_
    have h0 : 864 / c₇' * t * (d : ℝ) ^ 3 * lam ≤ m d := by
      show _ ≤ (mseq c₇' t d L lam mu (d - d) : ℝ)
      rw [Nat.sub_self]; exact mseq_zero_ge c₇' t d L lam mu
    have hexp : lam ≤ c₇ * s ^ 2 * m d / (24 * t * (d : ℝ) ^ 3) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ c₇ * s ^ 2)
      have h2 : c₇ * s ^ 2 * (864 / c₇' * t * (d : ℝ) ^ 3 * lam) = 36 * (lam * (24 * t * (d : ℝ) ^ 3)) := by
        rw [hs, hc₇']; field_simp; ring
      have h3 : 0 ≤ lam * (24 * t * (d : ℝ) ^ 3) := by positivity
      linarith
    calc Real.exp (-(c₇ * s ^ 2 * m d / (24 * t * (d : ℝ) ^ 3))) ≤ Real.exp (-lam) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = δ' := by rw [Real.exp_neg, hlam, Real.exp_log (by positivity)]; field_simp
  -- decomposition of the low set
  have hLoD : prSet Lo ≤ prSet (Lo ∩ A.Good7 m γ d) + δ' := by
    have h1 : prSet Lo ≤ prSet (Lo ∩ A.Good7 m γ d) +
        prX (fun x => ∃ r ∈ Finset.Icc 2 d, x ∈ A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) := by
      unfold prSet
      apply prX_union2
      intro x hx
      by_cases hg : x ∈ A.Good7 m γ d
      · left; exact ⟨hx, hg⟩
      · right; exact first_bad7 A m γ x (hbad1 x) hg
    have h2 := prX_exists_set (Finset.Icc 2 d)
      (fun r x => x ∈ A.Bad7 m γ r ∩ A.Good7 m γ (r - 1))
    have h3 : ∑ r ∈ Finset.Icc 2 d, prX (fun x => x ∈ A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) ≤
        ∑ r ∈ Finset.Icc 2 d, δ' / d := Finset.sum_le_sum h73
    have h4 : ∑ r ∈ Finset.Icc 2 d, δ' / (d : ℝ) ≤ δ' := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      rw [show ((d + 1 - 2 : ℕ) : ℝ) = (d : ℝ) - 1 by rw [Nat.cast_sub (by omega)]; push_cast; ring]
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      rw [show ((d : ℝ) - 1) * δ' = δ' * d - δ' by ring]
      linarith
    linarith
  -- contradiction
  have hRG' : prSet Lo - δ' ≤ prSet (Lo ∩ A.Good7 m γ d) := by linarith
  have hpos : 0 ≤ prSet Lo - δ' := by
    have : δ' ≤ δ₀ := by rw [hδ']; linarith [hδ₀sq]
    linarith
  have h1 : δ₀ * (prSet Lo - δ') ≤ prSet Hi * prSet (Lo ∩ A.Good7 m γ d) :=
    mul_le_mul hpHi hRG' hpos (by linarith)
  have h2 : δ₀ * (δ₀ - δ') ≤ δ₀ * (prSet Lo - δ') :=
    mul_le_mul_of_nonneg_left (by linarith) hδ₀pos.le
  have h3 : δ' < δ₀ * (δ₀ - δ') := by
    rw [hδ']
    have h3a : δ₀ ^ 3 ≤ δ₀ ^ 2 / 2 := by
      have e : δ₀ ^ 3 = δ₀ * δ₀ ^ 2 := by ring
      rw [e]; have := mul_le_mul_of_nonneg_right hδ₀le (sq_nonneg δ₀); linarith
    have h3b : 0 < δ₀ ^ 2 := by positivity
    have h3c : δ₀ * (δ₀ - δ₀ ^ 2 / 4) = δ₀ ^ 2 - δ₀ ^ 3 / 4 := by ring
    rw [h3c]; linarith
  linarith
