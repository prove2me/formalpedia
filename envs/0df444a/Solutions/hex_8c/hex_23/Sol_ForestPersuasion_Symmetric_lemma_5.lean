-- Prove2me | solution 1 for ForestPersuasion.Symmetric.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:00:25.733456+00:00
-- url     : https://prove2.me/submissions/3ec11208-8e14-4312-bf90-fbe075077270

import Theorems.hex_26.hex_a4.Thm_ForestPersuasion_Symmetric_lemma_2
import Definitions.hex_59.hex_2d.Def_ForestPersuasion_Symmetric_LPs

open scoped NNReal ENNReal
open Classical

namespace ForestPersuasion.L5Aux
open ForestPersuasion.Symmetric

section Forest
variable {n : ℕ} (G : Hierarchy n)

theorem mem_desc {i r : Fin n} : r ∈ G.descendants i ↔ Relation.ReflTransGen G.Edge i r := by
  simp [Hierarchy.descendants]

theorem self_mem_desc (i : Fin n) : i ∈ G.descendants i := (mem_desc G).2 Relation.ReflTransGen.refl

theorem desc_trans {i j r : Fin n} (h1 : j ∈ G.descendants i) (h2 : r ∈ G.descendants j) :
    r ∈ G.descendants i :=
  (mem_desc G).2 (((mem_desc G).1 h1).trans ((mem_desc G).1 h2))

end Forest

section Ex
variable {n : ℕ} {M : Type} (μ : ℝ) (σ : Scheme n M)

/-- Mixture expectation `μ E[F(1,·)|ω=1] + (1-μ) E[F(0,·)|ω=0]` in `ℝ≥0∞`. -/
noncomputable def Ex (F : Bool → (Fin n → M) → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal μ * ∑' s, σ true s * F true s +
    ENNReal.ofReal (1 - μ) * ∑' s, σ false s * F false s

theorem Ex_congr {F G : Bool → (Fin n → M) → ℝ≥0∞}
    (h : ∀ w s, σ w s ≠ 0 → F w s = G w s) : Ex μ σ F = Ex μ σ G := by
  unfold Ex
  have : ∀ w, ∑' s, σ w s * F w s = ∑' s, σ w s * G w s := fun w => by
    congr 1
    funext s
    by_cases hs : σ w s = 0
    · simp [hs]
    · rw [h w s hs]
  rw [this true, this false]

theorem Ex_sum {ι : Type*} (T : Finset ι) (F : ι → Bool → (Fin n → M) → ℝ≥0∞) :
    Ex μ σ (fun w s => ∑ k ∈ T, F k w s) = ∑ k ∈ T, Ex μ σ (F k) := by
  unfold Ex
  simp only [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
    Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem Ex_mul (c : ℝ≥0∞) (F : Bool → (Fin n → M) → ℝ≥0∞) :
    Ex μ σ (fun w s => c * F w s) = c * Ex μ σ F := by
  unfold Ex
  have : ∀ w, ∑' s, σ w s * (c * F w s) = c * ∑' s, σ w s * F w s := fun w => by
    rw [← ENNReal.tsum_mul_left]
    congr 1
    funext s
    ring
  rw [this true, this false]
  ring

theorem Ex_zero : Ex μ σ (fun _ _ => 0) = 0 := by simp [Ex]

theorem Ex_le (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (C : ℝ≥0∞) {F : Bool → (Fin n → M) → ℝ≥0∞}
    (hF : ∀ w s, F w s ≤ C) : Ex μ σ F ≤ C := by
  unfold Ex
  have hb : ∀ w, ∑' s, σ w s * F w s ≤ C := fun w => by
    calc ∑' s, σ w s * F w s ≤ ∑' s, σ w s * C :=
          ENNReal.tsum_le_tsum (fun s => by gcongr; exact hF w s)
      _ = C := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  calc ENNReal.ofReal μ * ∑' s, σ true s * F true s +
        ENNReal.ofReal (1 - μ) * ∑' s, σ false s * F false s
      ≤ ENNReal.ofReal μ * C + ENNReal.ofReal (1 - μ) * C := by
        gcongr
        · exact hb true
        · exact hb false
    _ = C := by
        rw [← add_mul, ← ENNReal.ofReal_add hμ0 (by linarith)]
        simp

theorem Ex_ne_top (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {F : Bool → (Fin n → M) → ℝ≥0∞}
    (hF : ∀ w s, F w s ≤ 1) : Ex μ σ F ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (Ex_le μ σ hμ0 hμ1 1 hF)

end Ex

section Tower
variable {n : ℕ} {M : Type}

theorem obsMass_le (I : Model n) (σ : Scheme n M) (w : Bool) (i : Fin n)
    (o : Observation I M i) : observationMass I σ w i o ≤ 1 := by
  unfold observationMass
  calc ∑' s, (if observe I i s = o then σ w s else 0) ≤ ∑' s, σ w s :=
        ENNReal.tsum_le_tsum (fun s => by split_ifs <;> simp)
    _ = 1 := PMF.tsum_coe _

theorem tsum_by_obs (I : Model n) (σ : Scheme n M) (w : Bool) (i : Fin n)
    (g : Observation I M i → ℝ≥0∞) :
    ∑' s, σ w s * g (observe I i s) = ∑' o, observationMass I σ w i o * g o := by
  rw [← (Equiv.sigmaFiberEquiv (observe I i)).tsum_eq, ENNReal.tsum_sigma']
  congr 1
  funext o
  have h1 : ∀ x : {s // observe I i s = o},
      σ w ((Equiv.sigmaFiberEquiv (observe I i)) ⟨o, x⟩) *
        g (observe I i ((Equiv.sigmaFiberEquiv (observe I i)) ⟨o, x⟩)) = σ w x.1 * g o := by
    intro x
    simp only [Equiv.sigmaFiberEquiv_apply]
    rw [x.2]
  rw [tsum_congr h1, ENNReal.tsum_mul_right]
  congr 1
  unfold observationMass
  refine (tsum_subtype {s | observe I i s = o} (fun s => σ w s)).trans ?_
  congr 1
  funext s
  simp [Set.indicator_apply]

/-- Tower property: for an event determined by receiver `i`'s observation, the mass of state 1
equals the mixture expectation of the posterior on the event. -/
theorem tower (I : Model n) (σ : Scheme n M) (hμ0 : 0 < I.prior) (hμ1 : I.prior < 1)
    (i : Fin n) (Φ : Observation I M i → ℝ≥0∞) :
    ENNReal.ofReal I.prior * ∑' s, σ true s * Φ (observe I i s) =
      Ex I.prior σ (fun _ s => ENNReal.ofReal (posterior I σ i s) * Φ (observe I i s)) := by
  unfold Ex
  set ψ : Observation I M i → ℝ := fun o =>
    I.prior * (observationMass I σ true i o).toReal /
      (I.prior * (observationMass I σ true i o).toReal +
        (1 - I.prior) * (observationMass I σ false i o).toReal) with hψ
  have hpost : ∀ s, posterior I σ i s = ψ (observe I i s) := fun s => rfl
  simp only [hpost]
  rw [tsum_by_obs I σ true i Φ,
    tsum_by_obs I σ true i (fun o => ENNReal.ofReal (ψ o) * Φ o),
    tsum_by_obs I σ false i (fun o => ENNReal.ofReal (ψ o) * Φ o)]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_add]
  congr 1
  funext o
  set m1 := observationMass I σ true i o
  set m0 := observationMass I σ false i o
  have h1 : m1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (obsMass_le I σ true i o)
  have h0 : m0 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (obsMass_le I σ false i o)
  have key : ENNReal.ofReal I.prior * m1 =
      (ENNReal.ofReal I.prior * m1 + ENNReal.ofReal (1 - I.prior) * m0) * ENNReal.ofReal (ψ o) := by
    rw [← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_toReal h0]
    have ha : 0 ≤ m1.toReal := ENNReal.toReal_nonneg
    have hb : 0 ≤ m0.toReal := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_mul hμ0.le, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) hb),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change I.prior * m1.toReal = (I.prior * m1.toReal + (1 - I.prior) * m0.toReal) *
      (I.prior * m1.toReal / (I.prior * m1.toReal + (1 - I.prior) * m0.toReal))
    by_cases hD : I.prior * m1.toReal + (1 - I.prior) * m0.toReal = 0
    · have : I.prior * m1.toReal = 0 := by
        have := mul_nonneg (show (0:ℝ) ≤ 1 - I.prior by linarith) hb
        have := mul_nonneg hμ0.le ha
        linarith
      rw [hD, this]
      simp
    · field_simp
  calc ENNReal.ofReal I.prior * (m1 * Φ o) = (ENNReal.ofReal I.prior * m1) * Φ o := by ring
    _ = _ := by rw [key]; ring

theorem factor {α : Type} [Inhabited α] (I : Model n) (i : Fin n) (F : (Fin n → M) → α)
    (h : ∀ s s', observe I i s = observe I i s' → F s = F s') :
    ∃ Φ : Observation I M i → α, ∀ s, F s = Φ (observe I i s) := by
  refine ⟨fun o => if hx : ∃ s, observe I i s = o then F hx.choose else default, fun s => ?_⟩
  have hx : ∃ s', observe I i s' = observe I i s := ⟨s, rfl⟩
  simp only [hx, dif_pos]
  exact h _ _ hx.choose_spec.symm

theorem tower' (I : Model n) (σ : Scheme n M) (hμ0 : 0 < I.prior) (hμ1 : I.prior < 1)
    (i : Fin n) (H : (Fin n → M) → ℝ≥0∞)
    (h : ∀ s s', observe I i s = observe I i s' → H s = H s') :
    ENNReal.ofReal I.prior * ∑' s, σ true s * H s =
      Ex I.prior σ (fun _ s => ENNReal.ofReal (posterior I σ i s) * H s) := by
  obtain ⟨Φ, hΦ⟩ := factor I i H h
  simp only [hΦ]
  exact tower I σ hμ0 hμ1 i Φ

theorem obs_desc (I : Model n) {j r : Fin n} (hr : r ∈ I.hierarchy.descendants j)
    {s s' : Fin n → M} (h : observe I j s = observe I j s') : observe I r s = observe I r s' := by
  funext k
  have := congrFun h ⟨k.val, desc_trans I.hierarchy hr k.2⟩
  simpa [observe] using this

theorem post_det (I : Model n) (σ : Scheme n M) (r : Fin n) {s s' : Fin n → M}
    (h : observe I r s = observe I r s') : posterior I σ r s = posterior I σ r s' := by
  simp only [posterior, h]

end Tower

open Matrix

section LP
variable {n : ℕ}

theorem pf_iff {R C : Type} [Fintype R] [Fintype C] (A : Matrix R C ℝ) (b : R → ℝ) (x : C → ℝ) :
    ModernConvex.LPDuality.PrimalFeasible (equalityMatrix A) (equalityRhs b) x ↔
      (∀ r, (A *ᵥ x) r = b r) ∧ ∀ c, 0 ≤ x c := by
  have e1 : ∀ r, (equalityMatrix A *ᵥ x) (Sum.inl (true, r)) = (A *ᵥ x) r := by
    intro r; simp [Matrix.mulVec, dotProduct, equalityMatrix]
  have e2 : ∀ r, (equalityMatrix A *ᵥ x) (Sum.inl (false, r)) = -(A *ᵥ x) r := by
    intro r; simp [Matrix.mulVec, dotProduct, equalityMatrix]
  have e3 : ∀ c, (equalityMatrix A *ᵥ x) (Sum.inr c) = x c := by
    intro c; simp [Matrix.mulVec, dotProduct, equalityMatrix]
  unfold ModernConvex.LPDuality.PrimalFeasible
  rw [Pi.le_def]
  constructor
  · intro h
    refine ⟨fun r => ?_, fun c => ?_⟩
    · have h1 := h (Sum.inl (true, r))
      have h2 := h (Sum.inl (false, r))
      rw [e1] at h1
      rw [e2] at h2
      simp only [equalityRhs] at h1 h2
      simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
      linarith
    · have h3 := h (Sum.inr c)
      rw [e3] at h3
      simpa [equalityRhs] using h3
  · rintro ⟨h1, h2⟩ r
    rcases r with ⟨s, r⟩ | c
    · cases s
      · rw [e2]; simp [equalityRhs, h1]
      · rw [e1]; simp [equalityRhs, h1]
    · rw [e3]; simpa [equalityRhs] using h2 c

/-- The rows of LP1 indexed by the subtree vector `q` of receiver `i` select these columns. -/
noncomputable def S (I : Model n) (i : Fin n) (q : SubtreeVector I i) : Finset (GridVector I) :=
  Finset.univ.filter (fun l : GridVector I => ∀ j : {j // j ∈ I.hierarchy.descendants i}, l j.val = q j)

theorem mem_S (I : Model n) (i : Fin n) (q : SubtreeVector I i) (l : GridVector I) :
    l ∈ S I i q ↔ ∀ j : {j // j ∈ I.hierarchy.descendants i}, l j.val = q j := by
  simp [S]

theorem row_inl (I : Model n) (X : Weights I) (w : Bool) :
    (matrix1 I *ᵥ X) (Sum.inl w) = ∑ l, X (w, l) := by
  simp only [Matrix.mulVec, dotProduct, matrix1, Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  cases w <;> simp

theorem row_inr (I : Model n) (X : Weights I) (i : Fin n) (q : SubtreeVector I i) :
    (matrix1 I *ᵥ X) (Sum.inr ⟨i, q⟩) =
      ∑ l ∈ S I i q, ((1 - (q (selfNode I i)).val) * I.prior * X (true, l) -
        (q (selfNode I i)).val * (1 - I.prior) * X (false, l)) := by
  simp only [Matrix.mulVec, dotProduct, matrix1, Fintype.sum_prod_type]
  rw [Fintype.sum_bool, ← Finset.sum_add_distrib, S, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : ∀ j : {j // j ∈ I.hierarchy.descendants i}, l j.val = q j
  · simp only [h, implies_true, if_true, Bool.false_eq_true, if_false]
    ring
  · simp only [Subtype.forall] at h
    simp [h]

theorem pmf_sum_toReal {α : Type} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h := PMF.tsum_coe p
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a), h]
  simp

theorem threshold_mem (I : Model n) (hI : I.Valid) (i : Fin n) :
    0 ≤ threshold I i ∧ threshold I i ≤ 1 := by
  obtain ⟨ha, hb⟩ := hI.2.2.2 i
  simp only [threshold]
  have hb' : 0 < I.receiverUtility i false false - I.receiverUtility i false true := by linarith
  have hab : 0 < I.receiverUtility i true true - I.receiverUtility i true false +
      (I.receiverUtility i false false - I.receiverUtility i false true) := by linarith
  refine ⟨div_nonneg hb'.le hab.le, (div_le_one hab).2 (by linarith)⟩

theorem theta_mem (I : Model n) (hI : I.Valid) {q : ℝ} (hq : q ∈ theta I) : 0 ≤ q ∧ q ≤ 1 := by
  simp only [theta, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hq
  rcases hq with rfl | rfl | ⟨i, rfl⟩
  · norm_num
  · norm_num
  · exact threshold_mem I hI i

theorem adopts_iff (I : Model n) (hI : I.Valid) (i : Fin n) (p : ℝ) :
    adopts I i p ↔ threshold I i ≤ p := by
  obtain ⟨ha, hb⟩ := hI.2.2.2 i
  have hab : 0 < I.receiverUtility i true true - I.receiverUtility i true false +
      (I.receiverUtility i false false - I.receiverUtility i false true) := by linarith
  simp only [adopts, threshold]
  rw [div_le_iff₀ hab]
  constructor <;> intro h <;> nlinarith

theorem zero_mem_theta (I : Model n) : (0 : ℝ) ∈ theta I := by simp [theta]

end LP

section SchemeToLP
variable {n : ℕ} {M : Type} (I : Model n) (σ : Scheme n M)

noncomputable def gridOf (x : ℝ) : Grid I :=
  if h : x ∈ theta I then ⟨x, h⟩ else ⟨0, zero_mem_theta I⟩

theorem gridOf_val {x : ℝ} (h : x ∈ theta I) : (gridOf I x).val = x := by
  simp [gridOf, h]

/-- The posterior vector of a signal profile, as a grid vector. -/
noncomputable def pv (s : Fin n → M) : GridVector I := fun i => gridOf I (posterior I σ i s)

/-- `X(w,l) = P^w(posterior vector = l)`. -/
noncomputable def Xa : Weights I := fun c => ((σ c.1).map (pv I σ) c.2).toReal

theorem pv_val (hg : GridSupported I σ) {w : Bool} {s : Fin n → M} (hs : σ w s ≠ 0) (i : Fin n) :
    (pv I σ s i).val = posterior I σ i s :=
  gridOf_val I (hg w s hs i)

theorem pv_det {i : Fin n} {s s' : Fin n → M} (h : observe I i s = observe I i s')
    (j : {j // j ∈ I.hierarchy.descendants i}) : pv I σ s j.val = pv I σ s' j.val := by
  have := post_det I σ j.val (obs_desc I j.2 h)
  simp only [pv, this]

theorem map_finset (w : Bool) (T : Finset (GridVector I)) :
    ∑ l ∈ T, (σ w).map (pv I σ) l = ∑' s, σ w s * (if pv I σ s ∈ T then 1 else 0) := by
  rw [← PMF.toOuterMeasure_apply_finset, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  congr 1
  funext s
  by_cases h : pv I σ s ∈ T <;> simp [h]

theorem map_integral (w : Bool) (g : GridVector I → ℝ≥0∞) :
    ∑' s, σ w s * g (pv I σ s) = ∑ l, (σ w).map (pv I σ) l * g l := by
  simp only [PMF.map_apply]
  simp only [← ENNReal.tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  congr 1
  funext s
  simp [ite_mul]

theorem Xa_nonneg (c : Columns I) : 0 ≤ Xa I σ c := ENNReal.toReal_nonneg

theorem Xa_row (w : Bool) : ∑ l, Xa I σ (w, l) = 1 := pmf_sum_toReal ((σ w).map (pv I σ))

theorem tsum_ind_le (w : Bool) (H : (Fin n → M) → ℝ≥0∞) (hH : ∀ s, H s ≤ 1) :
    ∑' s, σ w s * H s ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc ∑' s, σ w s * H s ≤ ∑' s, σ w s * 1 := ENNReal.tsum_le_tsum (fun s => by gcongr; exact hH s)
    _ = 1 := by simp

theorem Xa_bayes (hI : I.Valid) (hg : GridSupported I σ) (i : Fin n) (q : SubtreeVector I i) :
    ∑ l ∈ S I i q, ((1 - (q (selfNode I i)).val) * I.prior * Xa I σ (true, l) -
        (q (selfNode I i)).val * (1 - I.prior) * Xa I σ (false, l)) = 0 := by
  have hμ0 := hI.2.1
  have hμ1 := hI.2.2.1
  set qi := (q (selfNode I i)).val with hqi
  have hq0 : 0 ≤ qi := (theta_mem I hI (q (selfNode I i)).2).1
  set H : (Fin n → M) → ℝ≥0∞ := fun s => if pv I σ s ∈ S I i q then 1 else 0 with hH
  have hH1 : ∀ s, H s ≤ 1 := fun s => by simp only [hH]; split_ifs <;> simp
  have hsum : ∀ w, ∑ l ∈ S I i q, Xa I σ (w, l) = (∑' s, σ w s * H s).toReal := by
    intro w
    simp only [Xa]
    rw [← ENNReal.toReal_sum (fun l _ => PMF.apply_ne_top _ _), map_finset]
  have hdet : ∀ s s', observe I i s = observe I i s' → H s = H s' := by
    intro s s' h
    simp only [hH, mem_S, pv_det I σ h]
  have htow := tower' I σ hμ0 hμ1 i H hdet
  have hcongr : Ex I.prior σ (fun _ s => ENNReal.ofReal (posterior I σ i s) * H s) =
      Ex I.prior σ (fun _ s => ENNReal.ofReal qi * H s) := by
    apply Ex_congr
    intro w s hs
    by_cases hm : pv I σ s ∈ S I i q
    · have := (mem_S I i q _).1 hm (selfNode I i)
      rw [← pv_val I σ hg hs i]
      simp only [selfNode] at this
      rw [this]
      rfl
    · simp [hH, hm]
  rw [hcongr, Ex_mul] at htow
  unfold Ex at htow
  have ht := tsum_ind_le σ true H hH1
  have hf := tsum_ind_le σ false H hH1
  have hr := congrArg ENNReal.toReal htow
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hμ0.le,
    ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (by linarith)] at hr
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum true, hsum false]
  linear_combination hr

theorem Xa_feasible (hI : I.Valid) (hg : GridSupported I σ) : LP1Feasible I (Xa I σ) := by
  unfold LP1Feasible
  rw [pf_iff]
  refine ⟨fun r => ?_, Xa_nonneg I σ⟩
  rcases r with w | ⟨i, q⟩
  · rw [row_inl, Xa_row]; rfl
  · rw [row_inr, Xa_bayes I σ hI hg]; rfl

theorem stateValue_eq (hI : I.Valid) (hg : GridSupported I σ) (u : SenderUtility n) (w : Bool) :
    stateValue I u σ w = ∑ l, Xa I σ (w, l) * (u (gridAdopters I l) : ℝ) := by
  unfold stateValue
  have h1 : ∑' s, σ w s * (u (adopters I σ s) : ℝ≥0∞) =
      ∑' s, σ w s * (fun l => (u (gridAdopters I l) : ℝ≥0∞)) (pv I σ s) := by
    congr 1
    funext s
    by_cases hs : σ w s = 0
    · simp [hs]
    · have : adopters I σ s = gridAdopters I (pv I σ s) := by
        ext i
        simp [adopters, gridAdopters, adopts_iff I hI, pv_val I σ hg hs i]
      rw [this]
  rw [h1, map_integral I σ w (fun l => (u (gridAdopters I l) : ℝ≥0∞)), ENNReal.toReal_sum (fun l _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    ENNReal.coe_ne_top)]
  apply Finset.sum_congr rfl
  intro l _
  rw [ENNReal.toReal_mul]
  rfl

theorem objective_eq (hI : I.Valid) (hg : GridSupported I σ) (u : SenderUtility n) :
    objective I u (Xa I σ) = value I u σ := by
  unfold value objective
  rw [stateValue_eq I σ hI hg, stateValue_eq I σ hI hg, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

end SchemeToLP

section LPToScheme
variable {n : ℕ} (I : Model n) (X : Weights I)

theorem sum_ofReal (hX : LP1Feasible I X) (w : Bool) : ∑ l, ENNReal.ofReal (X (w, l)) = 1 := by
  unfold LP1Feasible at hX
  rw [pf_iff] at hX
  have hrow := hX.1 (Sum.inl w)
  rw [row_inl] at hrow
  rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => hX.2 _)]
  rw [hrow]
  simp [rhs1]

/-- The scheme sending the grid vector drawn from `X(w,·)`. -/
noncomputable def σb (hX : LP1Feasible I X) : Scheme n (Grid I) := fun w =>
  PMF.ofFintype (fun l => ENNReal.ofReal (X (w, l))) (sum_ofReal I X hX w)

theorem σb_apply (hX : LP1Feasible I X) (w : Bool) (l : GridVector I) :
    σb I X hX w l = ENNReal.ofReal (X (w, l)) := by
  simp [σb, PMF.ofFintype_apply]

theorem obs_b (hX : LP1Feasible I X) (w : Bool) (i : Fin n) (o : SubtreeVector I i) :
    (observationMass I (σb I X hX) w i o).toReal = ∑ s ∈ S I i o, X (w, s) := by
  unfold observationMass
  rw [tsum_fintype]
  have : ∀ s : GridVector I, (if observe I i s = o then σb I X hX w s else 0) =
      if s ∈ S I i o then ENNReal.ofReal (X (w, s)) else 0 := by
    intro s
    have hiff : observe I i s = o ↔ s ∈ S I i o := by
      rw [mem_S, funext_iff]
      rfl
    by_cases h : s ∈ S I i o
    · rw [if_pos (hiff.2 h), if_pos h, σb_apply]
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
  rw [Finset.sum_congr rfl (fun s _ => this s), Finset.sum_ite_mem, Finset.univ_inter,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  unfold LP1Feasible at hX
  rw [pf_iff] at hX
  apply Finset.sum_congr rfl
  intro s _
  exact ENNReal.toReal_ofReal (hX.2 _)

theorem post_b (hI : I.Valid) (hX : LP1Feasible I X) {w : Bool} {l : GridVector I}
    (hl : σb I X hX w l ≠ 0) (i : Fin n) :
    posterior I (σb I X hX) i l = (l i).val := by
  have hμ0 := hI.2.1
  have hμ1 := hI.2.2.1
  have hX' := hX
  unfold LP1Feasible at hX'
  rw [pf_iff] at hX'
  have hrow := hX'.1 (Sum.inr ⟨i, observe I i l⟩)
  rw [row_inr] at hrow
  simp only [rhs1, Sum.elim_inr] at hrow
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hrow
  have hq : (observe I i l (selfNode I i)).val = (l i).val := rfl
  rw [hq] at hrow
  simp only [posterior]
  rw [obs_b, obs_b]
  set a1 := ∑ s ∈ S I i (observe I i l), X (true, s)
  set a0 := ∑ s ∈ S I i (observe I i l), X (false, s)
  have hlS : l ∈ S I i (observe I i l) := by rw [mem_S]; intro j; rfl
  have h1 : X (true, l) ≤ a1 := Finset.single_le_sum (f := fun s => X (true, s))
    (fun s _ => hX'.2 _) hlS
  have h0 : X (false, l) ≤ a0 := Finset.single_le_sum (f := fun s => X (false, s))
    (fun s _ => hX'.2 _) hlS
  have hpos : 0 < X (w, l) := by
    rw [σb_apply] at hl
    by_contra hc
    exact hl (ENNReal.ofReal_eq_zero.2 (not_lt.1 hc))
  have hD : 0 < I.prior * a1 + (1 - I.prior) * a0 := by
    have t1 := hX'.2 (true, l)
    have t0 := hX'.2 (false, l)
    cases w
    · have : 0 < (1 - I.prior) * X (false, l) := mul_pos (by linarith) hpos
      nlinarith
    · have : 0 < I.prior * X (true, l) := mul_pos hμ0 hpos
      nlinarith
  rw [div_eq_iff hD.ne']
  linear_combination hrow

theorem value_b (hI : I.Valid) (hX : LP1Feasible I X) (u : SenderUtility n) :
    value I u (σb I X hX) = objective I u X := by
  have hX' := hX
  unfold LP1Feasible at hX'
  rw [pf_iff] at hX'
  have hsv : ∀ w, stateValue I u (σb I X hX) w = ∑ l, X (w, l) * (u (gridAdopters I l) : ℝ) := by
    intro w
    unfold stateValue
    rw [tsum_fintype, ENNReal.toReal_sum (fun l _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      ENNReal.coe_ne_top)]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : σb I X hX w l = 0
    · have hx : X (w, l) = 0 := by
        rw [σb_apply, ENNReal.ofReal_eq_zero] at hl
        exact le_antisymm hl (hX'.2 _)
      rw [hl, hx]
      simp
    · have : adopters I (σb I X hX) l = gridAdopters I l := by
        ext i
        simp [adopters, gridAdopters, adopts_iff I hI, post_b I X hI hX hl i]
      rw [this, ENNReal.toReal_mul, σb_apply, ENNReal.toReal_ofReal (hX'.2 _)]
      rfl
  unfold value objective
  rw [hsv, hsv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

end LPToScheme

section Compact
variable {n : ℕ} (I : Model n)

theorem feasible_le_one (X : Weights I) (hX : LP1Feasible I X) (c : Columns I) : X c ≤ 1 := by
  unfold LP1Feasible at hX
  rw [pf_iff] at hX
  have hrow := hX.1 (Sum.inl c.1)
  rw [row_inl] at hrow
  simp only [rhs1, Sum.elim_inl] at hrow
  rw [← hrow]
  exact Finset.single_le_sum (f := fun l => X (c.1, l)) (fun l _ => hX.2 _) (Finset.mem_univ c.2)

theorem feasible_compact : IsCompact {X : Weights I | LP1Feasible I X} := by
  have hset : {X : Weights I | LP1Feasible I X} =
      ⋂ r, {X : Weights I | equalityRhs (rhs1 I) r ≤ (equalityMatrix (matrix1 I) *ᵥ X) r} := by
    ext X
    simp [LP1Feasible, ModernConvex.LPDuality.PrimalFeasible, Pi.le_def]
  have hcont : Continuous fun X : Weights I => equalityMatrix (matrix1 I) *ᵥ X :=
    Continuous.matrix_mulVec continuous_const continuous_id
  have hclosed : IsClosed {X : Weights I | LP1Feasible I X} := by
    rw [hset]
    exact isClosed_iInter fun r => isClosed_le continuous_const ((continuous_apply r).comp hcont)
  refine (isCompact_Icc (a := (0 : Weights I)) (b := 1)).of_isClosed_subset hclosed ?_
  intro X hX
  have hX' := hX
  simp only [Set.mem_ofPred_eq] at hX'
  have hnn := ((pf_iff _ _ _).1 hX').2
  exact ⟨fun c => hnn c, fun c => feasible_le_one I X hX' c⟩

theorem objective_continuous (u : SenderUtility n) : Continuous (objective I u) := by
  unfold objective
  fun_prop

end Compact

noncomputable def trivialScheme (n : ℕ) : Scheme n Unit := fun _ => PMF.pure (fun _ => ())

end ForestPersuasion.L5Aux

open ForestPersuasion.Symmetric ForestPersuasion.L5Aux in
theorem solution {n : ℕ} (I : Model n) (hI : I.Valid)
    (u : SenderUtility n) (hu : MonotoneUtility u) :
    (attainableValues I u).Nonempty ∧ BddAbove (attainableValues I u) ∧
    (∃ X : Weights I, LP1Feasible I X) ∧
    BddAbove (lpValues I u (LP1Feasible I)) ∧
    IsGreatest (lpValues I u (LP1Feasible I)) (Vstar I u) := by
  have hne : {X : Weights I | LP1Feasible I X}.Nonempty := by
    obtain ⟨M', σ', hg, -⟩ := lemma_2 I hI u hu (trivialScheme n)
    exact ⟨Xa I σ', Xa_feasible I σ' hI hg⟩
  obtain ⟨Xs, hXs, hmax⟩ := (feasible_compact I).exists_isMaxOn hne
    (objective_continuous I u).continuousOn
  set V := objective I u Xs with hV
  have hupper : ∀ {M : Type} (σ : Scheme n M), value I u σ ≤ V := by
    intro M σ
    obtain ⟨M', σ', hg, hle⟩ := lemma_2 I hI u hu σ
    rw [← objective_eq I σ' hI hg u] at hle
    exact hle.trans (hmax (Xa_feasible I σ' hI hg))
  have hgreat : IsGreatest (attainableValues I u) V := by
    refine ⟨⟨Grid I, σb I Xs hXs, value_b I Xs hI hXs u⟩, ?_⟩
    rintro v ⟨M, σ, rfl⟩
    exact hupper σ
  have hVs : Vstar I u = V := hgreat.csSup_eq
  have hlp : ∀ v ∈ lpValues I u (LP1Feasible I), v ≤ V := by
    rintro v ⟨X, hX, rfl⟩
    exact hmax hX
  refine ⟨⟨V, hgreat.1⟩, ⟨V, hgreat.2⟩, ⟨Xs, hXs⟩, ⟨V, hlp⟩, ?_⟩
  rw [hVs]
  exact ⟨⟨Xs, hXs, rfl⟩, hlp⟩
