-- Prove2me | solution 1 for BramsonQueueing.FIFOKelly.emptying_time_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:29:27.544368+00:00
-- url     : https://prove2.me/submissions/a18d4bf4-6204-4c18-917e-d8e69a819011

import Definitions.hex_27.hex_13.Def_BramsonQueueing_FIFOKelly_Fluid

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal
open BramsonQueueing.FIFOKelly

namespace BQ4_ET

variable {K J : ℕ}

lemma powP_nonneg (p : Parameters K J) (n : ℕ) (i j : Fin K) : 0 ≤ (p.data.P ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih _ _) (p.data.P_nonneg _ _)

noncomputable def tot (p : Parameters K J) (n : ℕ) : ℝ := ∑ i, ∑ j, (p.data.P ^ n) i j

lemma tot_nonneg (p : Parameters K J) (n : ℕ) : 0 ≤ tot p n :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => powP_nonneg p n i j

lemma row_le_tot (p : Parameters K J) (n : ℕ) (i : Fin K) :
    ∑ j, (p.data.P ^ n) i j ≤ tot p n := by
  unfold tot
  exact Finset.single_le_sum (f := fun i' => ∑ j, (p.data.P ^ n) i' j)
    (fun i' _ => Finset.sum_nonneg fun j _ => powP_nonneg p n i' j) (Finset.mem_univ i)

lemma entry_le_tot (p : Parameters K J) (n : ℕ) (i j : Fin K) :
    (p.data.P ^ n) i j ≤ tot p n :=
  le_trans (Finset.single_le_sum (fun j' _ => powP_nonneg p n i j') (Finset.mem_univ j))
    (row_le_tot p n i)

lemma tot_mul (p : Parameters K J) (n m : ℕ) : tot p (n + m) ≤ tot p n * tot p m := by
  unfold tot
  have h : ∀ i j, (p.data.P ^ (n + m)) i j = ∑ l, (p.data.P ^ n) i l * (p.data.P ^ m) l j := by
    intro i j; rw [pow_add, Matrix.mul_apply]
  simp_rw [h]
  calc ∑ i, ∑ j, ∑ l, (p.data.P ^ n) i l * (p.data.P ^ m) l j
      = ∑ i, ∑ l, (p.data.P ^ n) i l * ∑ j, (p.data.P ^ m) l j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i, ∑ l, (p.data.P ^ n) i l * tot p m := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
        exact mul_le_mul_of_nonneg_left (row_le_tot p m l) (powP_nonneg p n i l)
    _ = (∑ i, ∑ l, (p.data.P ^ n) i l) * tot p m := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm

lemma tot_tendsto (p : Parameters K J) : Tendsto (tot p) atTop (nhds 0) := by
  have h : Tendsto (fun n => ∑ i, ∑ j, (p.data.P ^ n) i j) atTop
      (nhds (∑ i : Fin K, ∑ j : Fin K, (0 : ℝ))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => p.data.P_transient i j
  have e : tot p = fun n => ∑ i, ∑ j, (p.data.P ^ n) i j := rfl
  rw [e]; simpa using h

lemma tot_summable (p : Parameters K J) : Summable (tot p) := by
  obtain ⟨N, hN⟩ := (eventually_atTop.1 ((tot_tendsto p).eventually (gt_mem_nhds
    (show (0:ℝ) < 1/2 by norm_num)))) 
  set N' := N + 1 with hN'
  have hN1 : tot p N' ≤ 1/2 := le_of_lt (hN N' (by omega))
  have hpow : ∀ a r, tot p (a * N' + r) ≤ (1/2) ^ a * tot p r := by
    intro a r
    induction a with
    | zero => simp
    | succ a ih =>
      have : (a + 1) * N' + r = N' + (a * N' + r) := by ring
      rw [this]
      calc tot p (N' + (a * N' + r)) ≤ tot p N' * tot p (a * N' + r) := tot_mul p _ _
        _ ≤ (1/2) * ((1/2) ^ a * tot p r) :=
            mul_le_mul hN1 ih (tot_nonneg _ _) (by norm_num)
        _ = (1/2) ^ (a + 1) * tot p r := by ring
  set S := ∑ r ∈ Finset.range N', tot p r
  have hblock : ∀ q, ∑ n ∈ Finset.range (q * N'), tot p n ≤
      ∑ a ∈ Finset.range q, (1/2 : ℝ) ^ a * S := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ (fun a => (1/2:ℝ)^a * S) q,
        show (q + 1) * N' = q * N' + N' by ring, Finset.sum_range_add]
      refine add_le_add ih ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => by
        have := hpow q r
        rwa [show q * N' + r = q * N' + r from rfl] at this
  refine summable_of_sum_range_le (c := 2 * S) (tot_nonneg p) fun n => ?_
  have hS : 0 ≤ S := Finset.sum_nonneg fun r _ => tot_nonneg p r
  calc ∑ i ∈ Finset.range n, tot p i ≤ ∑ i ∈ Finset.range (n * N'), tot p i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_mono (by nlinarith)
        · intro i _ _; exact tot_nonneg p i
    _ ≤ ∑ a ∈ Finset.range n, (1/2 : ℝ) ^ a * S := hblock n
    _ = (∑ a ∈ Finset.range n, (1/2 : ℝ) ^ a) * S := by rw [Finset.sum_mul]
    _ ≤ 2 * S := mul_le_mul_of_nonneg_right (sum_geometric_two_le n) hS

lemma entry_summable (p : Parameters K J) (i j : Fin K) :
    Summable (fun n => (p.data.P ^ n) i j) :=
  Summable.of_nonneg_of_le (fun n => powP_nonneg p n i j) (fun n => entry_le_tot p n i j)
    (tot_summable p)

noncomputable def G (p : Parameters K J) (k l : Fin K) : ℝ := ∑' n, (p.data.P ^ n) k l

lemma G_nonneg (p : Parameters K J) (k l : Fin K) : 0 ≤ G p k l :=
  tsum_nonneg fun n => powP_nonneg p n k l

lemma G_rec (p : Parameters K J) (k l : Fin K) :
    G p k l = (if k = l then 1 else 0) + ∑ i, p.data.P k i * G p i l := by
  unfold G
  rw [(entry_summable p k l).tsum_eq_zero_add, pow_zero, Matrix.one_apply]
  congr 1
  · have h : ∀ n, (p.data.P ^ (n + 1)) k l = ∑ i, p.data.P k i * (p.data.P ^ n) i l := by
      intro n; rw [pow_succ', Matrix.mul_apply]
    simp_rw [h]
    rw [Summable.tsum_finsetSum (fun i _ => (entry_summable p i l).mul_left _)]
    exact Finset.sum_congr rfl fun i _ => tsum_mul_left

lemma fundamental_eq (p : Parameters K J) (k l : Fin K) : fundamental p k l = G p l k := by
  unfold fundamental G
  congr 1; ext n
  rw [← Matrix.transpose_pow, Matrix.transpose_apply]

noncomputable def mj (p : Parameters K J) (j : Fin J) (l : Fin K) : ℝ :=
  if p.data.p l = j then p.data.m l else 0

noncomputable def w (p : Parameters K J) (j : Fin J) (l : Fin K) : ℝ :=
  ∑ i, G p l i * mj p j i

lemma mj_nonneg (p : Parameters K J) (j : Fin J) (l : Fin K) : 0 ≤ mj p j l := by
  unfold mj; split_ifs
  · exact le_of_lt (p.data.m_pos l)
  · exact le_refl 0

lemma w_nonneg (p : Parameters K J) (j : Fin J) (l : Fin K) : 0 ≤ w p j l :=
  Finset.sum_nonneg fun i _ => mul_nonneg (G_nonneg p l i) (mj_nonneg p j i)

lemma key1 (p : Parameters K J) (j : Fin J) (l : Fin K) :
    w p j l - ∑ k, p.data.P l k * w p j k = mj p j l := by
  have h : w p j l = mj p j l + ∑ k, p.data.P l k * w p j k := by
    unfold w
    simp_rw [G_rec p l]
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  linarith

lemma key2 (p : Parameters K J) (j : Fin J) :
    ∑ l, p.data.lam l * w p j l = load p j := by
  unfold load arrivalRate w
  simp_rw [fundamental_eq]
  have : ∀ k, (if p.data.p k = j then p.data.m k * ∑ l, G p l k * p.data.lam l else 0)
      = mj p j k * ∑ l, G p l k * p.data.lam l := by
    intro k; unfold mj; split_ifs <;> simp
  simp_rw [this, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

lemma V_identity (p : Parameters K J) (X : SixPaths K J) (hX : BasicFluid p X)
    (j : Fin J) (t : ℝ) (ht : 0 ≤ t) :
    ∑ l, w p j l * X.Z t l = ∑ l, w p j l * X.Z 0 l + (load p j - 1) * t + X.Y t j := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hAeq, hZeq, -, hTY, -, hTD⟩ := hX
  have hZ : ∀ l, X.Z t l = X.Z 0 l + (p.data.lam l * t + ∑ k, p.data.P k l * X.D t k)
      - X.D t l := by
    intro l; rw [hZeq t ht l, hAeq t ht l]
  simp_rw [hZ]
  have e1 : ∑ l, w p j l * (X.Z 0 l + (p.data.lam l * t + ∑ k, p.data.P k l * X.D t k)
      - X.D t l) = ∑ l, w p j l * X.Z 0 l + t * ∑ l, p.data.lam l * w p j l
        + ∑ k, X.D t k * (∑ l, p.data.P k l * w p j l - w p j k) := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.mul_sum]
    have : ∑ l, ∑ k, w p j l * (p.data.P k l * X.D t k) =
        ∑ k, ∑ l, X.D t k * (p.data.P k l * w p j l) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [this]
    have h2 : ∑ l, w p j l * (p.data.lam l * t) = ∑ l, t * (p.data.lam l * w p j l) :=
      Finset.sum_congr rfl fun l _ => by ring
    have h3 : ∑ l, w p j l * X.D t l = ∑ k, X.D t k * w p j k :=
      Finset.sum_congr rfl fun l _ => by ring
    rw [h2, h3]; ring
  rw [e1, key2]
  have e2 : ∑ k, X.D t k * (∑ l, p.data.P k l * w p j l - w p j k) =
      -(∑ k, if p.data.p k = j then X.T t k else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := key1 p j k
    have hk : ∑ l, p.data.P k l * w p j l - w p j k = - mj p j k := by linarith
    rw [hk, hTD t ht k]; unfold mj; split_ifs <;> ring
  rw [e2]
  have := hTY t ht j
  linarith

end BQ4_ET

open BQ4_ET in
theorem solution {K J : ℕ} (p : Parameters K J)
    (hs : Subcritical p) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ X, BasicFluid p X → ∀ t, 0 ≤ t → ∀ j,
      emptyingTime X j t ≤ ENNReal.ofReal (c₂ * maximumWorkload X t) := by
  set Wt : ℝ := ∑ j, ∑ l, w p j l with hWt
  set M1 : ℝ := ∑ l, 1 / p.data.m l with hM1
  set Ds : ℝ := ∑ j, 1 / (1 - load p j) with hDs
  have hWt0 : 0 ≤ Wt := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => w_nonneg p j l
  have hM10 : 0 ≤ M1 := Finset.sum_nonneg fun l _ => le_of_lt (by have := p.data.m_pos l; positivity)
  have hDs0 : 0 ≤ Ds := Finset.sum_nonneg fun j _ =>
    le_of_lt (by have := hs j; have : 0 < 1 - load p j := by linarith
                 positivity)
  refine ⟨Wt * M1 * Ds + 1, by positivity, ?_⟩
  intro X hX t ht j
  have hX' := hX
  obtain ⟨-, -, -, hWn, -, hZn, -, -, -, hYinc, -, -, -, -, hAeq, hZeq, hWeq, hTY, hNI, hTD⟩ := hX'
  set WM := maximumWorkload X t with hWM

  have hWform : ∀ s, 0 ≤ s → ∀ j', X.W s j' = ∑ k, if p.data.p k = j' then
      p.data.m k * X.Z s k else 0 := by
    intro s hs' j'
    rw [hWeq s hs' j']
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [hTD s hs' k, hZeq s hs' k]; ring
    · rfl
  have hWle : ∀ j', X.W t j' ≤ WM := by
    intro j'
    exact le_trans (le_ciSup (Finite.bddAbove_range _) j') (le_max_right _ _)
  have hZle : ∀ l, X.Z t l ≤ WM * (1 / p.data.m l) := by
    intro l
    have hm := p.data.m_pos l
    have h1 : p.data.m l * X.Z t l ≤ X.W t (p.data.p l) := by
      rw [hWform t ht]
      have := Finset.single_le_sum (f := fun k => if p.data.p k = p.data.p l then
        p.data.m k * X.Z t k else 0) (fun k _ => by
          split_ifs
          · exact mul_nonneg (le_of_lt (p.data.m_pos k)) (hZn t ht k)
          · exact le_refl 0) (Finset.mem_univ l)
      simpa using this
    have h2 := le_trans h1 (hWle _)
    rw [mul_one_div, le_div_iff₀ hm]; linarith
  have hWM0 : 0 ≤ WM := le_max_left _ _
  set V : ℝ → ℝ := fun s => ∑ l, w p j l * X.Z s l with hV
  have hVle : V t ≤ Wt * M1 * WM := by
    have hwl : ∀ l, w p j l ≤ Wt := by
      intro l
      exact le_trans (Finset.single_le_sum (fun l' _ => w_nonneg p j l') (Finset.mem_univ l))
        (Finset.single_le_sum (f := fun j' => ∑ l, w p j' l)
          (fun j' _ => Finset.sum_nonneg fun l _ => w_nonneg p j' l) (Finset.mem_univ j))
    calc V t = ∑ l, w p j l * X.Z t l := rfl
      _ ≤ ∑ l, Wt * (WM * (1 / p.data.m l)) := Finset.sum_le_sum fun l _ =>
          mul_le_mul (hwl l) (hZle l) (hZn t ht l) hWt0
      _ = Wt * M1 * WM := by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hρ : load p j < 1 := hs j
  have hδ : 0 < 1 - load p j := by linarith
  set B : ℝ := V t / (1 - load p j) with hB
  have hB0 : 0 ≤ B := div_nonneg (Finset.sum_nonneg fun l _ =>
    mul_nonneg (w_nonneg p j l) (hZn t ht l)) (le_of_lt hδ)
  have hBle : B ≤ (Wt * M1 * Ds + 1) * WM := by
    have h1 : 1 / (1 - load p j) ≤ Ds :=
      Finset.single_le_sum (f := fun j' => 1 / (1 - load p j'))
        (fun j' _ => le_of_lt (by have := hs j'; have : 0 < 1 - load p j' := by linarith
                                  positivity)) (Finset.mem_univ j)
    have hV0 : 0 ≤ V t := Finset.sum_nonneg fun l _ => mul_nonneg (w_nonneg p j l) (hZn t ht l)
    calc B = V t * (1 / (1 - load p j)) := by rw [hB]; ring
      _ ≤ (Wt * M1 * WM) * Ds := mul_le_mul hVle h1 (by positivity) (by positivity)
      _ ≤ (Wt * M1 * Ds + 1) * WM := by nlinarith

  have hzero : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 ≤ r ∧ r ≤ B + ε ∧ X.W (t + r) j = 0 := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    set R := B + ε
    have hR0 : 0 ≤ R := by linarith
    have hYeq : X.Y (t + R) j = X.Y t j := by
      have hle : X.Y t j ≤ X.Y (t + R) j :=
        hYinc j (show t ∈ Ici (0:ℝ) from ht) (show t + R ∈ Ici (0:ℝ) by
          simp only [mem_Ici]; linarith) (by linarith)
      rcases lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨s, hs', hW0⟩ := hNI j t (t + R) ht (by linarith) hlt
        exact absurd hW0 (hcon (s - t) (by linarith [hs'.1]) (by linarith [hs'.2])
          |> fun h => by simpa using h)
      · exact heq.symm
    have hId1 := V_identity p X hX j t ht
    have hId2 := V_identity p X hX j (t + R) (by linarith)
    have hVR : 0 ≤ V (t + R) := Finset.sum_nonneg fun l _ =>
      mul_nonneg (w_nonneg p j l) (hZn _ (by linarith) l)
    have : (1 - load p j) * R ≤ V t := by
      simp only [hV] at hVR ⊢
      nlinarith
    have : R ≤ B := by
      rw [hB, le_div_iff₀ hδ]; linarith
    linarith
  apply le_trans _ (ENNReal.ofReal_le_ofReal (hBle))
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨r, hr0, hrB, hW⟩ := hzero ε (by exact_mod_cast hε)
  have h1 : emptyingTime X j t ≤ ((Real.toNNReal r : ℝ≥0) : ℝ≥0∞) := by
    unfold emptyingTime
    exact iInf_le_of_le (Real.toNNReal r)
      (iInf_le_of_le (by rwa [Real.coe_toNNReal r hr0]) le_rfl)
  refine le_trans h1 ?_
  show ENNReal.ofReal r ≤ _
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hB0 ε.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hrB
