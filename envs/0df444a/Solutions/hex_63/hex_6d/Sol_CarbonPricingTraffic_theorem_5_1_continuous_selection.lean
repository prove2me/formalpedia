-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_1_continuous_selection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:10:31.716487+00:00
-- url     : https://prove2.me/submissions/07c16b14-d924-4a67-950a-643facd1986b

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_9b.hex_21.Def_CarbonPricingTraffic_SegmentQP
import Theorems.hex_a9.hex_b7.Thm_CarbonPricingTraffic_equilibrium_loads_curve
import Theorems.hex_41.hex_91.Thm_CarbonPricingTraffic_lemma_5_2_qp_solvable

namespace CarbonPricingTraffic.Sel

open PANetwork

variable {N : PANetwork}

theorem list_sum_eq_ite (l : List (Fin N.nE)) (hl : l.Nodup) (c : Fin N.nE → ℝ) :
    (l.map c).sum = ∑ e, if e ∈ l then c e else 0 := by
  classical
  rw [← List.sum_toFinset c hl, ← Finset.sum_filter]
  congr 1; ext e; simp

theorem pricedCost_eq (hN : N.WellFormed) (t : ℝ) (x : N.PFlow) (ip : (N.toInst hN).Path) :
    Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x ip =
      (ip.2.1.map fun e => N.edgeCost e t (N.load x e)).sum := by
  simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton,
    PANetwork.tau, PANetwork.pathExt, PANetwork.edgeCost]
  rw [List.sum_map_add, List.sum_map_mul_right, mul_comm]

theorem path_edge_swap (w : Fin N.nE → ℝ) (y : N.PFlow) :
    ∑ ip : (Σ i : Fin N.nI, N.SPath i), (ip.2.1.map w).sum * y ip = ∑ e, w e * N.load y e := by
  classical
  simp only [PANetwork.load, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ip _ => ?_
  rw [list_sum_eq_ite _ ip.2.2.1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- A feasible flow with the edge loads of an equilibrium is an equilibrium. -/
theorem wardrop_of_loads (hN : N.WellFormed) (t : ℝ) {y y' : N.PFlow} (hy : y ∈ N.WEq hN t)
    (hy' : y' ∈ (N.toInst hN).feasible) (hl : ∀ e, N.load y' e = N.load y e) :
    y' ∈ N.WEq hN t := by
  classical
  set c : Fin N.nE → ℝ := fun e => N.edgeCost e t (N.load y e) with hc
  have hc' : (fun e => N.edgeCost e t (N.load y' e)) = c := funext fun e => by simp [c, hl e]
  simp only [PANetwork.WEq, Inst.WE1, Inst.WE, Set.mem_setOf_eq, Inst.IsWardrop] at hy ⊢
  obtain ⟨hyf, hw⟩ := hy
  obtain ⟨hy0, hyd⟩ : (∀ ip, 0 ≤ y ip) ∧ ∀ i', ∑ p' : N.SPath i', y ⟨i', p'⟩ = N.dem i' := hyf
  obtain ⟨hy0', hyd'⟩ : (∀ ip, 0 ≤ y' ip) ∧ ∀ i', ∑ p' : N.SPath i', y' ⟨i', p'⟩ = N.dem i' := hy'
  set C : (Σ i : Fin N.nI, N.SPath i) → ℝ := fun ip => (ip.2.1.map c).sum with hC
  have hw' : ∀ (i : Fin N.nI) (p q : N.SPath i), 0 < y ⟨i, p⟩ → C ⟨i, p⟩ ≤ C ⟨i, q⟩ := by
    intro i p q hp
    have := hw i p q hp
    rwa [pricedCost_eq, pricedCost_eq] at this
  have hne : ∀ i, (Finset.univ : Finset (N.SPath i)).Nonempty := fun i => by
    haveI := hN.2.1 i; exact Finset.univ_nonempty
  set m : Fin N.nI → ℝ := fun i => Finset.univ.inf' (hne i) (fun p : N.SPath i => C ⟨i, p⟩)
  have hm : ∀ i (p : N.SPath i), m i ≤ C ⟨i, p⟩ := fun i p => Finset.inf'_le _ (Finset.mem_univ p)
  have hsy : ∀ i, ∑ p : N.SPath i, C ⟨i, p⟩ * y ⟨i, p⟩ = m i * N.dem i := by
    intro i
    rw [← hyd i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases (hy0 ⟨i, p⟩).lt_or_eq with hp | hp
    · congr 1
      exact le_antisymm (Finset.le_inf' _ _ fun q _ => hw' i p q hp) (hm i p)
    · rw [← hp]; ring
  have hge : ∀ i, m i * N.dem i ≤ ∑ p : N.SPath i, C ⟨i, p⟩ * y' ⟨i, p⟩ := by
    intro i
    rw [← hyd' i, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hm i p) (hy0' _)
  have htot : ∑ ip, C ip * y' ip = ∑ ip, C ip * y ip := by
    simp only [C]
    rw [path_edge_swap, path_edge_swap]
    simp [hl]
  have hzero : ∑ i, (∑ p : N.SPath i, C ⟨i, p⟩ * y' ⟨i, p⟩ - m i * N.dem i) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 := htot
    rw [Fintype.sum_sigma, Fintype.sum_sigma] at h1
    rw [h1]
    simp only [hsy]
    ring
  have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hge i))).1 hzero
  refine ⟨⟨hy0', hyd'⟩, fun i p q hp => ?_⟩
  rw [pricedCost_eq, pricedCost_eq, hc']
  show C ⟨i, p⟩ ≤ C ⟨i, q⟩
  have hi := heach i (Finset.mem_univ i)
  have hz : ∑ p : N.SPath i, (C ⟨i, p⟩ - m i) * y' ⟨i, p⟩ = 0 := by
    have : ∑ p : N.SPath i, (C ⟨i, p⟩ - m i) * y' ⟨i, p⟩ =
        ∑ p : N.SPath i, C ⟨i, p⟩ * y' ⟨i, p⟩ - m i * N.dem i := by
      rw [← hyd' i, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [this]; linarith
  have hp0 := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ =>
    mul_nonneg (sub_nonneg.2 (hm i p)) (hy0' ⟨i, p⟩))).1 hz p (Finset.mem_univ p)
  have : C ⟨i, p⟩ - m i = 0 := by
    rcases mul_eq_zero.1 hp0 with h | h
    · exact h
    · exact absurd h hp.ne'
  linarith [hm i q]

theorem load_add (a b : N.PFlow) (e : Fin N.nE) : N.load (a + b) e = N.load a e + N.load b e := by
  simp only [PANetwork.load, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ip _ => ?_
  split_ifs <;> simp

theorem load_smul (r : ℝ) (a : N.PFlow) (e : Fin N.nE) : N.load (r • a) e = r * N.load a e := by
  simp only [PANetwork.load, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ip _ => ?_
  split_ifs <;> simp

theorem ceFlow_add (a b : N.PFlow) : N.ceFlow (a + b) = N.ceFlow a + N.ceFlow b := by
  funext ie
  simp only [PANetwork.ceFlow, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ip _ => ?_
  split_ifs <;> simp

theorem ceFlow_smul (r : ℝ) (a : N.PFlow) : N.ceFlow (r • a) = r • N.ceFlow a := by
  funext ie
  simp only [PANetwork.ceFlow, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ip _ => ?_
  split_ifs <;> simp

theorem load_le (hN : N.WellFormed) {y : N.PFlow} (hy : y ∈ (N.toInst hN).feasible)
    (e : Fin N.nE) : 0 ≤ N.load y e ∧ N.load y e ≤ ∑ i, N.dem i := by
  classical
  obtain ⟨hy0, hyd⟩ : (∀ ip, 0 ≤ y ip) ∧ ∀ i', ∑ p' : N.SPath i', y ⟨i', p'⟩ = N.dem i' := hy
  refine ⟨Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hy0 ip, le_rfl], ?_⟩
  calc N.load y e ≤ ∑ ip : (Σ i : Fin N.nI, N.SPath i), y ip :=
        Finset.sum_le_sum fun ip _ => by split_ifs; exacts [le_rfl, hy0 ip]
    _ = ∑ i, N.dem i := by rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun i _ => hyd i

/-- An affine function bounded on a ray is constant there. -/
theorem slope_zero {a b T M : ℝ} (h : ∀ s, T ≤ s → 0 ≤ a + s * b ∧ a + s * b ≤ M) : b = 0 := by
  by_contra hb
  have hM : ∀ R, 0 ≤ R → R * |b| ≤ M := by
    intro R hR
    obtain ⟨h1, h2⟩ := h T le_rfl
    obtain ⟨h3, h4⟩ := h (T + R) (by linarith)
    have : |(a + (T + R) * b) - (a + T * b)| ≤ M := by
      rw [abs_le]; constructor <;> linarith
    calc R * |b| = |(a + (T + R) * b) - (a + T * b)| := by
          rw [show (a + (T + R) * b) - (a + T * b) = R * b by ring, abs_mul, abs_of_nonneg hR]
      _ ≤ M := this
  have hpos : 0 < |b| := abs_pos.2 hb
  have hM0 : 0 ≤ M := by have := h T le_rfl; linarith
  have := hM ((M + 1) / |b|) (by positivity)
  rw [div_mul_cancel₀ _ hpos.ne'] at this
  linarith

end CarbonPricingTraffic.Sel

open CarbonPricingTraffic CarbonPricingTraffic.Sel in
theorem solution (N : PANetwork) (hN : N.WellFormed) :
    ∃ (x : ℝ → Fin N.nI × Fin N.nE → ℝ) (n : ℕ),
      (∀ s : ℝ, 0 ≤ s → ∃ y ∈ N.WEq hN s, N.ceFlow y = x s) ∧
      IsContPiecewiseAffine x n ∧
      (n : ℝ) ≤ 2 * 2 ^ (N.nI * N.nE) * ((N.K : ℝ) + 1) ^ N.nE := by
  classical
  have hex : ∀ s : ℝ, 0 ≤ s → ∃ y, y ∈ N.WEq hN s := fun s hs => by
    obtain ⟨z, -, -, hz⟩ := lemma_5_2_qp_solvable N hN s hs
    exact ⟨z.1, hz⟩
  choose! Y hY using hex
  set ℓ : ℝ → Fin N.nE → ℝ := fun s e => N.load (Y s) e with hℓdef
  have hℓ : ∀ s, 0 ≤ s → ∃ y ∈ N.WEq hN s, ∀ e, N.load y e = ℓ s e :=
    fun s hs => ⟨Y s, hY s hs, fun e => rfl⟩
  obtain ⟨n, ⟨-, t, ht0, htm, hseg, htail⟩, hn⟩ := equilibrium_loads_curve N hN ℓ hℓ
  -- knots indexed by ℕ
  set T : ℕ → ℝ := fun m => t ⟨min m n, Nat.lt_succ_of_le (min_le_right _ _)⟩ with hT
  have hTmono : Monotone T := fun a b hab =>
    htm.monotone (Fin.mk_le_mk.2 (min_le_min_right _ hab))
  have hTc : ∀ k : Fin n, T k = t k.castSucc := fun k => by
    simp only [T]; congr 1; ext; simp [Nat.min_eq_left k.isLt.le]
  have hTs : ∀ k : Fin n, T (k + 1) = t k.succ := fun k => by
    simp only [T]; congr 1; ext; simp [Nat.min_eq_left (Nat.succ_le_of_lt k.isLt)]
  have hTn : T n = t (Fin.last n) := by simp only [T]; congr 1; ext; simp
  have hTlt : ∀ m, m < n → T m < T (m + 1) := fun m hm => by
    have := hTc ⟨m, hm⟩; have := hTs ⟨m, hm⟩
    simp only at *
    rw [‹T m = _›, ‹T (m + 1) = _›]
    exact htm (Fin.castSucc_lt_succ)
  have hT0 : T 0 = 0 := by simp only [T]; rw [← ht0]; rfl
  have hT0' : ∀ m, 0 ≤ T m := fun m => hT0 ▸ hTmono (Nat.zero_le m)
  -- equilibria at the knots
  set W : ℕ → N.PFlow := fun m => Y (T m) with hW
  have hWeq : ∀ m, W m ∈ N.WEq hN (T m) := fun m => hY _ (hT0' m)
  set D : ℕ → N.PFlow := fun m => W (m + 1) - W m with hD
  set θ : ℕ → ℝ → ℝ := fun m s => max 0 (min 1 ((s - T m) / (T (m + 1) - T m))) with hθ
  set y : ℝ → N.PFlow := fun s => W 0 + ∑ m ∈ Finset.range n, θ m s • D m with hy
  -- values of the ramps on a segment
  have hθseg : ∀ j, j < n → ∀ s, T j ≤ s → s ≤ T (j + 1) → ∀ m, m < n →
      θ m s = if m < j then 1 else if m = j then (s - T j) / (T (j + 1) - T j) else 0 := by
    intro j hj s h1 h2 m hm
    have hΔ := hTlt m hm
    simp only [θ]
    split_ifs with h3 h4
    · have : T (m + 1) ≤ T j := hTmono h3
      have : 1 ≤ (s - T m) / (T (m + 1) - T m) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      rw [min_eq_left this, max_eq_right zero_le_one]
    · subst h4
      have h5 : 0 ≤ (s - T m) / (T (m + 1) - T m) := div_nonneg (by linarith) (by linarith)
      have h6 : (s - T m) / (T (m + 1) - T m) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      rw [min_eq_right h6, max_eq_right h5]
    · have : T (j + 1) ≤ T m := hTmono (by omega)
      have h5 : (s - T m) / (T (m + 1) - T m) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      rw [min_eq_right (h5.trans zero_le_one), max_eq_left h5]
  have htele : ∀ j, W 0 + ∑ m ∈ Finset.range j, D m = W j := by
    intro j
    simp only [D]
    rw [Finset.sum_range_sub (fun m => W m)]
    abel
  have hyseg : ∀ j, j < n → ∀ s, T j ≤ s → s ≤ T (j + 1) →
      y s = W j + ((s - T j) / (T (j + 1) - T j)) • D j := by
    intro j hj s h1 h2
    simp only [y]
    have : ∑ m ∈ Finset.range n, θ m s • D m =
        ∑ m ∈ Finset.range n, ((if m < j then D m else 0) +
          (if m = j then ((s - T j) / (T (j + 1) - T j)) • D m else 0)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hθseg j hj s h1 h2 m (Finset.mem_range.1 hm)]
      split_ifs with h3 h4 <;> first | omega | simp
    rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) j,
      if_pos (Finset.mem_range.2 hj), ← Finset.sum_filter,
      show (Finset.range n).filter (· < j) = Finset.range j by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      ← add_assoc, htele]
  have hytail : ∀ s, T n ≤ s → y s = W n := by
    intro s hs
    simp only [y]
    have : ∑ m ∈ Finset.range n, θ m s • D m = ∑ m ∈ Finset.range n, D m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      have hΔ := hTlt m hm'
      have : T (m + 1) ≤ T n := hTmono (by omega)
      have h1 : 1 ≤ (s - T m) / (T (m + 1) - T m) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      simp only [θ]; rw [min_eq_left h1, max_eq_right zero_le_one, one_smul]
    rw [this, htele]
  -- the selection
  refine ⟨fun s => N.ceFlow (y s), n, ?_, ⟨?_, t, ht0, htm, ?_, ?_⟩, hn⟩
  · -- equilibrium property
    intro s hs
    refine ⟨y s, ?_, rfl⟩
    set j := Nat.findGreatest (fun m => T m ≤ s) n with hj
    have hjs : T j ≤ s := Nat.findGreatest_spec (P := fun m => T m ≤ s) (Nat.zero_le n) (by rw [hT0]; exact hs)
    have hjn : j ≤ n := Nat.findGreatest_le n
    rcases hjn.lt_or_eq with hjn | hjn
    · have hnext : ¬ T (j + 1) ≤ s := Nat.findGreatest_is_greatest (Nat.lt_succ_self j) (by omega)
      push_neg at hnext
      have hΔ := hTlt j hjn
      set r := (s - T j) / (T (j + 1) - T j) with hr
      have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
      have hr1 : r ≤ 1 := by rw [hr, div_le_one (by linarith)]; linarith
      have hys := hyseg j hjn s hjs hnext.le
      have hyc : y s = (1 - r) • W j + r • W (j + 1) := by
        rw [hys]; simp only [D, smul_sub, sub_smul, one_smul]; abel
      have hval : ∀ ip : (Σ i : Fin N.nI, N.SPath i), y s ip = (1 - r) * W j ip + r * W (j + 1) ip :=
        fun ip => by rw [hyc]; rfl
      have hf : y s ∈ (N.toInst hN).feasible := by
        refine ⟨fun ip => ?_, fun i => ?_⟩
        · rw [hval ip]
          have := (hWeq j).1.1 ip; have := (hWeq (j + 1)).1.1 ip; nlinarith
        · have hd : ∑ p : N.SPath i, W j ⟨i, p⟩ = N.dem i := (hWeq j).1.2 i
          have hd' : ∑ p : N.SPath i, W (j + 1) ⟨i, p⟩ = N.dem i := (hWeq (j + 1)).1.2 i
          show ∑ p : N.SPath i, y s ⟨i, p⟩ = N.dem i
          calc ∑ p : N.SPath i, y s ⟨i, p⟩
              = ∑ p : N.SPath i, ((1 - r) * W j ⟨i, p⟩ + r * W (j + 1) ⟨i, p⟩) :=
                Finset.sum_congr rfl fun p _ => hval _
            _ = (1 - r) * ∑ p : N.SPath i, W j ⟨i, p⟩ + r * ∑ p : N.SPath i, W (j + 1) ⟨i, p⟩ := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            _ = N.dem i := by rw [hd, hd']; ring
      refine wardrop_of_loads hN s (hY s hs) hf fun e => ?_
      obtain ⟨a, b, hab⟩ := hseg ⟨j, hjn⟩
      have hA := congrFun (hab (T j) (by rw [hTc ⟨j, hjn⟩]; exact ⟨le_rfl, (htm.monotone (Fin.castSucc_le_succ _))⟩)) e
      have hB := congrFun (hab (T (j + 1)) (by
        have := hTs ⟨j, hjn⟩; simp only at this
        rw [this]; exact ⟨htm.monotone (Fin.castSucc_le_succ _), le_rfl⟩)) e
      have hS := congrFun (hab s (by
        have e1 := hTc ⟨j, hjn⟩; have e2 := hTs ⟨j, hjn⟩
        simp only at e1 e2
        rw [← e1, ← e2]; exact ⟨hjs, hnext.le⟩)) e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hA hB hS
      rw [hyc, load_add, load_smul, load_smul]
      show (1 - r) * ℓ (T j) e + r * ℓ (T (j + 1)) e = ℓ s e
      rw [hA, hB, hS]
      have : r * (T (j + 1) - T j) = s - T j := by
        rw [hr]; field_simp [(sub_pos.2 hΔ).ne']
      linear_combination (b e) * this
    · -- tail
      have hsn : T n ≤ s := hjn ▸ hjs
      rw [hytail s hsn]
      refine wardrop_of_loads hN s (hY s hs) (hWeq n).1 fun e => ?_
      obtain ⟨a, b, hab⟩ := htail
      have hb : b e = 0 := by
        refine slope_zero (a := a e) (T := T n) (M := ∑ i, N.dem i) fun s' hs' => ?_
        have h1 := congrFun (hab s' (by rw [← hTn]; exact hs')) e
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [← h1]
        exact load_le hN (hY s' ((hT0' n).trans hs')).1 e
      have h1 := congrFun (hab s (by rw [← hTn]; exact hsn)) e
      have h2 := congrFun (hab (T n) (by rw [← hTn]; exact Set.mem_Ici.2 le_rfl)) e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb, mul_zero] at h1 h2
      show ℓ (T n) e = ℓ s e
      rw [h1, h2]
  · -- continuity
    have hθc : ∀ m, Continuous (θ m) := fun m => by
      simp only [θ]; fun_prop
    have hyc : Continuous y := by
      simp only [y]
      exact continuous_const.add (continuous_finsetSum _ fun m _ => (hθc m).smul continuous_const)
    refine Continuous.continuousOn ?_
    refine continuous_pi fun ie => ?_
    simp only [PANetwork.ceFlow]
    refine continuous_finsetSum _ fun p _ => ?_
    split_ifs
    · exact (continuous_apply _).comp hyc
    · exact continuous_const
  · -- affine on segments
    intro k
    set j := (k : ℕ)
    set Δ := T (j + 1) - T j
    refine ⟨N.ceFlow (W j - (T j / Δ) • D j), N.ceFlow ((1 / Δ) • D j), fun s hs => ?_⟩
    rw [← hTc k, ← hTs k] at hs
    show N.ceFlow (y s) = _
    rw [hyseg j k.isLt s hs.1 hs.2, ← ceFlow_smul, ← ceFlow_add]
    congr 1
    rw [smul_smul, sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
    congr 2
    field_simp
    rfl
  · -- constant tail
    refine ⟨N.ceFlow (W n), 0, fun s hs => ?_⟩
    show N.ceFlow (y s) = _
    rw [smul_zero, add_zero, hytail s (by rw [hTn]; exact hs)]
