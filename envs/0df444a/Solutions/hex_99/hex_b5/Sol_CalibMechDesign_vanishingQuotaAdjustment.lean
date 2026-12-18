-- Prove2me | solution 1 for CalibMechDesign.vanishingQuotaAdjustment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:23:38.191005+00:00
-- url     : https://prove2.me/submissions/be2b8557-12e9-499e-a3f7-65ec4225dff4

import Theorems.hex_12.hex_ca.Thm_CalibMechDesign_quotaOverflowBound
open CalibMechDesign Filter Finset Topology Classical
private theorem density (E : ℕ → ℝ) (hE : ∀ i, E i ∈ Set.Icc (0:ℝ) 1) (C : ℝ) (hC : 0 ≤ C)
    (hbad : ∀ k i : ℕ, i+1 < 2*k+1 →
      E (k*k+i) ≤ ((i+1:ℕ):ℝ)*C / (((2*k+1:ℕ):ℝ)-(i+1:ℕ))^2) :
    Tendsto (fun T : ℕ => (∑ i ∈ range T, E i) / T) atTop (𝓝 0) := by
  let N (k : ℕ) := 2*k+1
  let K (k : ℕ) := k*k
  have hK k : K (k+1) = K k + N k := by dsimp [K,N]; ring
  have block (k) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) :
      ∑ i ∈ range (N k), E (K k+i) ≤ δ * (N k) + 1 + C/δ^2 := by
    let b := ⌊(1-δ)*(N k)⌋₊
    have hn : (0:ℝ) < N k := by dsimp [N]; positivity
    have hb : (b:ℝ) ≤ (1-δ)*N k := Nat.floor_le (mul_nonneg (sub_nonneg.mpr hd') hn.le)
    have hsmall : (b:ℝ) ≤ N k := by nlinarith [mul_nonneg hd.le hn.le]
    have hb' : b ≤ N k := by exact_mod_cast hsmall
    have hcount := Nat.lt_floor_add_one ((1-δ)*(N k))
    change _ < (b:ℝ)+1 at hcount
    have hpoint (i) (hi : i < b) : E (K k+i) ≤ C/(δ^2*(N k)) := by
      have he : ((i+1:ℕ):ℝ) ≤ b := by exact_mod_cast hi
      have hgap : δ*(N k) ≤ (N k:ℝ)-(i+1:ℕ) := by nlinarith
      have hpos := mul_pos hd hn
      have hlt : i+1 < N k := by exact_mod_cast (show ((i+1:ℕ):ℝ) < N k by linarith)
      refine (hbad k i hlt).trans ?_
      change _ / ((N k:ℝ)-(i+1:ℕ))^2 ≤ _
      have hsq := pow_le_pow_left₀ hpos.le hgap 2
      have hle : ((i+1:ℕ):ℝ)*C ≤ (N k:ℝ)*C := mul_le_mul_of_nonneg_right (he.trans hsmall) hC
      calc
        _ ≤ ((N k:ℝ)*C)/(δ*(N k))^2 := div_le_div₀ (mul_nonneg hn.le hC) hle (sq_pos_of_pos hpos) hsq
        _ = _ := by field_simp
    have hsum := sum_le_sum (s := range b) (fun i hi => hpoint i (mem_range.mp hi))
    have htail := sum_le_sum (s := range (N k-b)) (fun i _ => (hE (K k+(b+i))).2)
    conv_lhs => rw [← Nat.add_sub_of_le hb',sum_range_add]
    have hc' : 0 ≤ C/(δ^2*(N k)) := by positivity
    have hnorm : (N k:ℝ)*(C/(δ^2*(N k))) = C/δ^2 := by field_simp
    simp only [sum_const,card_range,nsmul_eq_mul] at hsum htail
    have hbound := mul_le_mul_of_nonneg_right hsmall hc'
    rw [hnorm] at hbound
    rw [Nat.cast_sub hb',mul_one] at htail
    linarith
  have cum (k) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) :
      ∑ i ∈ range (K k), E i ≤ δ * (K k) + k * (1+C/δ^2) := by
    induction k with
    | zero => simp [K]
    | succ k ih =>
      rw [hK,sum_range_add,Nat.cast_add]
      have heq : ((k+1:ℕ):ℝ) = (k:ℝ)+1 := by simp
      rw [heq]; linarith [block k δ hd hd']
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (ε/2) 1
  have hd : 0 < δ := lt_min (by positivity) zero_lt_one
  have hd' : δ ≤ 1 := min_le_right .. 
  have hdε : δ ≤ ε/2 := min_le_left .. 
  let L := 4+C/δ^2
  obtain ⟨M,hM⟩ := exists_nat_gt (L/(ε/2))
  filter_upwards [eventually_ge_atTop ((M+1)*(M+1))] with T hT
  let k := T.sqrt
  have hkm : M+1 ≤ k := Nat.le_sqrt.mpr hT
  have hk0 : 0 < k := by omega
  have hkt : K k ≤ T := Nat.sqrt_le _
  have hlen : T-K k ≤ N k := by have h := Nat.lt_succ_sqrt T; change T < (k+1)*(k+1) at h; change T < K (k+1) at h; rw [hK] at h; omega
  have htail := sum_le_sum (s := range (T-K k)) (fun i _ => (hE (K k+i)).2)
  have hx : (∑ i ∈ range T, E i) ≤ δ*T + k*L := by
    conv_lhs => rw [← Nat.add_sub_of_le hkt,sum_range_add]
    have hle : ((T-K k:ℕ):ℝ) ≤ 2*(k:ℝ)+1 := by exact_mod_cast hlen
    have hmono := mul_le_mul_of_nonneg_left (show (K k:ℝ) ≤ T by exact_mod_cast hkt) hd.le
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at htail
    dsimp [L]; nlinarith [cum k δ hd hd',(show (1:ℝ) ≤ k by exact_mod_cast hk0)]
  have hMg : L < (k:ℝ)*(ε/2) := by
    apply (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
    exact hM.trans_le (by exact_mod_cast (show M ≤ k by omega))
  have hkt' : (k:ℝ)*k ≤ T := by exact_mod_cast hkt
  have hTp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by exact (Nat.mul_pos hk0 hk0).trans_le hkt)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (sum_nonneg fun i _ => (hE i).1) hTp.le),div_lt_iff₀ hTp]
  have hfinal := mul_lt_mul_of_pos_left hMg (by exact_mod_cast hk0 : (0:ℝ) < k)
  nlinarith [mul_le_mul_of_nonneg_right hdε hTp.le,mul_le_mul_of_nonneg_right hkt' (by positivity : 0 ≤ ε/2)]

theorem solution {Θ : Type*} [Fintype Θ] [DecidableEq Θ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (D : (n : ℕ) → (Fin (n+1) → Θ) → Θ → ℝ) (hD : ∀ n x, D n x ∈ stdSimplex ℝ Θ)
    (hgood : ∀ (x : ℕ → Θ) (k i : ℕ), i < 2*k+1 →
        (∀ j, (∑ l ∈ range (i+1), if x (k*k+l) = j then (1:ℝ) else 0) ≤ (2*k+1:ℕ) * f j) →
        ∀ j, D (k*k+i) (fun l => x l.val) j = if x (k*k+i) = j then 1 else 0) :
    let E (n : ℕ) := ∑ x : Fin (n+1) → Θ, (∏ l, f (x l)) * (1 - D n x (x (Fin.last n)))
    Tendsto (fun T : ℕ => (∑ n ∈ range T, E n)/T) atTop (𝓝 0) := by
  classical
  intro E
  let P (n : ℕ) (x : Fin n → Θ) := ∏ l, f (x l)
  have hP n x : 0 ≤ P n x := prod_nonneg fun l _ => hf.1 _
  have hnorm (n) : ∑ x, P n x = 1 := by simpa [P,hf.2] using (prod_univ_sum (fun _ : Fin n => (univ : Finset Θ)) (fun _ => f)).symm
  have hE n : E n ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · apply sum_nonneg; intro x _; exact mul_nonneg (hP _ _) (sub_nonneg.mpr ((stdSimplex_subset_Icc ℝ (hD _ _)).2 _))
    · refine (sum_le_sum (fun x _ => mul_le_of_le_one_right (hP (n+1) x) (show 1-D n x (x (Fin.last n)) ≤ 1 by linarith [(hD n x).1 (x (Fin.last n))]))).trans_eq (hnorm _)
  obtain ⟨C,hC,hbad⟩ := quotaOverflowBound f hf
  apply density E hE C hC
  intro k i hi
  let b := k*k
  let n := 2*k+1
  let bad (y : Fin (i+1) → Θ) := ∃ j, (n:ℝ)*f j < ∑ l, if y l = j then (1:ℝ) else 0
  let cut (x : Fin (b+(i+1)) → Θ) (l : Fin (i+1)) := x (Fin.natAdd b l)
  have hb (x : Fin (b+(i+1)) → Θ) : 1-D (b+i) x (x (Fin.last (b+i))) ≤ if bad (cut x) then 1 else 0 := by
    by_cases h : bad (cut x)
    · rw [if_pos h]; exact sub_le_self _ ((hD _ _).1 _)
    · rw [if_neg h]
      let ext (l : ℕ) := if hl : l < b+(i+1) then x ⟨l,hl⟩ else x (Fin.last (b+i))
      have hxe (l : Fin (b+(i+1))) : ext l.val = x l := dif_pos l.isLt
      have hx : (fun l : Fin ((k*k+i)+1) => ext l.val) = x := funext hxe
      have he := hgood ext k i (by omega) (by
        intro j
        rw [← Fin.sum_univ_eq_sum_range]
        have hh : (∑ l : Fin (i+1), if cut x l = j then (1:ℝ) else 0) ≤ (n:ℝ)*f j := le_of_not_gt fun e => h ⟨j,e⟩
        convert hh using 2
        rename_i l _hl
        rw [show ext (k*k+l.val) = cut x l from hxe (Fin.natAdd b l)])
      have hh := he (x (Fin.last (b+i)))
      rw [hx,show ext (k*k+i) = x (Fin.last (b+i)) from hxe (Fin.last _),if_pos rfl] at hh
      linarith
  have hm : (∑ x : Fin (b+(i+1)) → Θ, P _ x * (if bad (cut x) then 1 else 0)) =
      ∑ y : Fin (i+1) → Θ, P _ y * (if bad y then 1 else 0) := by
    rw [← (Fin.appendEquiv b (i+1)).sum_comp,Fintype.sum_prod_type]
    have he (v : Fin b → Θ) (y : Fin (i+1) → Θ) : P _ ((Fin.appendEquiv b (i+1)) (v,y)) = P _ v * P _ y := by
      dsimp [P,Fin.appendEquiv]; rw [Fin.prod_univ_add]; simp
    have hc (v : Fin b → Θ) (y : Fin (i+1) → Θ) : cut ((Fin.appendEquiv b (i+1)) (v,y)) = y := by funext l; simp [cut,Fin.appendEquiv]
    simp only [he,hc,mul_assoc,← mul_sum,← sum_mul,hnorm,one_mul]
  exact (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hb x) (hP _ x))).trans (hm.le.trans (hbad _ _ hi))
