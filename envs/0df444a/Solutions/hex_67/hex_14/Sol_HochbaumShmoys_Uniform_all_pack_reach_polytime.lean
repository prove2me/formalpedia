-- Prove2me | solution 1 for HochbaumShmoys.Uniform.all_pack_reach_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:32:47.32479+00:00
-- url     : https://prove2.me/submissions/7a7c77a9-2143-48f1-96bd-11b0b94464d1

import Definitions.hex_ce.hex_36.Def_HochbaumShmoys_Uniform_LayeredGraph
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold

-- ===== HRA =====

namespace HochbaumShmoys.Uniform.HR

/-- Rational interval index: the number of `q < log₂(den x) + 1` with `x ≤ δ^(q+1)`. -/
def iiQ (N : ℕ) (x : ℚ) : ℕ :=
  ((List.range (Nat.log 2 x.den + 1)).filter (fun q => decide (x ≤ ((N : ℚ)⁻¹) ^ (q + 1)))).length

def rcN (N : ℕ) (x : ℚ) : ℕ := ⌊x * (N : ℚ) ^ (iiQ N x + 2)⌋₊ - N
def rdQ (N : ℕ) (x : ℚ) : ℚ := (⌊x * (N : ℚ) ^ (iiQ N x + 2)⌋ : ℚ) * ((N : ℚ)⁻¹) ^ (iiQ N x + 2)
def csQ (N k c : ℕ) : ℚ := ((N : ℚ) + c) * ((N : ℚ)⁻¹) ^ (k + 2)

theorem count_lt (B k : ℕ) : ((List.range B).filter (fun q => decide (q < k))).length = min B k := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : B < k
    · simp [h]; omega
    · simp [h]; omega

section
variable (N : ℕ) (hN : 2 ≤ N)
include hN

theorem delta_pos : (0 : ℝ) < (N : ℝ)⁻¹ := by
  have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  positivity

theorem delta_lt_one : (N : ℝ)⁻¹ < 1 := by
  have : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  exact inv_lt_one_of_one_lt₀ this

theorem ii_spec (x : ℝ) (hx : 0 < x) :
    ((N : ℝ)⁻¹) ^ (intervalIndex N x + 1) < x ∧
      ∀ q, q < intervalIndex N x ↔ x ≤ ((N : ℝ)⁻¹) ^ (q + 1) := by
  have hne : {q : ℕ | ((N : ℝ)⁻¹) ^ (q + 1) < x}.Nonempty := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx (delta_lt_one N hN)
    refine ⟨n, ?_⟩
    show ((N : ℝ)⁻¹) ^ (n + 1) < x
    calc ((N : ℝ)⁻¹) ^ (n + 1) ≤ ((N : ℝ)⁻¹) ^ n :=
          pow_le_pow_of_le_one (delta_pos N hN).le (delta_lt_one N hN).le (by omega)
      _ < x := hn
  have hmem : ((N : ℝ)⁻¹) ^ (intervalIndex N x + 1) < x := Nat.sInf_mem hne
  refine ⟨hmem, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · have := Nat.notMem_of_lt_sInf hq
    simp only [Set.mem_ofPred_eq, not_lt] at this
    exact this
  · by_contra hc
    push_neg at hc
    have : ((N : ℝ)⁻¹) ^ (q + 1) ≤ ((N : ℝ)⁻¹) ^ (intervalIndex N x + 1) :=
      pow_le_pow_of_le_one (delta_pos N hN).le (delta_lt_one N hN).le (by omega)
    linarith

theorem ii_eq (x : ℚ) (hx : 0 < x) : intervalIndex N (x : ℝ) = iiQ N x := by
  obtain ⟨h1, h2⟩ := ii_spec N hN x (by exact_mod_cast hx)
  set k := intervalIndex N (x : ℝ)
  have hpred : ∀ q, decide (x ≤ ((N : ℚ)⁻¹) ^ (q + 1)) = decide (q < k) := by
    intro q
    apply decide_eq_decide.mpr
    rw [h2 q, ← Rat.cast_le (K := ℝ)]; push_cast; rfl
  unfold iiQ
  rw [List.filter_congr (fun q _ => hpred q), count_lt]
  symm; apply min_eq_right
  rcases Nat.eq_zero_or_pos k with hk | hk
  · omega
  have hxk : (x : ℝ) ≤ ((N : ℝ)⁻¹) ^ k := by
    have := (h2 (k - 1)).mp (by omega)
    rwa [show k - 1 + 1 = k by omega] at this
  -- 1/den ≤ x
  have hnum : (1 : ℤ) ≤ x.num := Rat.num_pos.mpr hx
  have hden : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hxden : (1 : ℝ) / x.den ≤ x := by
    have : (x : ℝ) = (x.num : ℝ) / x.den := by exact_mod_cast (Rat.num_div_den x).symm
    rw [this]
    apply div_le_div_of_nonneg_right _ hden.le
    exact_mod_cast hnum
  have hNk : ((N : ℝ)) ^ k ≤ x.den := by
    have h3 : (1 : ℝ) / x.den ≤ ((N : ℝ)⁻¹) ^ k := hxden.trans hxk
    rw [inv_pow, one_div] at h3
    have hNk0 : (0 : ℝ) < (N : ℝ) ^ k := by
      have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      positivity
    exact (inv_le_inv₀ hden hNk0).mp h3
  have h2k : 2 ^ k ≤ x.den := by
    have : (2 : ℝ) ^ k ≤ (N : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hN) k
    exact_mod_cast this.trans hNk
  have := Nat.le_log_of_pow_le (by norm_num) h2k
  omega

theorem rc_eq (x : ℚ) (hx : 0 < x) : roundClass N (x : ℝ) = rcN N x := by
  unfold roundClass rcN
  rw [ii_eq N hN x hx]
  congr 1
  have : (x : ℝ) / ((N : ℝ)⁻¹) ^ (iiQ N x + 2) = ((x * (N : ℚ) ^ (iiQ N x + 2) : ℚ) : ℝ) := by
    push_cast; rw [inv_pow, div_inv_eq_mul]
  rw [this, ← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

theorem rd_eq (x : ℚ) (hx : 0 < x) : roundDown N (x : ℝ) = ((rdQ N x : ℚ) : ℝ) := by
  unfold roundDown rdQ
  rw [ii_eq N hN x hx]
  have : (x : ℝ) / ((N : ℝ)⁻¹) ^ (iiQ N x + 2) = ((x * (N : ℚ) ^ (iiQ N x + 2) : ℚ) : ℝ) := by
    push_cast; rw [inv_pow, div_inv_eq_mul]
  rw [this, Rat.floor_cast]
  push_cast; rfl
end

theorem cs_eq (N k c : ℕ) : classSize N k c = ((csQ N k c : ℚ) : ℝ) := by
  unfold classSize csQ; push_cast; rfl

end HochbaumShmoys.Uniform.HR


-- ===== HRB =====

namespace HochbaumShmoys.Uniform.HR

def enc {N n : ℕ} (u : StateVector N n) : List ℕ :=
  List.ofFn (fun c => (u.L c : ℕ)) ++ List.ofFn (fun c => (u.M c : ℕ)) ++ [(u.V₁ : ℕ), u.V₂, u.V]

def allD : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | d + 1, b => (List.range b).flatMap (fun x => (allD d b).map (fun l => x :: l))

theorem mem_allD (d b : ℕ) (l : List ℕ) : l ∈ allD d b ↔ l.length = d ∧ ∀ x ∈ l, x < b := by
  induction d generalizing l with
  | zero =>
    simp only [allD, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | succ d ih =>
    simp only [allD, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨x, hx, l', hl', rfl⟩
      obtain ⟨h1, h2⟩ := (ih l').mp hl'
      refine ⟨by simp [h1], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact h2 y hy
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => simp at h1
      | cons x l' =>
        refine ⟨x, h2 x (by simp), l', (ih l').mpr ⟨by simpa using h1, fun y hy => h2 y (by simp [hy])⟩, rfl⟩

def allSt (C n S : ℕ) : List (List ℕ) :=
  (allD C (n + 1)).flatMap (fun a => (allD C (n + 1)).flatMap
    (fun b => (allD 3 (S + 1)).map (fun r => a ++ b ++ r)))

section
variable {N n : ℕ}

theorem enc_length (u : StateVector N n) : (enc u).length = numClasses N + numClasses N + 3 := by
  simp only [enc, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]

theorem enc_inj {u v : StateVector N n} (h : enc u = enc v) : u = v := by
  unfold enc at h
  obtain ⟨h12, h3⟩ := List.append_inj h (by simp)
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by simp)
  have hL := List.ofFn_inj.mp h1
  have hM := List.ofFn_inj.mp h2
  simp only [List.cons.injEq] at h3
  obtain ⟨u1, u2, u3, u4, u5⟩ := u
  obtain ⟨v1, v2, v3, v4, v5⟩ := v
  simp only at hL hM h3
  have e1 : u1 = v1 := funext fun c => Fin.ext (congrFun hL c)
  have e2 : u2 = v2 := funext fun c => Fin.ext (congrFun hM c)
  obtain ⟨a, b, c, -⟩ := h3
  rw [e1, e2, Fin.ext a, Fin.ext b, Fin.ext c]

theorem mem_allSt (l : List ℕ) :
    l ∈ allSt (numClasses N) n (slackCap N n) ↔ ∃ u : StateVector N n, enc u = l := by
  unfold allSt
  simp only [List.mem_flatMap, List.mem_map, mem_allD]
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, b, ⟨hb1, hb2⟩, r, ⟨hr1, hr2⟩, rfl⟩
    obtain ⟨r0, r1, r2, rfl⟩ := List.length_eq_three.mp hr1
    refine ⟨⟨fun c => ⟨a[c.val]'(by omega), ha2 _ (List.getElem_mem _)⟩,
      fun c => ⟨b[c.val]'(by omega), hb2 _ (List.getElem_mem _)⟩,
      ⟨r0, hr2 _ (by simp)⟩, ⟨r1, hr2 _ (by simp)⟩, ⟨r2, hr2 _ (by simp)⟩⟩, ?_⟩
    unfold enc
    simp only
    congr 1
    congr 1
    · apply List.ext_getElem (by rw [List.length_ofFn, ha1]); intro i h1 h2; simp only [List.getElem_ofFn]
    · apply List.ext_getElem (by rw [List.length_ofFn, hb1]); intro i h1 h2; simp only [List.getElem_ofFn]
  · rintro ⟨u, rfl⟩
    refine ⟨List.ofFn (fun c => (u.L c : ℕ)), ⟨by simp, ?_⟩, List.ofFn (fun c => (u.M c : ℕ)),
      ⟨by simp, ?_⟩, [(u.V₁ : ℕ), u.V₂, u.V], ⟨by simp, ?_⟩, rfl⟩
    · intro x hx; obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx; exact (u.L c).2
    · intro x hx; obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx; exact (u.M c).2
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact u.V₁.2
      · exact u.V₂.2
      · exact u.V.2

theorem enc_L (u : StateVector N n) (c : Fin (numClasses N)) : (enc u).getD c 0 = u.L c := by
  have hc := c.2
  unfold enc
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]; omega)]
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
    List.getElem_append_left (by simp only [List.length_ofFn]; omega)]
  simp only [List.getElem_ofFn]

theorem enc_M (u : StateVector N n) (c : Fin (numClasses N)) :
    (enc u).getD (numClasses N + c) 0 = u.M c := by
  have hc := c.2
  unfold enc
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]; omega)]
  rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; omega),
    List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
  simp only [List.getElem_ofFn, List.length_ofFn, Nat.add_sub_cancel_left]

theorem enc_tail (u : StateVector N n) (i : ℕ) :
    (enc u).getD (numClasses N + numClasses N + i) 0 = [(u.V₁ : ℕ), u.V₂, u.V].getD i 0 := by
  unfold enc
  rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, List.length_ofFn]; omega)]
  simp only [List.length_append, List.length_ofFn, Nat.add_sub_cancel_left]

theorem enc_V1 (u : StateVector N n) : (enc u).getD (numClasses N + numClasses N) 0 = u.V₁ := by
  have := enc_tail u 0; simpa using this
theorem enc_V2 (u : StateVector N n) : (enc u).getD (numClasses N + numClasses N + 1) 0 = u.V₂ := by
  have := enc_tail u 1; simpa using this
theorem enc_V (u : StateVector N n) : (enc u).getD (numClasses N + numClasses N + 2) 0 = u.V := by
  have := enc_tail u 2; simpa using this
end

end HochbaumShmoys.Uniform.HR


-- ===== HRC =====

namespace HochbaumShmoys.Uniform.HR

def gL (l : List ℕ) (c : ℕ) : ℕ := l.getD c 0
def gM (C : ℕ) (l : List ℕ) (c : ℕ) : ℕ := l.getD (C + c) 0
def gT (C : ℕ) (l : List ℕ) (i : ℕ) : ℕ := l.getD (C + C + i) 0

def dq (N e : ℕ) : ℚ := ((N : ℚ)⁻¹) ^ e

def cfgSizeL (N k : ℕ) (ul vl : List ℕ) : ℚ :=
  ((List.range (numClasses N)).map (fun c => ((gL ul c - gL vl c : ℕ) : ℚ) * csQ N k c)).sum +
  ((List.range (numClasses N)).map
    (fun c => ((gM (numClasses N) ul c - gM (numClasses N) vl c : ℕ) : ℚ) * csQ N (k + 1) c)).sum

def cfgL (N S k : ℕ) (b : ℚ) (ul vl : List ℕ) : Bool :=
  (List.range (numClasses N)).all (fun c => decide (gL vl c ≤ gL ul c)) &&
  (List.range (numClasses N)).all (fun c => decide (gM (numClasses N) vl c ≤ gM (numClasses N) ul c)) &&
  decide (gT (numClasses N) vl 0 = gT (numClasses N) ul 0) &&
  decide (gT (numClasses N) vl 1 = gT (numClasses N) ul 1) &&
  decide (cfgSizeL N k ul vl ≤ b) &&
  decide (gT (numClasses N) vl 2 =
    min (gT (numClasses N) ul 2 + ⌈(b - cfgSizeL N k ul vl) * (N : ℚ) ^ (k + 4)⌉₊) S)

theorem sum_range_fin (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_ofFn]; congr 1
  apply List.ext_getElem (by simp); intro i h1 h2; simp

theorem card_filter_list (l : List ℚ) (P : ℚ → Bool) :
    (Finset.univ.filter (fun j : Fin l.length => P l[j] = true)).card = (l.filter P).length := by
  rw [Finset.card_filter]
  have : ∀ l : List ℚ, (l.filter P).length = (l.map (fun x => if P x = true then 1 else 0)).sum := by
    intro l; induction l with
    | nil => simp
    | cons x l ih => by_cases h : P x = true <;> simp [h, ih] <;> omega
  rw [this, ← List.ofFn_getElem_eq_map, List.sum_ofFn]; rfl

theorem sum_filter_list (l : List ℚ) (P : ℚ → Bool) (f : ℚ → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin l.length => P l[j] = true), f l[j] =
      ((l.filter P).map f).sum := by
  rw [Finset.sum_filter]
  have : ∀ l : List ℚ, ((l.filter P).map f).sum = (l.map (fun x => if P x = true then f x else 0)).sum := by
    intro l; induction l with
    | nil => simp
    | cons x l ih => by_cases h : P x = true <;> simp [h, ih]
  rw [this, ← List.ofFn_getElem_eq_map, List.sum_ofFn]; rfl

section
variable {N n : ℕ}

theorem gL_enc (u : StateVector N n) (c : Fin (numClasses N)) : gL (enc u) c = u.L c := enc_L u c
theorem gM_enc (u : StateVector N n) (c : Fin (numClasses N)) : gM (numClasses N) (enc u) c = u.M c :=
  enc_M u c
theorem gT0 (u : StateVector N n) : gT (numClasses N) (enc u) 0 = u.V₁ := enc_V1 u
theorem gT1 (u : StateVector N n) : gT (numClasses N) (enc u) 1 = u.V₂ := enc_V2 u
theorem gT2 (u : StateVector N n) : gT (numClasses N) (enc u) 2 = u.V := enc_V u

theorem cfgSize_eq (k : ℕ) (u v : StateVector N n) :
    configSize N k u v = ((cfgSizeL N k (enc u) (enc v) : ℚ) : ℝ) := by
  unfold configSize cfgSizeL
  rw [sum_range_fin, sum_range_fin]
  push_cast
  simp only [gL_enc, gM_enc, cs_eq]

theorem all_range_fin (C : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (List.range C).all (fun c => decide (P c)) = true ↔ ∀ c : Fin C, P c := by
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h c => h c c.2, fun h c hc => h ⟨c, hc⟩⟩

theorem cfg_spec (hN : 2 ≤ N) (k : ℕ) (b : ℚ) (u v : StateVector N n) :
    cfgL N (slackCap N n) k b (enc u) (enc v) = true ↔ IsConfigArc N k (b : ℝ) u v := by
  unfold cfgL IsConfigArc
  simp only [Bool.and_eq_true, all_range_fin, decide_eq_true_eq, gL_enc, gM_enc, gT0, gT1, gT2]
  rw [cfgSize_eq, Rat.cast_le]
  have hceil : ⌈((b : ℝ) - ((cfgSizeL N k (enc u) (enc v) : ℚ) : ℝ)) / ((N : ℝ)⁻¹) ^ (k + 4)⌉₊ =
      ⌈(b - cfgSizeL N k (enc u) (enc v)) * (N : ℚ) ^ (k + 4)⌉₊ := by
    rw [← Int.ceil_toNat, ← Int.ceil_toNat, ← Rat.ceil_cast (α := ℝ)]
    push_cast; rw [inv_pow, div_inv_eq_mul]
  rw [hceil]
  simp only [capSlack, Fin.ext_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
end


section upd
variable (N : ℕ) (πl : List ℚ)

def sumLQ (k : ℕ) (ul : List ℕ) : ℚ :=
  ((List.range (numClasses N)).map (fun c => (gL ul c : ℚ) * csQ N k c)).sum
def sumMQ (k : ℕ) (ul : List ℕ) : ℚ :=
  ((List.range (numClasses N)).map (fun c => (gM (numClasses N) ul c : ℚ) * csQ N (k + 1) c)).sum
def W1L (k : ℕ) (ul : List ℕ) : ℚ := (gT (numClasses N) ul 0 : ℚ) * dq N (k + 2) - sumLQ N k ul
def W2L (k : ℕ) (ul : List ℕ) : ℚ :=
  W1L N k ul + (gT (numClasses N) ul 1 : ℚ) * dq N (k + 3) - sumMQ N k ul
def restS (k q : ℕ) : ℚ :=
  ((πl.filter (fun x => decide (k + 2 ≤ iiQ N x) && decide (iiQ N x < k + q))).map (rdQ N)).sum
def restN (k : ℕ) : ℚ := ((πl.filter (fun x => decide (k + 2 ≤ iiQ N x))).map (rdQ N)).sum
def W3S (k q : ℕ) (ul : List ℕ) : ℚ :=
  W2L N k ul + (gT (numClasses N) ul 2 : ℚ) * dq N (k + 4) - restS N πl k q
def W3N (k : ℕ) (ul : List ℕ) : ℚ :=
  W2L N k ul + (gT (numClasses N) ul 2 : ℚ) * dq N (k + 4) - restN N πl k
def okS (k q : ℕ) (ul : List ℕ) : Bool :=
  !(decide (W1L N k ul < 0) || (decide (2 ≤ q) && decide (W2L N k ul < 0)) ||
    (decide (3 ≤ q) && decide (W3S N πl k q ul < 0)))
def okN (k : ℕ) (ul : List ℕ) : Bool :=
  !(decide (W1L N k ul < 0) || decide (W2L N k ul < 0) || decide (W3N N πl k ul < 0))
def v1L (k q : ℕ) (ul : List ℕ) : ℕ :=
  ⌊(if q ≤ 1 then W1L N k ul else if q = 2 then W2L N k ul else W3S N πl k q ul) *
    (N : ℚ) ^ (k + q + 2)⌋₊
def pcL (k c : ℕ) : ℕ := (πl.filter (fun x => decide (iiQ N x = k) && decide (rcN N x = c))).length
def valS (S k q : ℕ) (ul : List ℕ) : List ℕ :=
  (if q ≤ 1 then (List.range (numClasses N)).map (gM (numClasses N) ul)
    else (List.range (numClasses N)).map (pcL N πl (k + q))) ++
  (List.range (numClasses N)).map (pcL N πl (k + q + 1)) ++
  [min (if q ≤ 1 then v1L N πl k q ul + gT (numClasses N) ul 1
        else if q = 2 then v1L N πl k q ul + gT (numClasses N) ul 2 else v1L N πl k q ul) S,
    min (if q ≤ 1 then gT (numClasses N) ul 2 else 0) S, 0]

variable (hN : 2 ≤ N) (hπ : ∀ j : Fin πl.length, 0 < πl[j])
include hN hπ

theorem pc_eq (k c : ℕ) :
    ((pieceCount N (fun j : Fin πl.length => ((πl[j] : ℚ) : ℝ)) k c : Fin (πl.length + 1)) : ℕ) =
      pcL N πl k c := by
  unfold pieceCount pcL
  simp only
  rw [← card_filter_list]
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [ii_eq N hN _ (hπ j), rc_eq N hN _ (hπ j)]
  simp

theorem restS_eq (k q : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin πl.length =>
        k + 2 ≤ intervalIndex N ((πl[j] : ℚ) : ℝ) ∧
          ∀ q' : ℕ, some q = some q' → intervalIndex N ((πl[j] : ℚ) : ℝ) < k + q'),
      roundDown N ((πl[j] : ℚ) : ℝ) = ((restS N πl k q : ℚ) : ℝ) := by
  unfold restS
  rw [Finset.sum_congr (s₂ := Finset.univ.filter (fun j : Fin πl.length =>
      (decide (k + 2 ≤ iiQ N πl[j]) && decide (iiQ N πl[j] < k + q)) = true))
      (g := fun j => ((rdQ N πl[j] : ℚ) : ℝ))]
  · rw [sum_filter_list πl (fun x => decide (k + 2 ≤ iiQ N x) && decide (iiQ N x < k + q))
      (fun x => ((rdQ N x : ℚ) : ℝ))]
    rw [Rat.cast_list_sum, List.map_map]; rfl
  · apply Finset.filter_congr; intro j _
    rw [ii_eq N hN _ (hπ j)]; simp
  · intro j _; exact rd_eq N hN _ (hπ j)

theorem restN_eq (k : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin πl.length =>
        k + 2 ≤ intervalIndex N ((πl[j] : ℚ) : ℝ) ∧
          ∀ q' : ℕ, (none : Option ℕ) = some q' → intervalIndex N ((πl[j] : ℚ) : ℝ) < k + q'),
      roundDown N ((πl[j] : ℚ) : ℝ) = ((restN N πl k : ℚ) : ℝ) := by
  unfold restN
  rw [Finset.sum_congr (s₂ := Finset.univ.filter (fun j : Fin πl.length =>
      (decide (k + 2 ≤ iiQ N πl[j])) = true))
      (g := fun j => ((rdQ N πl[j] : ℚ) : ℝ))]
  · rw [sum_filter_list πl (fun x => decide (k + 2 ≤ iiQ N x)) (fun x => ((rdQ N x : ℚ) : ℝ))]
    rw [Rat.cast_list_sum, List.map_map]; rfl
  · apply Finset.filter_congr; intro j _
    rw [ii_eq N hN _ (hπ j)]; simp
  · intro j _; exact rd_eq N hN _ (hπ j)

omit hN hπ in
theorem W1_eq (k : ℕ) {n : ℕ} (u : StateVector N n) :
    ((u.V₁ : ℕ) : ℝ) * ((N : ℝ)⁻¹) ^ (k + 2) - ∑ c, ((u.L c : ℕ) : ℝ) * classSize N k c =
      ((W1L N k (enc u) : ℚ) : ℝ) := by
  unfold W1L sumLQ dq; rw [sum_range_fin]; push_cast
  simp only [gT0, gL_enc, cs_eq]

omit hN hπ in
theorem W2_eq (k : ℕ) {n : ℕ} (u : StateVector N n) :
    ((W1L N k (enc u) : ℚ) : ℝ) + ((u.V₂ : ℕ) : ℝ) * ((N : ℝ)⁻¹) ^ (k + 3) -
      ∑ c, ((u.M c : ℕ) : ℝ) * classSize N (k + 1) c = ((W2L N k (enc u) : ℚ) : ℝ) := by
  unfold W2L sumMQ dq; rw [sum_range_fin]; push_cast
  simp only [gT1, gM_enc, cs_eq]

omit hN hπ in
theorem W3S_eq (k q : ℕ) {n : ℕ} (u : StateVector N n) :
    ((W2L N k (enc u) : ℚ) : ℝ) + ((u.V : ℕ) : ℝ) * ((N : ℝ)⁻¹) ^ (k + 4) -
      ((restS N πl k q : ℚ) : ℝ) = ((W3S N πl k q (enc u) : ℚ) : ℝ) := by
  unfold W3S dq; push_cast; simp only [gT2]

omit hN hπ in
theorem W3N_eq (k : ℕ) {n : ℕ} (u : StateVector N n) :
    ((W2L N k (enc u) : ℚ) : ℝ) + ((u.V : ℕ) : ℝ) * ((N : ℝ)⁻¹) ^ (k + 4) -
      ((restN N πl k : ℚ) : ℝ) = ((W3N N πl k (enc u) : ℚ) : ℝ) := by
  unfold W3N dq; push_cast; simp only [gT2]

omit hN hπ in
theorem v1_eq (k q : ℕ) (ul : List ℕ) :
    ⌊(if q ≤ 1 then ((W1L N k ul : ℚ) : ℝ) else if q = 2 then ((W2L N k ul : ℚ) : ℝ)
        else ((W3S N πl k q ul : ℚ) : ℝ)) / ((N : ℝ)⁻¹) ^ (k + q + 2)⌋₊ = v1L N πl k q ul := by
  unfold v1L
  rw [← Int.floor_toNat, ← Int.floor_toNat, ← Rat.floor_cast (α := ℝ)]
  congr 2
  split_ifs <;> push_cast <;> rw [inv_pow, div_inv_eq_mul]

theorem upd_some_spec (k q : ℕ) (u v : StateVector N πl.length) :
    update N (fun j : Fin πl.length => ((πl[j] : ℚ) : ℝ)) k (some q) u = some v ↔
      okS N πl k q (enc u) = true ∧ valS N πl (slackCap N πl.length) k q (enc u) = enc v := by
  simp only [update]
  rw [W1_eq, W2_eq, restS_eq N πl hN hπ, W3S_eq, v1_eq]
  have hok : (((W1L N k (enc u) : ℚ) : ℝ) < 0 ∨ 2 ≤ q ∧ ((W2L N k (enc u) : ℚ) : ℝ) < 0 ∨
      3 ≤ q ∧ ((W3S N πl k q (enc u) : ℚ) : ℝ) < 0) ↔ okS N πl k q (enc u) = false := by
    simp only [okS, Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Rat.cast_lt_zero]
    tauto
  by_cases h : ((W1L N k (enc u) : ℚ) : ℝ) < 0 ∨ 2 ≤ q ∧ ((W2L N k (enc u) : ℚ) : ℝ) < 0 ∨
      3 ≤ q ∧ ((W3S N πl k q (enc u) : ℚ) : ℝ) < 0
  · rw [if_pos h]
    have := hok.mp h
    simp [this]
  · rw [if_neg h]
    have hokT : okS N πl k q (enc u) = true := by
      rcases Bool.eq_false_or_eq_true (okS N πl k q (enc u)) with h' | h'
      · exact h'
      · exact absurd (hok.mpr h') h
    simp only [Option.some.injEq, hokT, true_and]
    rw [← (show Function.Injective (enc (N := N) (n := πl.length)) from fun a b h => enc_inj h).eq_iff]
    apply Iff.of_eq; congr 1
    have hpc : ∀ K, List.ofFn (fun c : Fin (numClasses N) =>
        ((pieceCount N (fun j : Fin πl.length => ((πl[j] : ℚ) : ℝ)) K c : Fin _) : ℕ)) =
        (List.range (numClasses N)).map (pcL N πl K) := by
      intro K
      apply List.ext_getElem (by simp); intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      exact pc_eq N πl hN hπ K i
    have hM : List.ofFn (fun c : Fin (numClasses N) => ((u.M c : Fin _) : ℕ)) =
        (List.range (numClasses N)).map (gM (numClasses N) (enc u)) := by
      apply List.ext_getElem (by simp); intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      exact (gM_enc u ⟨i, by simpa using h1⟩).symm
    show List.ofFn _ ++ List.ofFn _ ++ [_, _, _] = _
    unfold valS
    rw [gT1, gT2]
    by_cases hq : q ≤ 1
    · simp only [hq, if_true, hpc, hM, capSlack, Fin.val_zero]
    · simp only [hq, if_false, hpc, capSlack, Fin.val_zero]

theorem upd_none_spec (k : ℕ) (u : StateVector N πl.length) :
    (update N (fun j : Fin πl.length => ((πl[j] : ℚ) : ℝ)) k none u).isSome =
      okN N πl k (enc u) := by
  simp only [update]
  rw [W1_eq, W2_eq, restN_eq N πl hN hπ, W3N_eq]
  unfold okN
  split_ifs with h
  · simp only [Option.isSome_none]
    simp only [Rat.cast_lt_zero] at h
    rcases h with h | h | h <;> simp [h]
  · simp only [Option.isSome_some]
    simp only [Rat.cast_lt_zero, not_or, not_lt] at h
    simp [h.1, h.2.1, h.2.2]
end upd

end HochbaumShmoys.Uniform.HR


-- ===== HRD =====

namespace HochbaumShmoys.Uniform.HR

section reach
variable (N : ℕ) {m n : ℕ} (β : Fin m → ℝ) (π : Fin n → ℝ) (hm : 0 < m)

abbrev Reach (x : Node m N n) : Prop := Relation.ReflTransGen (Arc N β π) (initialNode N π hm) x

theorem reach_pre0 (u : StateVector N n) :
    Reach N β π hm (.pre ⟨0, hm⟩ u) ↔ u = initialState N π := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_tail h with h | ⟨y, -, hy⟩
    · simp only [initialNode, Node.pre.injEq] at h; exact h.2
    · cases y with
      | pre s w => simp only [Arc] at hy; omega
      | fin s w => simp only [Arc] at hy; omega
      | success => simp only [Arc] at hy
  · rintro rfl; exact Relation.ReflTransGen.refl

theorem reach_pre_succ (t : ℕ) (h : t + 1 < m) (v : StateVector N n) :
    Reach N β π hm (.pre ⟨t + 1, h⟩ v) ↔
      (binInterval N β ⟨t + 1, h⟩ = binInterval N β ⟨t, by omega⟩ ∧
        ∃ u, Reach N β π hm (.pre ⟨t, by omega⟩ u) ∧
          IsConfigArc N (binInterval N β ⟨t, by omega⟩) (β ⟨t, by omega⟩) u v) ∨
      (IsLastOfStage N β ⟨t, by omega⟩ ∧
        ∃ u, Reach N β π hm (.fin ⟨t, by omega⟩ u) ∧
          update N π (binInterval N β ⟨t, by omega⟩)
            (some (binInterval N β ⟨t + 1, h⟩ - binInterval N β ⟨t, by omega⟩)) u = some v) := by
  constructor
  · intro hr
    rcases Relation.ReflTransGen.cases_tail hr with h0 | ⟨y, hy, ha⟩
    · simp only [initialNode, Node.pre.injEq, Fin.ext_iff] at h0; omega
    · cases y with
      | pre s w =>
        simp only [Arc] at ha
        obtain ⟨h1, h2, -, h4⟩ := ha
        obtain ⟨s, hs⟩ := s
        simp only at h1
        obtain rfl : t = s := by omega
        exact Or.inl ⟨h2, w, hy, h4⟩
      | fin s w =>
        simp only [Arc] at ha
        obtain ⟨h1, h2, h3⟩ := ha
        obtain ⟨s, hs⟩ := s
        simp only at h1
        obtain rfl : t = s := by omega
        exact Or.inr ⟨h2, w, hy, h3⟩
      | success => simp only [Arc] at ha
  · rintro (⟨h1, u, hu, h2⟩ | ⟨h1, u, hu, h2⟩)
    · refine Relation.ReflTransGen.tail hu ?_
      simp only [Arc]
      refine ⟨trivial, h1, fun ht => ?_, h2⟩
      have : (⟨t, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext ht
      rw [this] at hu
      exact (reach_pre0 N β π hm u).mp hu
    · refine Relation.ReflTransGen.tail hu ?_
      simp only [Arc]
      exact ⟨trivial, h1, h2⟩

theorem reach_fin (t : Fin m) (v : StateVector N n) :
    Reach N β π hm (.fin t v) ↔
      IsLastOfStage N β t ∧ ∃ u, Reach N β π hm (.pre t u) ∧
        IsConfigArc N (binInterval N β t) (β t) u v := by
  constructor
  · intro hr
    rcases Relation.ReflTransGen.cases_tail hr with h0 | ⟨y, hy, ha⟩
    · simp [initialNode] at h0
    · cases y with
      | pre s w =>
        simp only [Arc] at ha
        obtain ⟨rfl, h2, -, h4⟩ := ha
        exact ⟨h2, w, hy, h4⟩
      | fin s w => simp only [Arc] at ha
      | success => simp only [Arc] at ha
  · rintro ⟨h1, u, hu, h2⟩
    refine Relation.ReflTransGen.tail hu ?_
    simp only [Arc]
    refine ⟨trivial, h1, fun ht => ?_, h2⟩
    have : t = ⟨0, hm⟩ := Fin.ext ht
    rw [this] at hu
    exact (reach_pre0 N β π hm u).mp hu

theorem reach_success :
    Reach N β π hm .success ↔
      ∃ (t : Fin m) (u : StateVector N n), t.val + 1 = m ∧ Reach N β π hm (.fin t u) ∧
        (update N π (binInterval N β t) none u).isSome := by
  constructor
  · intro hr
    rcases Relation.ReflTransGen.cases_tail hr with h0 | ⟨y, hy, ha⟩
    · simp [initialNode] at h0
    · cases y with
      | pre s w => simp only [Arc] at ha
      | fin s w =>
        simp only [Arc] at ha
        exact ⟨s, w, ha.1, hy, ha.2⟩
      | success => simp only [Arc] at ha
  · rintro ⟨t, u, h1, hu, h2⟩
    refine Relation.ReflTransGen.tail hu ?_
    simp only [Arc]
    exact ⟨h1, h2⟩
end reach

end HochbaumShmoys.Uniform.HR


-- ===== HRE =====

namespace HochbaumShmoys.Uniform.HR

section dp
variable (N : ℕ) (βl πl : List ℚ)

abbrev SC : ℕ := slackCap N πl.length
def ST : List (List ℕ) := allSt (numClasses N) πl.length (SC N πl)
def biL (t : ℕ) : ℕ := iiQ N (βl.getD t 1)
def bL (t : ℕ) : ℚ := βl.getD t 0
def initL : List ℕ :=
  (List.range (numClasses N)).map (pcL N πl 0) ++ (List.range (numClasses N)).map (pcL N πl 1) ++
    [0, 0, 0]
def cfgNext (acc : List (List ℕ)) (t : ℕ) : List (List ℕ) :=
  (ST N πl).filter (fun v => acc.any (fun u => cfgL N (SC N πl) (biL N βl t) (bL βl t) u v))
def updNext (F : List (List ℕ)) (t : ℕ) : List (List ℕ) :=
  (ST N πl).filter (fun v => F.any (fun u =>
    okS N πl (biL N βl t) (biL N βl (t + 1) - biL N βl t) u &&
      decide (valS N πl (SC N πl) (biL N βl t) (biL N βl (t + 1) - biL N βl t) u = v)))
def stepL (acc : List (List ℕ)) (t : ℕ) : List (List ℕ) :=
  if biL N βl (t + 1) = biL N βl t then cfgNext N βl πl acc t
  else updNext N βl πl (cfgNext N βl πl acc t) t
def PS (t : ℕ) : List (List ℕ) := (List.range t).foldl (stepL N βl πl) [initL N πl]
def Rfun : Bool :=
  (cfgNext N βl πl (PS N βl πl (βl.length - 1)) (βl.length - 1)).any
    (fun u => okN N πl (biL N βl (βl.length - 1)) u)

abbrev βR : Fin βl.length → ℝ := fun t => ((βl[t] : ℚ) : ℝ)
abbrev πR : Fin πl.length → ℝ := fun j => ((πl[j] : ℚ) : ℝ)

theorem PS_succ (t : ℕ) : PS N βl πl (t + 1) = stepL N βl πl (PS N βl πl t) t := by
  unfold PS; rw [List.range_succ, List.foldl_append]; rfl

theorem mem_ST_enc (u : StateVector N πl.length) : enc u ∈ ST N πl := (mem_allSt _).mpr ⟨u, rfl⟩

theorem cfgNext_enc (acc : List (List ℕ)) (t : ℕ) : ∀ l ∈ cfgNext N βl πl acc t,
    ∃ u : StateVector N πl.length, enc u = l := by
  intro l hl; exact (mem_allSt l).mp (List.mem_filter.mp hl).1

theorem updNext_enc (F : List (List ℕ)) (t : ℕ) : ∀ l ∈ updNext N βl πl F t,
    ∃ u : StateVector N πl.length, enc u = l := by
  intro l hl; exact (mem_allSt l).mp (List.mem_filter.mp hl).1

variable (hN : 2 ≤ N) (hβ : ∀ t : Fin βl.length, 0 < βl[t]) (hπ : ∀ j : Fin πl.length, 0 < πl[j])
include hN

omit hπ in
include hβ in
theorem bi_eq (t : Fin βl.length) : binInterval N (βR βl) t = biL N βl t := by
  unfold binInterval biL
  rw [List.getD_eq_getElem _ _ t.2]
  exact ii_eq N hN _ (hβ t)

omit hβ in
include hπ in
theorem initL_eq : initL N πl = enc (initialState N (πR πl)) := by
  unfold initL enc initialState
  congr 2
  · apply List.ext_getElem (by simp); intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (pc_eq N πl hN hπ 0 i).symm
  · apply List.ext_getElem (by simp); intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (pc_eq N πl hN hπ 1 i).symm

omit hπ in
include hβ in
theorem cfgNext_spec (acc : List (List ℕ)) (hacc : ∀ l ∈ acc, ∃ u : StateVector N πl.length, enc u = l)
    (t : ℕ) (ht : t < βl.length) (v : StateVector N πl.length) :
    enc v ∈ cfgNext N βl πl acc t ↔ ∃ u, enc u ∈ acc ∧
      IsConfigArc N (binInterval N (βR βl) ⟨t, ht⟩) (βR βl ⟨t, ht⟩) u v := by
  unfold cfgNext
  rw [List.mem_filter, List.any_eq_true]
  simp only [mem_ST_enc, true_and]
  rw [bi_eq N βl hN hβ ⟨t, ht⟩]
  have hb : (βR βl ⟨t, ht⟩) = ((bL βl t : ℚ) : ℝ) := by
    simp only [bL, βR, List.getD_eq_getElem _ _ ht, Fin.getElem_fin]
  rw [hb]
  constructor
  · rintro ⟨l, hl, hc⟩
    obtain ⟨u, rfl⟩ := hacc l hl
    exact ⟨u, hl, (cfg_spec hN _ _ u v).mp hc⟩
  · rintro ⟨u, hu, hc⟩
    exact ⟨enc u, hu, (cfg_spec hN _ _ u v).mpr hc⟩

include hβ hπ in
theorem updNext_spec (F : List (List ℕ)) (hF : ∀ l ∈ F, ∃ u : StateVector N πl.length, enc u = l)
    (t : ℕ) (ht : t + 1 < βl.length) (v : StateVector N πl.length) :
    enc v ∈ updNext N βl πl F t ↔ ∃ u, enc u ∈ F ∧
      update N (πR πl) (binInterval N (βR βl) ⟨t, by omega⟩)
        (some (binInterval N (βR βl) ⟨t + 1, ht⟩ - binInterval N (βR βl) ⟨t, by omega⟩)) u = some v := by
  unfold updNext
  rw [List.mem_filter, List.any_eq_true]
  simp only [mem_ST_enc, true_and, Bool.and_eq_true, decide_eq_true_eq]
  rw [bi_eq N βl hN hβ ⟨t, by omega⟩, bi_eq N βl hN hβ ⟨t + 1, ht⟩]
  constructor
  · rintro ⟨l, hl, hc⟩
    obtain ⟨u, rfl⟩ := hF l hl
    exact ⟨u, hl, (upd_some_spec N πl hN hπ _ _ u v).mpr hc⟩
  · rintro ⟨u, hu, hc⟩
    exact ⟨enc u, hu, (upd_some_spec N πl hN hπ _ _ u v).mp hc⟩

include hβ hπ in
theorem PS_spec (t : ℕ) (ht : t < βl.length) :
    (∀ l ∈ PS N βl πl t, ∃ u : StateVector N πl.length, enc u = l) ∧
      ∀ u : StateVector N πl.length,
        enc u ∈ PS N βl πl t ↔ Reach N (βR βl) (πR πl) (by omega) (.pre ⟨t, ht⟩ u) := by
  induction t with
  | zero =>
    have h0 : PS N βl πl 0 = [initL N πl] := rfl
    rw [h0, initL_eq N πl hN hπ]
    refine ⟨fun l hl => ⟨_, (List.mem_singleton.mp hl).symm⟩, fun u => ?_⟩
    rw [List.mem_singleton, reach_pre0]
    exact ⟨fun h => enc_inj h, fun h => by rw [h]⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [PS_succ]
    unfold stepL
    by_cases hsame : biL N βl (t + 1) = biL N βl t
    · rw [if_pos hsame]
      refine ⟨cfgNext_enc N βl πl _ t, fun v => ?_⟩
      rw [cfgNext_spec N βl πl hN hβ _ ih1 t (by omega), reach_pre_succ]
      have hs : binInterval N (βR βl) ⟨t + 1, ht⟩ = binInterval N (βR βl) ⟨t, by omega⟩ := by
        rw [bi_eq N βl hN hβ, bi_eq N βl hN hβ]; exact hsame
      have hnl : ¬ IsLastOfStage N (βR βl) ⟨t, by omega⟩ := fun h => h ht hs
      simp only [hs, hnl, true_and, false_and, or_false]
      constructor
      · rintro ⟨u, hu, hc⟩; exact ⟨u, (ih2 u).mp hu, hc⟩
      · rintro ⟨u, hu, hc⟩; exact ⟨u, (ih2 u).mpr hu, hc⟩
    · rw [if_neg hsame]
      refine ⟨updNext_enc N βl πl _ t, fun v => ?_⟩
      rw [updNext_spec N βl πl hN hβ hπ _ (cfgNext_enc N βl πl _ t) t ht, reach_pre_succ]
      have hs : binInterval N (βR βl) ⟨t + 1, ht⟩ ≠ binInterval N (βR βl) ⟨t, by omega⟩ := by
        rw [bi_eq N βl hN hβ, bi_eq N βl hN hβ]; exact hsame
      have hl : IsLastOfStage N (βR βl) ⟨t, by omega⟩ := fun _ => hs
      simp only [hs, hl, true_and, false_and, false_or]
      constructor
      · rintro ⟨w, hw, hu⟩
        refine ⟨w, (reach_fin N _ _ _ _ w).mpr ⟨hl, ?_⟩, hu⟩
        obtain ⟨u, hu1, hu2⟩ := (cfgNext_spec N βl πl hN hβ _ ih1 t (by omega) w).mp hw
        exact ⟨u, (ih2 u).mp hu1, hu2⟩
      · rintro ⟨w, hw, hu⟩
        refine ⟨w, ?_, hu⟩
        obtain ⟨-, u, hu1, hu2⟩ := (reach_fin N _ _ _ _ w).mp hw
        exact (cfgNext_spec N βl πl hN hβ _ ih1 t (by omega) w).mpr ⟨u, (ih2 u).mpr hu1, hu2⟩

include hβ hπ in
theorem Rfun_spec (hm : 0 < βl.length) :
    Rfun N βl πl = true ↔ Reach N (βR βl) (πR πl) hm .success := by
  obtain ⟨h1, h2⟩ := PS_spec N βl πl hN hβ hπ (βl.length - 1) (by omega)
  unfold Rfun
  rw [List.any_eq_true, reach_success]
  constructor
  · rintro ⟨l, hl, hok⟩
    obtain ⟨w, rfl⟩ := cfgNext_enc N βl πl _ _ l hl
    refine ⟨⟨βl.length - 1, by omega⟩, w, by simp; omega, ?_, ?_⟩
    · rw [reach_fin]
      refine ⟨fun h => by simp at h; omega, ?_⟩
      obtain ⟨u, hu1, hu2⟩ := (cfgNext_spec N βl πl hN hβ _ h1 _ (by omega) w).mp hl
      exact ⟨u, (h2 u).mp hu1, hu2⟩
    · rw [upd_none_spec N πl hN hπ, bi_eq N βl hN hβ]; exact hok
  · rintro ⟨t, w, ht, hw, hok⟩
    obtain ⟨t, htl⟩ := t
    simp only at ht
    obtain rfl : t = βl.length - 1 := by omega
    refine ⟨enc w, ?_, ?_⟩
    · obtain ⟨-, u, hu1, hu2⟩ := (reach_fin N _ _ _ _ w).mp hw
      exact (cfgNext_spec N βl πl hN hβ _ h1 _ (by omega) w).mpr ⟨u, (h2 u).mpr hu1, hu2⟩
    · rw [upd_none_spec N πl hN hπ, bi_eq N βl hN hβ] at hok; exact hok
end dp

end HochbaumShmoys.Uniform.HR


-- ===== HRF =====

open Turing.MultiTapeTM

namespace HochbaumShmoys.Uniform.HR

local notation "CT" => ComputableTidilyInPolyTime
local notation "ER" => Encoding.encRat
local notation "EL" => encList Encoding.encRat

section helpers
variable {γ : Type} {input : γ ↪ List Bool}

@[fun_prop] theorem divQ {f g : γ → ℚ} (hf : CT f input ER) (hg : CT g input ER) :
    CT (fun a => f a / g a) input ER :=
  (ComputableInPolyTime.rat_div' hf.computableInPolyTime hg.computableInPolyTime).tidy
@[fun_prop] theorem mulQ {f g : γ → ℚ} (hf : CT f input ER) (hg : CT g input ER) :
    CT (fun a => f a * g a) input ER :=
  (ComputableInPolyTime.rat_mul' hf.computableInPolyTime hg.computableInPolyTime).tidy
@[fun_prop] theorem addQ {f g : γ → ℚ} (hf : CT f input ER) (hg : CT g input ER) :
    CT (fun a => f a + g a) input ER :=
  (ComputableInPolyTime.rat_add' hf.computableInPolyTime hg.computableInPolyTime).tidy
@[fun_prop] theorem subQ {f g : γ → ℚ} (hf : CT f input ER) (hg : CT g input ER) :
    CT (fun a => f a - g a) input ER :=
  (ComputableInPolyTime.rat_sub' hf.computableInPolyTime hg.computableInPolyTime).tidy
@[fun_prop] theorem leQ {f g : γ → ℚ} (hf : CT f input ER) (hg : CT g input ER) :
    CT (fun a => decide (f a ≤ g a)) input encBool :=
  (ComputableInPolyTime.rat_le' hf.computableInPolyTime hg.computableInPolyTime).tidy
@[fun_prop] theorem ltQ {f g : γ → ℚ} (hf : CT f input ER) (hg : CT g input ER) :
    CT (fun a => decide (f a < g a)) input encBool :=
  (ComputableInPolyTime.rat_lt' hf.computableInPolyTime hg.computableInPolyTime).tidy
@[fun_prop] theorem sumQ {f : γ → List ℚ} (hf : CT f input EL) :
    CT (fun a => (f a).sum) input ER :=
  (ComputableInPolyTime.rat_sum' hf.computableInPolyTime).tidy
@[fun_prop] theorem prodQ {f : γ → List ℚ} (hf : CT f input EL) :
    CT (fun a => (f a).prod) input ER :=
  (ComputableInPolyTime.rat_prod' hf.computableInPolyTime).tidy
@[fun_prop] theorem natQ {f : γ → ℕ} (hf : CT f input encUnary) :
    CT (fun a => (f a : ℚ)) input ER :=
  (ComputableInPolyTime.rat_natCast'
    (ComputableTidilyInPolyTime.unary_to_binary.comp hf).computableInPolyTime).tidy
@[fun_prop] theorem intQ {f : γ → ℤ} (hf : CT f input encIntBin) :
    CT (fun a => (f a : ℚ)) input ER :=
  (ComputableInPolyTime.rat_intCast' hf.computableInPolyTime).tidy
@[fun_prop] theorem floorQ {f : γ → ℚ} (hf : CT f input ER) :
    CT (fun a => ⌊f a⌋) input encIntBin :=
  (ComputableInPolyTime.rat_floor' hf.computableInPolyTime).tidy
@[fun_prop] theorem natFloorQ {f : γ → ℚ} (hf : CT f input ER) :
    CT (fun a => ⌊f a⌋₊) input encNat := by
  have : (fun a => ⌊f a⌋₊) = fun a => (⌊f a⌋).toNat := funext fun a => (Int.floor_toNat _).symm
  rw [this]; exact ComputableTidilyInPolyTime.intBin_toNat.comp (floorQ hf)
@[fun_prop] theorem natCeilQ {f : γ → ℚ} (hf : CT f input ER) :
    CT (fun a => ⌈f a⌉₊) input encNat := by
  have : (fun a => ⌈f a⌉₊) = fun a => (-⌊-f a⌋).toNat := by
    funext a; rw [← Int.ceil_toNat, Int.floor_neg, neg_neg]
  rw [this]
  exact ComputableTidilyInPolyTime.intBin_toNat.comp (ComputableTidilyInPolyTime.intBin_neg.comp
    (floorQ ((ComputableInPolyTime.rat_neg' hf.computableInPolyTime).tidy)))
@[fun_prop] theorem addU {f g : γ → ℕ} (hf : CT f input encUnary) (hg : CT g input encUnary) :
    CT (fun a => f a + g a) input encUnary := ComputableTidilyInPolyTime.unary_add.comp (hf.prod hg)
@[fun_prop] theorem subU {f g : γ → ℕ} (hf : CT f input encUnary) (hg : CT g input encUnary) :
    CT (fun a => f a - g a) input encUnary := ComputableTidilyInPolyTime.unary_sub.comp (hf.prod hg)
@[fun_prop] theorem mulU {f g : γ → ℕ} (hf : CT f input encUnary) (hg : CT g input encUnary) :
    CT (fun a => f a * g a) input encUnary := ComputableTidilyInPolyTime.unary_mul.comp (hf.prod hg)
@[fun_prop] theorem toBin {f : γ → ℕ} (hf : CT f input encUnary) : CT (fun a => f a) input encNat :=
  ComputableTidilyInPolyTime.unary_to_binary.comp hf
@[fun_prop] theorem addB {f g : γ → ℕ} (hf : CT f input encNat) (hg : CT g input encNat) :
    CT (fun a => f a + g a) input encNat := ComputableTidilyInPolyTime.binary_add' hf hg
@[fun_prop] theorem subB {f g : γ → ℕ} (hf : CT f input encNat) (hg : CT g input encNat) :
    CT (fun a => f a - g a) input encNat := ComputableTidilyInPolyTime.binary_sub' hf hg
theorem minUB {f g : γ → ℕ} (hf : CT f input encUnary) (hg : CT g input encNat) :
    CT (fun a => min (f a) (g a)) input encUnary :=
  (ComputableInPolyTime.binary_min_unary' hf.computableInPolyTime hg.computableInPolyTime).tidy
theorem eqU {f g : γ → ℕ} (hf : CT f input encUnary) (hg : CT g input encUnary) :
    CT (fun a => decide (f a = g a)) input encBool :=
  (ComputableInPolyTime.decide_eq' hf.computableInPolyTime hg.computableInPolyTime).tidy
theorem eqB {f g : γ → ℕ} (hf : CT f input encNat) (hg : CT g input encNat) :
    CT (fun a => decide (f a = g a)) input encBool :=
  (ComputableInPolyTime.decide_eq' hf.computableInPolyTime hg.computableInPolyTime).tidy
theorem eqQ {f g : γ → ℚ} (hf : CT f input ER) (hg : CT g input ER) :
    CT (fun a => decide (f a = g a)) input encBool :=
  (ComputableInPolyTime.decide_eq' hf.computableInPolyTime hg.computableInPolyTime).tidy
theorem eqLU {f g : γ → List ℕ} (hf : CT f input (encList encUnary)) (hg : CT g input (encList encUnary)) :
    CT (fun a => decide (f a = g a)) input encBool :=
  (ComputableInPolyTime.decide_eq' hf.computableInPolyTime hg.computableInPolyTime).tidy
@[fun_prop] theorem leU {f g : γ → ℕ} (hf : CT f input encUnary) (hg : CT g input encUnary) :
    CT (fun a => decide (f a ≤ g a)) input encBool := ComputableTidilyInPolyTime.unary_le' hf hg
@[fun_prop] theorem ltU {f g : γ → ℕ} (hf : CT f input encUnary) (hg : CT g input encUnary) :
    CT (fun a => decide (f a < g a)) input encBool := ComputableTidilyInPolyTime.unary_lt' hf hg
theorem orB {f g : γ → Bool} (hf : CT f input encBool) (hg : CT g input encBool) :
    CT (fun a => f a || g a) input encBool := ComputableTidilyInPolyTime.bool_or.comp (hf.prod hg)
theorem iteC {β : Type} {encB : β ↪ List Bool} {c : γ → Bool} {f g : γ → β}
    (hc : CT c input encBool) (hf : CT f input encB) (hg : CT g input encB) :
    CT (fun x => if c x = true then f x else g x) input encB :=
  ComputableTidilyInPolyTime.ite' hc hf hg
theorem iteP {β : Type} {encB : β ↪ List Bool} {p : γ → Prop} [DecidablePred p] {f g : γ → β}
    (hc : CT (fun x => decide (p x)) input encBool) (hf : CT f input encB) (hg : CT g input encB) :
    CT (fun x => if p x then f x else g x) input encB := by
  have := ComputableTidilyInPolyTime.ite' hc hf hg
  simpa using this
@[fun_prop] theorem lenL {α : Type} {encA : α ↪ List Bool} {f : γ → List α} (hf : CT f input (encList encA)) :
    CT (fun a => (f a).length) input encUnary := (ComputableTidilyInPolyTime.length encA).comp hf
theorem getDT {α : Type} {encA : α ↪ List Bool} {l : γ → List α} {i : γ → ℕ} (d : α)
    (hl : CT l input (encList encA)) (hi : CT i input encUnary) :
    CT (fun a => (l a).getD (i a) d) input encA := by
  have : (fun a => (l a).getD (i a) d) = fun a => ((l a).drop (i a)).headD d := by
    funext a; generalize l a = L; generalize i a = I
    induction L generalizing I with
    | nil => simp
    | cons x L ih => cases I <;> simp
  rw [this]
  exact ComputableTidilyInPolyTime.listHeadDWithInput d (ComputableTidilyInPolyTime.listDropWithInput hl hi)
theorem powQ (c : ℚ) {e : γ → ℕ} (he : CT e input encUnary) : CT (fun a => c ^ (e a)) input ER := by
  have : (fun a => c ^ (e a)) = fun a => (List.replicate (e a) c).prod := by
    funext a; rw [List.prod_replicate]
  rw [this]
  exact prodQ (ComputableTidilyInPolyTime.replicate he (ComputableTidilyInPolyTime.const _))
end helpers


local notation "LU" => encList encUnary

section ops
variable (N : ℕ) {γ : Type} {input : γ ↪ List Bool}

theorem fstT {β : Type} {encB : β ↪ List Bool} {f : γ → β} (hf : CT f input encB) :
    CT (fun p : γ × ℕ => f p.1) (encPair input encUnary) encB :=
  hf.comp (ComputableTidilyInPolyTime.fst input encUnary)
theorem sndT : CT (fun p : γ × ℕ => p.2) (encPair input encUnary) encUnary :=
  ComputableTidilyInPolyTime.snd input encUnary
theorem fstQ {β : Type} {encB : β ↪ List Bool} {f : γ → β} (hf : CT f input encB) :
    CT (fun p : γ × ℚ => f p.1) (encPair input ER) encB :=
  hf.comp (ComputableTidilyInPolyTime.fst input ER)
theorem sndQ : CT (fun p : γ × ℚ => p.2) (encPair input ER) ER :=
  ComputableTidilyInPolyTime.snd input ER

theorem iiQT {x : γ → ℚ} (hx : CT x input ER) : CT (fun a => iiQ N (x a)) input encUnary := by
  unfold iiQ
  apply lenL
  apply ComputableTidilyInPolyTime.filterWithInput
  · apply ComputableTidilyInPolyTime.range.comp
    apply addU _ (ComputableTidilyInPolyTime.const 1)
    exact ComputableTidilyInPolyTime.binary_log_two.comp
      (ComputableInPolyTime.rat_den' hx.computableInPolyTime).tidy
  · exact leQ (fstT hx) (powQ _ (addU sndT (ComputableTidilyInPolyTime.const 1)))

theorem rcNT {x : γ → ℚ} (hx : CT x input ER) : CT (fun a => rcN N (x a)) input encNat := by
  unfold rcN
  exact subB (natFloorQ (mulQ hx (powQ _ (addU (iiQT N hx) (ComputableTidilyInPolyTime.const 2)))))
    (ComputableTidilyInPolyTime.const N)

theorem rdQT {x : γ → ℚ} (hx : CT x input ER) : CT (fun a => rdQ N (x a)) input ER := by
  unfold rdQ
  exact mulQ (intQ (floorQ (mulQ hx (powQ _ (addU (iiQT N hx) (ComputableTidilyInPolyTime.const 2))))))
    (powQ _ (addU (iiQT N hx) (ComputableTidilyInPolyTime.const 2)))

theorem csQT {k c : γ → ℕ} (hk : CT k input encUnary) (hc : CT c input encUnary) :
    CT (fun a => csQ N (k a) (c a)) input ER := by
  unfold csQ
  exact mulQ (addQ (ComputableTidilyInPolyTime.const _) (natQ hc))
    (powQ _ (addU hk (ComputableTidilyInPolyTime.const 2)))

theorem dqT {e : γ → ℕ} (he : CT e input encUnary) : CT (fun a => dq N (e a)) input ER := by
  unfold dq; exact powQ _ he

theorem pcLT {πl : γ → List ℚ} (hπ : CT πl input EL) {k c : γ → ℕ} (hk : CT k input encUnary)
    (hc : CT c input encUnary) : CT (fun a => pcL N (πl a) (k a) (c a)) input encUnary := by
  unfold pcL
  apply lenL
  apply ComputableTidilyInPolyTime.filterWithInput hπ
  exact ComputableTidilyInPolyTime.bool_and' (eqU (iiQT N sndQ) (fstQ hk))
    (eqB (rcNT N sndQ) (toBin (fstQ hc)))

theorem gLT {l : γ → List ℕ} {c : γ → ℕ} (hl : CT l input LU) (hc : CT c input encUnary) :
    CT (fun a => gL (l a) (c a)) input encUnary := by
  unfold gL; exact getDT 0 hl hc
theorem gMT {l : γ → List ℕ} {c : γ → ℕ} (hl : CT l input LU) (hc : CT c input encUnary) :
    CT (fun a => gM (numClasses N) (l a) (c a)) input encUnary := by
  unfold gM; exact getDT 0 hl (addU (ComputableTidilyInPolyTime.const _) hc)
theorem gTT {l : γ → List ℕ} (hl : CT l input LU) (i : ℕ) :
    CT (fun a => gT (numClasses N) (l a) i) input encUnary := by
  unfold gT; exact getDT 0 hl (ComputableTidilyInPolyTime.const _)

theorem rangeC : CT (fun _ : γ => List.range (numClasses N)) input LU :=
  ComputableTidilyInPolyTime.const _

theorem cfgSizeLT {k : γ → ℕ} {ul vl : γ → List ℕ} (hk : CT k input encUnary) (hu : CT ul input LU)
    (hv : CT vl input LU) : CT (fun a => cfgSizeL N (k a) (ul a) (vl a)) input ER := by
  unfold cfgSizeL
  apply addQ
  · apply sumQ
    apply ComputableTidilyInPolyTime.mapWithInput (rangeC N)
    exact mulQ (natQ (subU (gLT (fstT hu) sndT) (gLT (fstT hv) sndT))) (csQT N (fstT hk) sndT)
  · apply sumQ
    apply ComputableTidilyInPolyTime.mapWithInput (rangeC N)
    exact mulQ (natQ (subU (gMT N (fstT hu) sndT) (gMT N (fstT hv) sndT)))
      (csQT N (addU (fstT hk) (ComputableTidilyInPolyTime.const 1)) sndT)

theorem cfgLT {S k : γ → ℕ} {b : γ → ℚ} {ul vl : γ → List ℕ} (hS : CT S input encUnary)
    (hk : CT k input encUnary) (hb : CT b input ER) (hu : CT ul input LU) (hv : CT vl input LU) :
    CT (fun a => cfgL N (S a) (k a) (b a) (ul a) (vl a)) input encBool := by
  unfold cfgL
  refine ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.bool_and'
    (ComputableTidilyInPolyTime.bool_and' (ComputableTidilyInPolyTime.bool_and'
      (ComputableTidilyInPolyTime.bool_and' ?_ ?_) ?_) ?_) ?_) ?_
  · exact ComputableTidilyInPolyTime.allWithInput (rangeC N) (leU (gLT (fstT hv) sndT) (gLT (fstT hu) sndT))
  · exact ComputableTidilyInPolyTime.allWithInput (rangeC N)
      (leU (gMT N (fstT hv) sndT) (gMT N (fstT hu) sndT))
  · exact eqU (gTT N hv 0) (gTT N hu 0)
  · exact eqU (gTT N hv 1) (gTT N hu 1)
  · exact leQ (cfgSizeLT N hk hu hv) hb
  · apply eqU (gTT N hv 2)
    have h := minUB hS (addB (toBin (gTT N hu 2))
      (natCeilQ (mulQ (subQ hb (cfgSizeLT N hk hu hv)) (powQ (N : ℚ) (addU hk (ComputableTidilyInPolyTime.const 4))))))
    simpa only [min_comm] using h

section upd
variable {πl : γ → List ℚ} {k q S : γ → ℕ} {ul : γ → List ℕ}
  (hπ : CT πl input EL) (hk : CT k input encUnary) (hq : CT q input encUnary) (hS : CT S input encUnary)
  (hu : CT ul input LU)

include hk hu in
theorem W1LT : CT (fun a => W1L N (k a) (ul a)) input ER := by
  unfold W1L sumLQ
  refine subQ (mulQ (natQ (gTT N hu 0)) (dqT N (addU hk (ComputableTidilyInPolyTime.const 2)))) ?_
  apply sumQ
  apply ComputableTidilyInPolyTime.mapWithInput (rangeC N)
  exact mulQ (natQ (gLT (fstT hu) sndT)) (csQT N (fstT hk) sndT)

include hk hu in
theorem W2LT : CT (fun a => W2L N (k a) (ul a)) input ER := by
  unfold W2L sumMQ
  refine subQ (addQ (W1LT N hk hu) (mulQ (natQ (gTT N hu 1))
    (dqT N (addU hk (ComputableTidilyInPolyTime.const 3))))) ?_
  apply sumQ
  apply ComputableTidilyInPolyTime.mapWithInput (rangeC N)
  exact mulQ (natQ (gMT N (fstT hu) sndT)) (csQT N (addU (fstT hk) (ComputableTidilyInPolyTime.const 1)) sndT)

include hπ hk hq in
theorem restST : CT (fun a => restS N (πl a) (k a) (q a)) input ER := by
  unfold restS
  apply sumQ
  apply ComputableTidilyInPolyTime.mapWithInput _ (rdQT N sndQ)
  apply ComputableTidilyInPolyTime.filterWithInput hπ
  exact ComputableTidilyInPolyTime.bool_and'
    (leU (addU (fstQ hk) (ComputableTidilyInPolyTime.const 2)) (iiQT N sndQ))
    (ltU (iiQT N sndQ) (addU (fstQ hk) (fstQ hq)))

include hπ hk in
theorem restNT : CT (fun a => restN N (πl a) (k a)) input ER := by
  unfold restN
  apply sumQ
  apply ComputableTidilyInPolyTime.mapWithInput _ (rdQT N sndQ)
  apply ComputableTidilyInPolyTime.filterWithInput hπ
  exact leU (addU (fstQ hk) (ComputableTidilyInPolyTime.const 2)) (iiQT N sndQ)

include hπ hk hq hu in
theorem W3ST : CT (fun a => W3S N (πl a) (k a) (q a) (ul a)) input ER := by
  unfold W3S
  exact subQ (addQ (W2LT N hk hu) (mulQ (natQ (gTT N hu 2))
    (dqT N (addU hk (ComputableTidilyInPolyTime.const 4))))) (restST N hπ hk hq)

include hπ hk hu in
theorem W3NT : CT (fun a => W3N N (πl a) (k a) (ul a)) input ER := by
  unfold W3N
  exact subQ (addQ (W2LT N hk hu) (mulQ (natQ (gTT N hu 2))
    (dqT N (addU hk (ComputableTidilyInPolyTime.const 4))))) (restNT N hπ hk)

include hπ hk hq hu in
theorem okST : CT (fun a => okS N (πl a) (k a) (q a) (ul a)) input encBool := by
  unfold okS
  have z : CT (fun _ : γ => (0 : ℚ)) input ER := ComputableTidilyInPolyTime.const 0
  apply ComputableTidilyInPolyTime.bool_not.comp
  refine orB (orB
    (ltQ (W1LT N hk hu) z) (ComputableTidilyInPolyTime.bool_and'
      (leU (ComputableTidilyInPolyTime.const 2) hq) (ltQ (W2LT N hk hu) z)))
    (ComputableTidilyInPolyTime.bool_and' (leU (ComputableTidilyInPolyTime.const 3) hq)
      (ltQ (W3ST N hπ hk hq hu) z))

include hπ hk hu in
theorem okNT : CT (fun a => okN N (πl a) (k a) (ul a)) input encBool := by
  unfold okN
  have z : CT (fun _ : γ => (0 : ℚ)) input ER := ComputableTidilyInPolyTime.const 0
  apply ComputableTidilyInPolyTime.bool_not.comp
  exact orB (orB
    (ltQ (W1LT N hk hu) z) (ltQ (W2LT N hk hu) z)) (ltQ (W3NT N hπ hk hu) z)

include hπ hk hq hu in
theorem v1LT : CT (fun a => v1L N (πl a) (k a) (q a) (ul a)) input encNat := by
  unfold v1L
  apply natFloorQ
  apply mulQ _ (powQ (N : ℚ) (addU (addU hk hq) (ComputableTidilyInPolyTime.const 2)))
  exact iteP (leU hq (ComputableTidilyInPolyTime.const 1)) (W1LT N hk hu)
    (iteP (eqU hq (ComputableTidilyInPolyTime.const 2)) (W2LT N hk hu) (W3ST N hπ hk hq hu))

include hπ hk hq hS hu in
theorem valST : CT (fun a => valS N (πl a) (S a) (k a) (q a) (ul a)) input LU := by
  unfold valS
  have hv1 := v1LT N hπ hk hq hu
  refine ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.listAppend' ?_ ?_) ?_
  · apply iteP (leU hq (ComputableTidilyInPolyTime.const 1))
    · exact ComputableTidilyInPolyTime.mapWithInput (rangeC N) (gMT N (fstT hu) sndT)
    · exact ComputableTidilyInPolyTime.mapWithInput (rangeC N) (pcLT N (fstT hπ) (addU (fstT hk) (fstT hq)) sndT)
  · exact ComputableTidilyInPolyTime.mapWithInput (rangeC N)
      (pcLT N (fstT hπ) (addU (addU (fstT hk) (fstT hq)) (ComputableTidilyInPolyTime.const 1)) sndT)
  · refine ComputableTidilyInPolyTime.cons' ?_ (ComputableTidilyInPolyTime.cons' ?_
      (ComputableTidilyInPolyTime.cons' (ComputableTidilyInPolyTime.const 0) (ComputableTidilyInPolyTime.const [])))
    · have h := minUB hS (iteP (leU hq (ComputableTidilyInPolyTime.const 1)) (addB hv1 (toBin (gTT N hu 1)))
        (iteP (eqU hq (ComputableTidilyInPolyTime.const 2)) (addB hv1 (toBin (gTT N hu 2))) hv1))
      simpa only [min_comm] using h
    · have h := minUB hS (toBin (iteP (leU hq (ComputableTidilyInPolyTime.const 1)) (gTT N hu 2)
        (ComputableTidilyInPolyTime.const 0)))
      simpa only [min_comm] using h
end upd
end ops

end HochbaumShmoys.Uniform.HR


-- ===== HRG =====

open Turing.MultiTapeTM

namespace HochbaumShmoys.Uniform.HR

local notation "CT" => ComputableTidilyInPolyTime
local notation "ER" => Encoding.encRat
local notation "EL" => encList Encoding.encRat
local notation "LU" => encList encUnary
local notation "LLU" => encList (encList encUnary)

theorem allDT : ∀ (d : ℕ) {γ : Type} {input : γ ↪ List Bool} {b : γ → ℕ} (_ : CT b input encUnary),
    CT (fun a => allD d (b a)) input LLU := by
  intro d
  induction d with
  | zero => intro γ input b _; exact ComputableTidilyInPolyTime.const _
  | succ d ih =>
    intro γ input b hb
    show CT (fun a => (List.range (b a)).flatMap (fun x => (allD d (b a)).map (fun l => x :: l))) input LLU
    apply ComputableTidilyInPolyTime.flatMapWithInput (ComputableTidilyInPolyTime.range.comp hb)
    apply ComputableTidilyInPolyTime.mapWithInput (ih (fstT hb))
    exact ComputableTidilyInPolyTime.cons' (by fun_prop) (by fun_prop)

theorem allStT {γ : Type} {input : γ ↪ List Bool} (C : ℕ) {n S : γ → ℕ} (hn : CT n input encUnary)
    (hS : CT S input encUnary) : CT (fun a => allSt C (n a) (S a)) input LLU := by
  unfold allSt
  have hn1 := addU hn (ComputableTidilyInPolyTime.const 1)
  have hS1 := addU hS (ComputableTidilyInPolyTime.const 1)
  apply ComputableTidilyInPolyTime.flatMapWithInput (allDT C hn1)
  apply ComputableTidilyInPolyTime.flatMapWithInput (allDT C (hn1.comp (by fun_prop)))
  apply ComputableTidilyInPolyTime.mapWithInput (allDT 3 (hS1.comp (by fun_prop)))
  exact ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.listAppend' (by fun_prop)
    (by fun_prop)) (by fun_prop)

section dp
variable (N : ℕ) {γ : Type} {input : γ ↪ List Bool} {βl πl : γ → List ℚ}
  (hβ : CT βl input EL) (hπ : CT πl input EL)

include hπ in
theorem SCT : CT (fun a => SC N (πl a)) input encUnary := by
  unfold SC slackCap
  exact addU (mulU (lenL hπ) (ComputableTidilyInPolyTime.const _)) (ComputableTidilyInPolyTime.const 1)

include hπ in
theorem STT : CT (fun a => ST N (πl a)) input LLU := by
  unfold ST
  exact allStT _ (lenL hπ) (SCT N hπ)

include hβ in
theorem biLT {t : γ → ℕ} (ht : CT t input encUnary) : CT (fun a => biL N (βl a) (t a)) input encUnary := by
  unfold biL; exact iiQT N (getDT 1 hβ ht)

include hβ in
theorem bLT {t : γ → ℕ} (ht : CT t input encUnary) : CT (fun a => bL (βl a) (t a)) input ER := by
  unfold bL; exact getDT 0 hβ ht

include hπ in
theorem initLT : CT (fun a => initL N (πl a)) input LU := by
  unfold initL
  refine ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.listAppend' ?_ ?_)
    (ComputableTidilyInPolyTime.const _)
  · exact ComputableTidilyInPolyTime.mapWithInput (rangeC N)
      (pcLT N (fstT hπ) (ComputableTidilyInPolyTime.const 0) sndT)
  · exact ComputableTidilyInPolyTime.mapWithInput (rangeC N)
      (pcLT N (fstT hπ) (ComputableTidilyInPolyTime.const 1) sndT)

include hβ hπ in
theorem cfgNextT {acc : γ → List (List ℕ)} {t : γ → ℕ} (hacc : CT acc input LLU)
    (ht : CT t input encUnary) : CT (fun a => cfgNext N (βl a) (πl a) (acc a) (t a)) input LLU := by
  unfold cfgNext
  apply ComputableTidilyInPolyTime.filterWithInput (STT N hπ)
  have h1 : CT (fun p : γ × List ℕ => p.1) (encPair input LU) input := by fun_prop
  apply ComputableTidilyInPolyTime.anyWithInput (hacc.comp h1)
  have h2 : CT (fun p : (γ × List ℕ) × List ℕ => p.1.1) (encPair (encPair input LU) LU) input := by fun_prop
  exact cfgLT N (SCT N (hπ.comp h2)) (biLT N (hβ.comp h2) (ht.comp h2)) (bLT (hβ.comp h2) (ht.comp h2))
    (by fun_prop) (by fun_prop)

include hβ hπ in
theorem updNextT {F : γ → List (List ℕ)} {t : γ → ℕ} (hF : CT F input LLU)
    (ht : CT t input encUnary) : CT (fun a => updNext N (βl a) (πl a) (F a) (t a)) input LLU := by
  unfold updNext
  apply ComputableTidilyInPolyTime.filterWithInput (STT N hπ)
  have h1 : CT (fun p : γ × List ℕ => p.1) (encPair input LU) input := by fun_prop
  apply ComputableTidilyInPolyTime.anyWithInput (hF.comp h1)
  have h2 : CT (fun p : (γ × List ℕ) × List ℕ => p.1.1) (encPair (encPair input LU) LU) input := by fun_prop
  have hk := biLT N (hβ.comp h2) (ht.comp h2)
  have hk1 := biLT N (hβ.comp h2) (addU (ht.comp h2) (ComputableTidilyInPolyTime.const 1))
  have hq := subU hk1 hk
  have hu : CT (fun p : (γ × List ℕ) × List ℕ => p.2) (encPair (encPair input LU) LU) LU := by fun_prop
  have hv : CT (fun p : (γ × List ℕ) × List ℕ => p.1.2) (encPair (encPair input LU) LU) LU := by fun_prop
  exact ComputableTidilyInPolyTime.bool_and' (okST N (hπ.comp h2) hk hq hu)
    (eqLU (valST N (hπ.comp h2) hk hq (SCT N (hπ.comp h2)) hu) hv)

include hβ hπ in
theorem stepLT {acc : γ → List (List ℕ)} {t : γ → ℕ} (hacc : CT acc input LLU)
    (ht : CT t input encUnary) : CT (fun a => stepL N (βl a) (πl a) (acc a) (t a)) input LLU := by
  unfold stepL
  exact iteP (eqU (biLT N hβ (addU ht (ComputableTidilyInPolyTime.const 1))) (biLT N hβ ht))
    (cfgNextT N hβ hπ hacc ht) (updNextT N hβ hπ (cfgNextT N hβ hπ hacc ht) ht)

omit hβ hπ in
theorem enc_sublist {l1 l2 : List (List ℕ)} (h : l1.Sublist l2) : (LLU l1).length ≤ (LLU l2).length := by
  show (List.flatMap (frame ∘ (encList encUnary)) l1).length ≤ (List.flatMap (frame ∘ (encList encUnary)) l2).length
  exact (h.flatMap _).length_le

omit hβ hπ in
theorem stepL_sub (bl pl : List ℚ) (acc : List (List ℕ)) (t : ℕ) :
    (stepL N bl pl acc t).Sublist (ST N pl) := by
  unfold stepL cfgNext updNext
  split_ifs <;> exact List.filter_sublist

include hβ hπ in
theorem PST {t : γ → ℕ} (ht : CT t input encUnary) :
    CT (fun a => PS N (βl a) (πl a) (t a)) input LLU := by
  unfold PS
  have h : CT (fun p : (γ × List (List ℕ)) × ℕ => p.1.1) (encPair (encPair input LLU) encUnary) input := by
    fun_prop
  have hstep : CT (fun p : (γ × List (List ℕ)) × ℕ => stepL N (βl p.1.1) (πl p.1.1) p.1.2 p.2)
      (encPair (encPair input LLU) encUnary) LLU :=
    stepLT N (hβ.comp h) (hπ.comp h) (by fun_prop) (by fun_prop)
  have hinit : CT (fun a => [initL N (πl a)]) input LLU :=
    ComputableTidilyInPolyTime.cons' (initLT N hπ) (ComputableTidilyInPolyTime.const [])
  have hg : ∀ (a : γ) (acc : List (List ℕ)) (x : ℕ), x ∈ List.range (t a) →
      (LLU (stepL N (βl a) (πl a) acc x)).length ≤ (LLU acc).length + (LLU (ST N (πl a))).length := by
    intro a acc x _
    have := enc_sublist (stepL_sub N (βl a) (πl a) acc x)
    omega
  exact ComputableTidilyInPolyTime.foldlWithInput_of_bounded_growth (γ := γ) (α := ℕ)
    (β := List (List ℕ)) (encIn := input) (encA := encUnary) (encB := LLU) (encL := LU)
    (list := fun a => List.range (t a)) (init := fun a => [initL N (πl a)])
    (step := fun a acc x => stepL N (βl a) (πl a) acc x)
    (growth := fun a => (LLU (ST N (πl a))).length) hinit
    ⟨ComputableTidilyInPolyTime.range.comp ht, hstep, inferInstance, inferInstance⟩
    ⟨(STT N hπ).polyBounded_length, hg⟩
end dp

theorem RfunT (N : ℕ) : CT (fun p : List ℚ × List ℚ => Rfun N p.1 p.2) (encPair EL EL) encBool := by
  unfold Rfun
  have hβ : CT (fun p : List ℚ × List ℚ => p.1) (encPair EL EL) EL := by fun_prop
  have hπ : CT (fun p : List ℚ × List ℚ => p.2) (encPair EL EL) EL := by fun_prop
  have hm := subU (lenL hβ) (ComputableTidilyInPolyTime.const 1)
  apply ComputableTidilyInPolyTime.anyWithInput (cfgNextT N hβ hπ (PST N hβ hπ hm) hm)
  have h1 : CT (fun p : (List ℚ × List ℚ) × List ℕ => p.1) (encPair (encPair EL EL) LU) (encPair EL EL) := by
    fun_prop
  exact okNT N (hπ.comp h1) (biLT N (hβ.comp h1) (hm.comp h1)) (by fun_prop)

section dummy


end dummy

end HochbaumShmoys.Uniform.HR


-- ===== HRH =====

open Turing.MultiTapeTM HochbaumShmoys.Uniform

theorem solution (N : ℕ) (hN : 2 ≤ N) :
    ∃ R : List ℚ × List ℚ → Bool,
      ComputableInPolyTime R (encPair (encList Encoding.encRat) (encList Encoding.encRat)) encBool ∧
      ∀ (β π : List ℚ) (hm : 0 < β.length),
        (∀ t t' : Fin β.length, t ≤ t' → β[t'] ≤ β[t]) → β[0]'hm = 1 →
        (∀ t : Fin β.length, 0 < β[t]) → (∀ j : Fin π.length, 0 < π[j] ∧ π[j] ≤ 1) →
        (R (β, π) = true ↔ Relation.ReflTransGen
          (Arc N (fun t : Fin β.length => ((β[t] : ℚ) : ℝ))
            (fun j : Fin π.length => ((π[j] : ℚ) : ℝ)))
          (initialNode N (fun j : Fin π.length => ((π[j] : ℚ) : ℝ)) hm) Node.success) := by
  refine ⟨fun p => HR.Rfun N p.1 p.2, (HR.RfunT N).computableInPolyTime, ?_⟩
  intro β π hm _ _ hpos hπ
  exact HR.Rfun_spec N β π hN hpos (fun j => (hπ j).1) hm


