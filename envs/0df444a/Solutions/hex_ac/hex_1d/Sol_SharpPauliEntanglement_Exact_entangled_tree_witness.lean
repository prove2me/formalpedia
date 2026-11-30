-- Prove2me | solution 1 for SharpPauliEntanglement.Exact.entangled_tree_witness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:34:46.140157+00:00
-- url     : https://prove2.me/submissions/26bbe8cb-16b9-4cd3-b998-9440bee02b57

import Definitions.hex_1a.hex_a1.Def_SharpPauliEntanglement_Exact_PauliLib2
import Definitions.hex_b3.hex_41.Def_SharpPauliEntanglement_Exact_TreeHamiltonian
import Theorems.hex_0b.hex_dd.Thm_SharpPauliEntanglement_Exact_threshold_params
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
namespace SPE_TW
open SharpPauliEntanglement.Exact
def edgeCount {b : ℕ} (U : Finset (List (Fin b))) : ℕ :=
  (U.filter (fun p => p ≠ [] ∧ p.dropLast ∈ U)).card
def treePoly (b h : ℕ) (s : ℝ) : ℝ :=
  ∑ U ∈ (completeTreeVertices b h).powerset, (-1 : ℝ) ^ (U.card + edgeCount U) * s ^ U.card
end SPE_TW

set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators
namespace SPE_TW
open SharpPauliEntanglement.Exact
theorem TN_mem_ctv {b h : ℕ} (p : List (Fin b)) :
    p ∈ completeTreeVertices b h ↔ p.length ≤ h := by
  unfold completeTreeVertices
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, f, rfl⟩
    simp only [List.length_ofFn]
    omega
  · intro hp
    exact ⟨p.length, by omega, p.get, List.ofFn_get p⟩
def TN_emb {b : ℕ} (f : Fin b → Finset (List (Fin b))) : Finset (List (Fin b)) :=
  Finset.univ.biUnion (fun a => (f a).image (List.cons a))
theorem TN_mem_emb {b : ℕ} (f : Fin b → Finset (List (Fin b))) (p : List (Fin b)) :
    p ∈ TN_emb f ↔ ∃ a q, q ∈ f a ∧ a :: q = p := by
  unfold TN_emb
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
theorem TN_cons_mem_emb {b : ℕ} (f : Fin b → Finset (List (Fin b))) (a : Fin b)
    (q : List (Fin b)) : a :: q ∈ TN_emb f ↔ q ∈ f a := by
  rw [TN_mem_emb]
  constructor
  · rintro ⟨a', q', hq', he⟩
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hq'
  · intro hq
    exact ⟨a, q, hq, rfl⟩
theorem TN_nil_not_mem_emb {b : ℕ} (f : Fin b → Finset (List (Fin b))) :
    ([] : List (Fin b)) ∉ TN_emb f := by
  rw [TN_mem_emb]
  rintro ⟨a, q, -, he⟩
  exact List.cons_ne_nil a q he
theorem TN_ctv_succ (b h : ℕ) :
    completeTreeVertices b (h + 1) =
      insert [] (TN_emb (fun _ => completeTreeVertices b h)) := by
  ext p
  rw [Finset.mem_insert, TN_mem_ctv]
  cases p with
  | nil => simp
  | cons a q =>
    rw [TN_cons_mem_emb, TN_mem_ctv]
    simp
def TN_eps {b : ℕ} (c : Bool) (U : Finset (List (Fin b))) (p : List (Fin b)) : ℝ :=
  if (p ≠ [] ∧ p.dropLast ∈ U) ∨ (p = [] ∧ c = true) then -1 else 1
def TN_wt {b : ℕ} (s : ℝ) (c : Bool) (U : Finset (List (Fin b))) : ℝ :=
  ∏ p ∈ U, (-s * TN_eps c U p)
def TN_P (b h : ℕ) (s : ℝ) (c : Bool) : ℝ :=
  ∑ U ∈ (completeTreeVertices b h).powerset, TN_wt s c U
theorem TN_treePoly_eq (b h : ℕ) (s : ℝ) : treePoly b h s = TN_P b h s false := by
  unfold treePoly TN_P
  refine Finset.sum_congr rfl (fun U _ => ?_)
  unfold TN_wt TN_eps edgeCount
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const_one, mul_one, neg_pow, pow_add]
  simp only [Bool.false_eq_true, and_false, or_false]
  ring
theorem TN_P_zero (b : ℕ) (s : ℝ) (c : Bool) :
    TN_P b 0 s c = 1 + (-s * (if c then -1 else 1)) := by
  have hT : completeTreeVertices b 0 = {[]} := by
    ext p
    rw [TN_mem_ctv, Finset.mem_singleton]
    simp [List.length_eq_zero_iff]
  unfold TN_P
  rw [hT, show ({[]} : Finset (List (Fin b))) = insert [] ∅ from rfl,
    Finset.sum_powerset_insert (Finset.notMem_empty _)]
  unfold TN_wt TN_eps
  simp
theorem TN_prod_emb {b : ℕ} (f : Fin b → Finset (List (Fin b))) (F : List (Fin b) → ℝ) :
    ∏ p ∈ TN_emb f, F p = ∏ a, ∏ q ∈ f a, F (a :: q) := by
  unfold TN_emb
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [Finset.prod_image (fun x _ y _ h => List.cons_injective h)]
  · intro a _ a' _ haa'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_image] at hp hp'
    obtain ⟨q, -, rfl⟩ := hp
    obtain ⟨q', -, he⟩ := hp'
    simp only [List.cons.injEq] at he
    exact haa' he.1.symm
theorem TN_wt_emb {b : ℕ} (s : ℝ) (c : Bool) (f : Fin b → Finset (List (Fin b))) :
    TN_wt s c (TN_emb f) = ∏ a, TN_wt s false (f a) := by
  unfold TN_wt
  rw [TN_prod_emb]
  refine Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun q _ => ?_))
  congr 1
  unfold TN_eps
  by_cases hq : q = []
  · subst hq
    simp [TN_nil_not_mem_emb]
  · simp only [List.dropLast_cons_of_ne_nil hq, TN_cons_mem_emb]
    simp [hq]
theorem TN_wt_insert_emb {b : ℕ} (s : ℝ) (c : Bool) (f : Fin b → Finset (List (Fin b))) :
    TN_wt s c (insert [] (TN_emb f)) =
      (-s * (if c then -1 else 1)) * ∏ a, TN_wt s true (f a) := by
  unfold TN_wt
  rw [Finset.prod_insert (TN_nil_not_mem_emb f)]
  congr 1
  · unfold TN_eps
    cases c <;> simp
  · rw [TN_prod_emb]
    refine Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun q _ => ?_))
    congr 1
    unfold TN_eps
    by_cases hq : q = []
    · subst hq
      simp
    · simp only [List.dropLast_cons_of_ne_nil hq, Finset.mem_insert, TN_cons_mem_emb]
      simp [hq]
theorem TN_sum_emb {b : ℕ} (T : Finset (List (Fin b))) (g : Finset (List (Fin b)) → ℝ) :
    ∑ U ∈ (TN_emb (fun _ => T)).powerset, g U =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin b => T.powerset), g (TN_emb f) := by
  refine Finset.sum_nbij' (fun U => fun a => T.filter (fun q => a :: q ∈ U)) TN_emb
    ?_ ?_ ?_ ?_ ?_
  · intro U _
    simp only [Fintype.mem_piFinset, Finset.mem_powerset]
    intro a
    exact Finset.filter_subset _ _
  · intro f hf
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hf ⊢
    intro p hp
    rw [TN_mem_emb] at hp ⊢
    obtain ⟨a, q, hq, rfl⟩ := hp
    exact ⟨a, q, hf a hq, rfl⟩
  · intro U hU
    simp only [Finset.mem_powerset] at hU
    ext p
    rw [TN_mem_emb]
    constructor
    · rintro ⟨a, q, hq, rfl⟩
      exact (Finset.mem_filter.1 hq).2
    · intro hp
      have := hU hp
      rw [TN_mem_emb] at this
      obtain ⟨a, q, hq, rfl⟩ := this
      exact ⟨a, q, Finset.mem_filter.2 ⟨hq, hp⟩, rfl⟩
  · intro f hf
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hf
    funext a
    ext q
    rw [Finset.mem_filter, TN_cons_mem_emb]
    exact ⟨fun h => h.2, fun h => ⟨hf a h, h⟩⟩
  · intro U hU
    simp only [Finset.mem_powerset] at hU
    congr 1
    ext p
    rw [TN_mem_emb]
    constructor
    · intro hp
      have := hU hp
      rw [TN_mem_emb] at this
      obtain ⟨a, q, hq, rfl⟩ := this
      exact ⟨a, q, Finset.mem_filter.2 ⟨hq, hp⟩, rfl⟩
    · rintro ⟨a, q, hq, rfl⟩
      exact (Finset.mem_filter.1 hq).2
theorem TN_P_succ (b h : ℕ) (s : ℝ) (c : Bool) :
    TN_P b (h + 1) s c =
      TN_P b h s false ^ b + (-s * (if c then -1 else 1)) * TN_P b h s true ^ b := by
  unfold TN_P
  rw [TN_ctv_succ, Finset.sum_powerset_insert (TN_nil_not_mem_emb _)]
  rw [TN_sum_emb, TN_sum_emb]
  simp only [TN_wt_emb, TN_wt_insert_emb]
  rw [← Finset.mul_sum, Finset.sum_prod_piFinset, Finset.sum_prod_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem TN_x_facts (b : ℕ) (hb : 1 ≤ b) :
    criticalX (b + 1) = Real.sqrt ((b : ℝ) ^ 2 + 1) - b ∧ 0 < criticalX (b + 1) ∧
      criticalX (b + 1) < 1 ∧ criticalX (b + 1) ^ 2 + 2 * b * criticalX (b + 1) = 1 := by
  have hx : criticalX (b + 1) = Real.sqrt ((b : ℝ) ^ 2 + 1) - b := by
    unfold criticalX
    simp
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hS : Real.sqrt ((b : ℝ) ^ 2 + 1) ^ 2 = (b : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hSpos : 0 ≤ Real.sqrt ((b : ℝ) ^ 2 + 1) := Real.sqrt_nonneg _
  refine ⟨hx, ?_, ?_, ?_⟩
  · rw [hx]
    nlinarith
  · rw [hx]
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    by_contra hc
    push Not at hc
    have h2 : (b : ℝ) + 1 ≤ Real.sqrt ((b : ℝ) ^ 2 + 1) := by linarith
    have := mul_le_mul h2 h2 (by positivity) hSpos
    nlinarith
  · rw [hx]
    nlinarith
theorem TN_phi_le (b : ℕ) (hb : 1 ≤ b) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ b * (1 - r) ≤ criticalT (b + 1) * (1 + r) := by
  obtain ⟨-, hx0, hx1, hquad⟩ := TN_x_facts b hb
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  set x := criticalX (b + 1) with hxdef
  set rs := (1 - x) / (1 + x) with hrs
  have hrs0 : 0 < rs := div_pos (by linarith) (by linarith)
  have hrs1 : rs < 1 := by rw [hrs, div_lt_one (by linarith)]; linarith
  have hT : criticalT (b + 1) = x * rs ^ b := by
    unfold criticalT
    rw [Nat.add_sub_cancel]
  have hratio : (1 - rs) / (1 + rs) = x := by
    rw [hrs]
    field_simp
    ring
  have hstar : (b : ℝ) * rs ^ 2 + 2 * rs = b := by
    rw [hrs]
    field_simp
    linear_combination (-2 : ℝ) * hquad
  have hTpos : 0 ≤ criticalT (b + 1) := by rw [hT]; positivity
  rcases eq_or_lt_of_le hr0 with h0 | hr0'
  · subst h0
    rw [zero_pow (by omega)]
    nlinarith
  rcases eq_or_lt_of_le hr1 with h1 | hr1'
  · subst h1
    nlinarith
  let L : ℝ → ℝ := fun y => (b : ℝ) * Real.log y + Real.log (1 - y) - Real.log (1 + y)
  let L' : ℝ → ℝ := fun y => (b : ℝ) * y⁻¹ + (-1) / (1 - y) - 1 / (1 + y)
  have hder : ∀ y, 0 < y → y < 1 → HasDerivAt L (L' y) y := by
    intro y hy0 hy1
    have h1 := (Real.hasDerivAt_log hy0.ne').const_mul (b : ℝ)
    have h2 := ((hasDerivAt_id y).const_sub (1 : ℝ)).log (by simp; linarith)
    have h3 := ((hasDerivAt_id y).const_add (1 : ℝ)).log (by simp; linarith)
    have := (h1.add h2).sub h3
    have e : L' y = (b : ℝ) * y⁻¹ + -1 / (1 - id y) - 1 / (1 + id y) := by simp [L']
    rw [e]
    exact this
  have hexp : ∀ y, 0 < y → y < 1 → Real.exp (L y) = y ^ b * (1 - y) / (1 + y) := by
    intro y hy0 hy1
    simp only [L]
    rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_log hy0,
      Real.exp_log (by linarith), Real.exp_log (by linarith)]
  have hL'form : ∀ y, 0 < y → y < 1 →
      L' y = ((b : ℝ) * (1 - y ^ 2) - 2 * y) / (y * ((1 - y) * (1 + y))) := by
    intro y hy0 hy1
    have : 1 - y ≠ 0 := by linarith
    have : 1 + y ≠ 0 := by linarith
    simp only [L']
    field_simp
    ring
  have hcont : ∀ y, 0 < y → y < 1 → ContinuousAt L y := fun y h0 h1 => (hder y h0 h1).continuousAt
  have hLle : L r ≤ L rs := by
    rcases le_total r rs with hle | hle
    · have hmono : MonotoneOn L (Set.Ioc 0 rs) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 rs) ?_ ?_ ?_ (f' := L')
        · intro y hy
          exact (hcont y hy.1 (lt_of_le_of_lt hy.2 hrs1)).continuousWithinAt
        · intro y hy
          rw [interior_Ioc] at hy
          exact (hder y hy.1 (hy.2.trans hrs1)).hasDerivWithinAt
        · intro y hy
          rw [interior_Ioc] at hy
          rw [hL'form y hy.1 (hy.2.trans hrs1)]
          have hy1 : y < 1 := hy.2.trans hrs1
          apply div_nonneg
          · have hsq : y ^ 2 ≤ rs ^ 2 := by nlinarith [hy.1, hy.2]
            have := mul_le_mul_of_nonneg_left hsq hb0
            nlinarith [hy.1, hy.2]
          · have : 0 < 1 - y := by linarith
            have : 0 < y := hy.1
            positivity
      exact hmono ⟨hr0', hle⟩ ⟨hrs0, le_rfl⟩ hle
    · have hanti : AntitoneOn L (Set.Ico rs 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico rs 1) ?_ ?_ ?_ (f' := L')
        · intro y hy
          exact (hcont y (lt_of_lt_of_le hrs0 hy.1) hy.2).continuousWithinAt
        · intro y hy
          rw [interior_Ico] at hy
          exact (hder y (hrs0.trans hy.1) hy.2).hasDerivWithinAt
        · intro y hy
          rw [interior_Ico] at hy
          have hy0 : 0 < y := hrs0.trans hy.1
          rw [hL'form y hy0 hy.2]
          apply div_nonpos_of_nonpos_of_nonneg
          · have hsq : rs ^ 2 ≤ y ^ 2 := by nlinarith [hy.1, hy.2]
            have := mul_le_mul_of_nonneg_left hsq hb0
            nlinarith [hy.1, hy.2]
          · have : 0 < 1 - y := by linarith [hy.2]
            positivity
      exact hanti ⟨le_rfl, hrs1⟩ ⟨hle, hr1'⟩ hle
  have key := Real.exp_le_exp.2 hLle
  rw [hexp r hr0' hr1', hexp rs hrs0 hrs1] at key
  have hrsval : rs ^ b * (1 - rs) / (1 + rs) = criticalT (b + 1) := by
    rw [mul_div_assoc, hratio, hT]
    ring
  rw [hrsval, div_le_iff₀ (by linarith)] at key
  exact key
theorem TN_ratio_step (s t r R : ℝ) (ht : 0 ≤ t) (hts : t < s) (hs1 : s < 1) (hr0 : 0 ≤ r)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hphi : R * (1 - r) ≤ t * (1 + r)) :
    (R - s) / (R + s) ≤ r - (s - t) / 2 := by
  have hpos : 0 < R + s := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg (sub_nonneg.2 hts.le) hr0, mul_nonneg (sub_nonneg.2 hts.le) (sub_nonneg.2 hR1),
    mul_nonneg (sub_nonneg.2 hts.le) (sub_nonneg.2 hs1.le)]
theorem treePoly_neg' (b : ℕ) (hb : 1 ≤ b) (s : ℝ) (hs : criticalT (b + 1) < s) (hs1 : s < 1) :
    ∃ h : ℕ, treePoly b h s < 0 := by
  have ht0 : 0 ≤ criticalT (b + 1) := by
    have := TN_phi_le b hb 0 le_rfl zero_le_one
    simpa [zero_pow (show b ≠ 0 by omega)] using this
  have hs0 : 0 < s := by linarith
  by_contra hcon
  push Not at hcon
  let p : ℕ → ℝ := fun h => TN_P b h s false
  let n : ℕ → ℝ := fun h => TN_P b h s true
  have hp : ∀ h, 0 ≤ p h := fun h => by
    show 0 ≤ TN_P b h s false
    rw [← TN_treePoly_eq]
    exact hcon h
  have hrp : ∀ h, p (h + 1) = p h ^ b - s * n h ^ b := by
    intro h
    simp only [p, n, TN_P_succ]
    simp
    ring
  have hrn : ∀ h, n (h + 1) = p h ^ b + s * n h ^ b := by
    intro h
    simp only [p, n, TN_P_succ]
    simp
  have hn : ∀ h, 0 < n h ∧ p h ≤ n h := by
    intro h
    induction h with
    | zero =>
      simp only [p, n, TN_P_zero]
      simp
      constructor <;> linarith
    | succ h ih =>
      rw [hrp, hrn]
      have h1 : 0 < s * n h ^ b := mul_pos hs0 (pow_pos ih.1 b)
      have h2 : 0 ≤ p h ^ b := pow_nonneg (hp h) b
      constructor <;> linarith
  set δ := (s - criticalT (b + 1)) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hstep : ∀ h, p (h + 1) / n (h + 1) ≤ p h / n h - δ := by
    intro h
    obtain ⟨hn0, hpn⟩ := hn h
    set r := p h / n h with hr
    have hr0 : 0 ≤ r := div_nonneg (hp h) hn0.le
    have hr1 : r ≤ 1 := (div_le_one hn0).2 hpn
    have hph : p h = r * n h := by rw [hr]; field_simp
    have hnb : 0 < n h ^ b := pow_pos hn0 b
    have heq : p (h + 1) / n (h + 1) = (r ^ b - s) / (r ^ b + s) := by
      rw [hrp, hrn, hph, mul_pow]
      rw [show r ^ b * n h ^ b - s * n h ^ b = n h ^ b * (r ^ b - s) by ring,
        show r ^ b * n h ^ b + s * n h ^ b = n h ^ b * (r ^ b + s) by ring,
        mul_div_mul_left _ _ hnb.ne']
    rw [heq]
    exact TN_ratio_step s _ r (r ^ b) ht0 hs hs1 hr0 (pow_nonneg hr0 b) (pow_le_one₀ hr0 hr1)
      (TN_phi_le b hb r hr0 hr1)
  have hbound : ∀ h : ℕ, p h / n h ≤ 1 - h * δ := by
    intro h
    induction h with
    | zero =>
      have := hn 0
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      exact (div_le_one this.1).2 this.2
    | succ h ih =>
      have := hstep h
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have h1 := hbound N
  have h2 : 0 ≤ p N / n N := div_nonneg (hp N) (hn N).1.le
  have h3 : 1 < N * δ := by
    rw [div_lt_iff₀ hδpos] at hN
    linarith
  linarith
end SPE_TW

set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators Matrix
namespace SPE_TW2
open SharpPauliEntanglement.Exact
def fac (a c : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if xor i j = a then (if c && j then -1 else 1) else 0
theorem fac_mul (a c a' c' : Bool) :
    fac a c * fac a' c' = (if c && a' then (-1 : ℂ) else 1) • fac (xor a a') (xor c c') := by
  ext i j
  cases a <;> cases c <;> cases a' <;> cases c' <;> cases i <;> cases j <;>
    simp [fac, Matrix.mul_apply, Fintype.sum_bool]
theorem fac_transpose (a c : Bool) :
    (fac a c)ᵀ = (if a && c then (-1 : ℂ) else 1) • fac a c := by
  ext i j
  cases a <;> cases c <;> cases i <;> cases j <;> simp [fac]
theorem fac_conjTranspose (a c : Bool) :
    (fac a c)ᴴ = (if a && c then (-1 : ℂ) else 1) • fac a c := by
  ext i j
  cases a <;> cases c <;> cases i <;> cases j <;> simp [fac]
theorem fac_trace (a c : Bool) : (fac a c).trace = if a || c then 0 else 2 := by
  cases a <;> cases c <;> simp [fac, Matrix.trace, Fintype.sum_bool] <;> norm_num
theorem fac_ff : fac false false = 1 := by
  ext i j; cases i <;> cases j <;> simp [fac]
theorem pauli1_one : pauli1 1 = fac true false := by
  ext i j; cases i <;> cases j <;> simp [pauli1, fac, QAlgorithms.pauliX]
theorem pauli1_three : pauli1 3 = fac false true := by
  ext i j; cases i <;> cases j <;> simp [pauli1, fac, QAlgorithms.pauliZ]
theorem pauli1_zero : pauli1 0 = fac false false := by
  rw [fac_ff]; simp [pauli1]
theorem tensorOp_smul {Q : Type} [Fintype Q] (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp [tensorOp, Finset.prod_mul_distrib]
section Generic
variable {V E Q : Type} [Fintype V] [Fintype E] [Fintype Q]
variable (par chi : E → V) (eQ : Q ≃ E × Bool)
def QU (U : Finset V) : Op Q :=
  tensorOp (fun q => fac (decide (par (eQ q).1 ∈ U)) (decide (chi (eQ q).1 ∈ U)))
omit [Fintype V] in
theorem prod_pairs (g : E → ℂ) : ∏ q, g (eQ q).1 = ∏ e, g e ^ 2 := by
  rw [Fintype.prod_equiv eQ (fun q => g (eQ q).1) (fun x => g x.1) (fun q => rfl),
    Fintype.prod_prod_type]
  simp [Fintype.prod_bool, pow_two]
omit [Fintype V] in
theorem xor_mem (x : V) (U W : Finset V) :
    xor (decide (x ∈ U)) (decide (x ∈ W)) = decide (x ∈ symmDiff U W) := by
  by_cases h1 : x ∈ U <;> by_cases h2 : x ∈ W <;> simp [Finset.mem_symmDiff, h1, h2]
omit [Fintype V] in
theorem QU_mul (U W : Finset V) :
    QU par chi eQ U * QU par chi eQ W = QU par chi eQ (symmDiff U W) := by
  unfold QU
  rw [tensorOp_mul]
  simp_rw [fac_mul]
  rw [tensorOp_smul]
  have h1 : (∏ q, (if (decide (chi (eQ q).1 ∈ U) && decide (par (eQ q).1 ∈ W)) = true
      then (-1 : ℂ) else 1)) = 1 := by
    rw [prod_pairs eQ (fun e => if (decide (chi e ∈ U) && decide (par e ∈ W)) = true
      then (-1 : ℂ) else 1)]
    apply Finset.prod_eq_one
    intro e _
    split_ifs <;> norm_num
  rw [h1, one_smul]
  simp_rw [xor_mem]
omit [Fintype V] in
theorem QU_empty : QU par chi eQ (∅ : Finset V) = 1 := by
  unfold QU
  simp only [Finset.notMem_empty, decide_false, fac_ff]
  exact tensorOp_one
omit [Fintype V] in
theorem QU_comm (U W : Finset V) :
    Commute (QU par chi eQ U) (QU par chi eQ W) := by
  unfold Commute SemiconjBy
  rw [QU_mul, QU_mul, symmDiff_comm]
omit [Fintype V] in
theorem QU_mul_self (U : Finset V) : QU par chi eQ U * QU par chi eQ U = 1 := by
  rw [QU_mul, symmDiff_self, Finset.bot_eq_empty, QU_empty]
omit [Fintype V] in
theorem QU_insert (a : V) (U : Finset V) (ha : a ∉ U) :
    QU par chi eQ {a} * QU par chi eQ U = QU par chi eQ (insert a U) := by
  rw [QU_mul]
  congr 1
  ext x
  by_cases hx : x = a
  · subst hx; simp [Finset.mem_symmDiff, ha]
  · simp [Finset.mem_symmDiff, hx]
def word (v : V) : PauliWord Q := fun q =>
  if par (eQ q).1 = v then 1 else if chi (eQ q).1 = v then 3 else 0
omit [Fintype V] in
theorem pauliOp_word (hpc : ∀ e, par e ≠ chi e) (v : V) :
    pauliOp (word par chi eQ v) = QU par chi eQ {v} := by
  unfold pauliOp QU
  congr 1
  funext q
  simp only [word, Finset.mem_singleton]
  by_cases h1 : par (eQ q).1 = v
  · have h2 : chi (eQ q).1 ≠ v := fun h => hpc _ (h1.trans h.symm)
    simp [h1, h2, pauli1_one]
  · by_cases h2 : chi (eQ q).1 = v
    · simp [h1, h2, pauli1_three]
    · simp [h1, h2, pauli1_zero]
omit [Fintype V] in
theorem exp_expand (c : ℂ) (hc : Complex.cosh c ≠ 0) (s : Finset V) :
    NormedSpace.exp (c • ∑ v ∈ s, QU par chi eQ {v}) =
      Complex.cosh c ^ s.card • ∑ U ∈ s.powerset, Complex.tanh c ^ U.card • QU par chi eQ U := by
  induction s using Finset.induction_on with
  | empty => simp [QU_empty]
  | insert a s ha ih =>
    have hcomm : Commute (c • QU par chi eQ {a}) (c • ∑ v ∈ s, QU par chi eQ {v}) :=
      ((Commute.sum_right _ _ _ (fun v _ => QU_comm par chi eQ {a} {v})).smul_left c).smul_right c
    rw [Finset.sum_insert ha, smul_add, Matrix.exp_add_of_commute _ _ hcomm, ih,
      exp_smul_involution _ (QU_mul_self par chi eQ {a}), Finset.sum_powerset_insert ha,
      Finset.card_insert_of_notMem ha]
    have hcard : ∀ U ∈ s.powerset, (insert a U).card = U.card + 1 := by
      intro U hU
      exact Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.1 hU h))
    have hins : ∀ U ∈ s.powerset, QU par chi eQ (insert a U) =
        QU par chi eQ {a} * QU par chi eQ U := by
      intro U hU
      exact (QU_insert par chi eQ a U (fun h => ha (Finset.mem_powerset.1 hU h))).symm
    have h2 : ∑ U ∈ s.powerset, Complex.tanh c ^ (insert a U).card • QU par chi eQ (insert a U) =
        ∑ U ∈ s.powerset, Complex.tanh c ^ (U.card + 1) • (QU par chi eQ {a} * QU par chi eQ U) :=
      Finset.sum_congr rfl (fun U hU => by rw [hcard U hU, hins U hU])
    have hs : Complex.sinh c = Complex.cosh c * Complex.tanh c := by
      rw [Complex.tanh_eq_sinh_div_cosh]; field_simp
    rw [h2, hs, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm, Finset.mul_sum,
      smul_add]
    congr 1
    · rw [smul_smul, pow_succ, mul_comm]
    · simp only [Finset.smul_sum, mul_smul_comm, smul_smul]
      refine Finset.sum_congr rfl (fun U _ => ?_)
      congr 1
      ring
omit [Fintype V] in
theorem trace_QU (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) (U : Finset V) :
    (QU par chi eQ U).trace = if U = ∅ then (2 : ℂ) ^ Fintype.card Q else 0 := by
  unfold QU
  rw [trace_tensorOp]
  simp_rw [fac_trace]
  split_ifs with hU
  · subst hU
    simp
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hU
    obtain ⟨e, he⟩ := hinc v
    apply Finset.prod_eq_zero (Finset.mem_univ (eQ.symm (e, false)))
    rcases he with h | h <;> simp [h, hv]
end Generic
section PTsec
variable {V E Q : Type} [Fintype V] [Fintype E] [Fintype Q]
variable (par chi : E → V) (eQ : Q ≃ E × Bool)
def PT (M : Op Q) : Op Q := fun a b =>
  M (fun q => if (eQ q).2 = false then b q else a q)
    (fun q => if (eQ q).2 = false then a q else b q)
omit [Fintype E] in
theorem PT_tensorOp (M : Q → Matrix Bool Bool ℂ) :
    PT eQ (tensorOp M) = tensorOp (fun q => if (eQ q).2 = false then (M q)ᵀ else M q) := by
  ext a b
  simp only [PT, tensorOp]
  refine Finset.prod_congr rfl (fun q _ => ?_)
  by_cases h : (eQ q).2 = false <;> simp [h, Matrix.transpose_apply]
omit [Fintype E] in
theorem PT_sum {ι : Type} (s : Finset ι) (f : ι → Op Q) :
    PT eQ (∑ i ∈ s, f i) = ∑ i ∈ s, PT eQ (f i) := by
  ext a b
  simp [PT, Matrix.sum_apply]
omit [Fintype E] in
theorem PT_smul (c : ℂ) (M : Op Q) : PT eQ (c • M) = c • PT eQ M := by
  ext a b
  simp [PT]
def ecount (U : Finset V) : ℕ := (Finset.univ.filter (fun e => par e ∈ U ∧ chi e ∈ U)).card
theorem fac_PT (t a c : Bool) :
    (if t = false then (fac a c)ᵀ else fac a c) =
      (if t = false ∧ a = true ∧ c = true then (-1 : ℂ) else 1) • fac a c := by
  cases t <;> cases a <;> cases c <;> simp [fac_transpose]
omit [Fintype V] in
theorem PT_QU (U : Finset V) :
    PT eQ (QU par chi eQ U) = (-1 : ℂ) ^ ecount par chi U • QU par chi eQ U := by
  unfold QU
  rw [PT_tensorOp]
  simp only [fac_PT]
  rw [tensorOp_smul]
  congr 1
  rw [Fintype.prod_equiv eQ _ (fun x => if x.2 = false ∧ par x.1 ∈ U ∧ chi x.1 ∈ U
      then (-1 : ℂ) else 1) (fun q => by simp), Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, Bool.true_eq_false, false_and, if_false, one_mul, true_and]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl
omit [Fintype V] in
theorem QU_conjTranspose (U : Finset V) : (QU par chi eQ U)ᴴ = QU par chi eQ U := by
  unfold QU
  rw [conjTranspose_tensorOp]
  simp only [fac_conjTranspose]
  rw [tensorOp_smul]
  have h1 : (∏ q, (if (decide (par (eQ q).1 ∈ U) && decide (chi (eQ q).1 ∈ U)) = true
      then (-1 : ℂ) else 1)) = 1 := by
    rw [prod_pairs eQ (fun e => if (decide (par e ∈ U) && decide (chi e ∈ U)) = true
      then (-1 : ℂ) else 1)]
    apply Finset.prod_eq_one
    intro e _
    split_ifs <;> norm_num
  rw [h1, one_smul]
def Proj : Op Q := ((2 : ℂ) ^ Fintype.card V)⁻¹ • ∑ W : Finset V, (-1 : ℂ) ^ W.card • QU par chi eQ W
omit [Fintype E] [Fintype Q] in
theorem pow_card_eq_prod (x : ℂ) (U : Finset V) : x ^ U.card = ∏ v, if v ∈ U then x else 1 := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
omit [Fintype E] [Fintype Q] in
theorem neg_one_pow_symmDiff (U W : Finset V) :
    (-1 : ℂ) ^ (symmDiff U W).card = (-1) ^ U.card * (-1) ^ W.card := by
  simp only [pow_card_eq_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  by_cases h1 : v ∈ U <;> by_cases h2 : v ∈ W <;> simp [Finset.mem_symmDiff, h1, h2]
theorem neg_one_pow_mul_self (k : ℕ) : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow]; norm_num
theorem QU_mul_Proj (U : Finset V) :
    QU par chi eQ U * Proj par chi eQ = (-1 : ℂ) ^ U.card • Proj par chi eQ := by
  unfold Proj
  rw [mul_smul_comm, Finset.mul_sum, smul_comm]
  congr 1
  simp_rw [mul_smul_comm, QU_mul]
  rw [Finset.smul_sum]
  let σ : Finset V ≃ Finset V :=
    ⟨symmDiff U, symmDiff U, fun W => symmDiff_symmDiff_cancel_left U W,
      fun W => symmDiff_symmDiff_cancel_left U W⟩
  refine Fintype.sum_equiv σ _ _ (fun W => ?_)
  show (-1 : ℂ) ^ W.card • QU par chi eQ (symmDiff U W) =
    (-1 : ℂ) ^ U.card • ((-1 : ℂ) ^ (symmDiff U W).card • QU par chi eQ (symmDiff U W))
  rw [smul_smul, neg_one_pow_symmDiff, ← mul_assoc, neg_one_pow_mul_self, one_mul]
theorem Proj_mul_self : Proj par chi eQ * Proj par chi eQ = Proj par chi eQ := by
  show (((2 : ℂ) ^ Fintype.card V)⁻¹ • ∑ W : Finset V, (-1 : ℂ) ^ W.card • QU par chi eQ W) *
    Proj par chi eQ = Proj par chi eQ
  rw [smul_mul_assoc, Finset.sum_mul]
  simp_rw [smul_mul_assoc, QU_mul_Proj, smul_smul, neg_one_pow_mul_self, one_smul,
    Finset.sum_const, Finset.card_univ, Fintype.card_finset]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
theorem Proj_conjTranspose : (Proj par chi eQ)ᴴ = Proj par chi eQ := by
  unfold Proj
  simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, QU_conjTranspose]
theorem trace_Proj (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) :
    (Proj par chi eQ).trace = ((2 : ℂ) ^ Fintype.card V)⁻¹ * 2 ^ Fintype.card Q := by
  unfold Proj
  rw [Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, trace_QU par chi eQ hinc]
  simp
theorem tr_rank1 (x : (Q → Bool) → ℂ) (P : Op Q) (hPP : Pᴴ * P = P) :
    (Matrix.vecMulVec x (star x) * P).trace = star (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
  rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec]
  conv_lhs => rw [← hPP]
  rw [← Matrix.vecMul_vecMul, ← Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec]
theorem re_star_dot_self_nonneg (y : (Q → Bool) → ℂ) : 0 ≤ (star y ⬝ᵥ y).re := by
  rw [dotProduct, Complex.re_sum]
  apply Finset.sum_nonneg
  intro c _
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (y c).re, sq_nonneg (y c).im]
omit [Fintype E] in
theorem tensorOp_pp (u : Q → Bool → ℂ) :
    tensorOp (fun q => pureProjector (u q)) =
      Matrix.vecMulVec (fun a => ∏ q, u q (a q)) (star (fun a => ∏ q, u q (a q))) := by
  ext a b
  simp [tensorOp, pureProjector, Matrix.vecMulVec_apply, Finset.prod_mul_distrib, star_prod]
theorem pp_transpose (v : Bool → ℂ) : (pureProjector v)ᵀ = pureProjector (star v) := by
  ext a b
  simp [pureProjector, mul_comm]
omit [Fintype E] in
theorem PT_pp (u : Q → Bool → ℂ) :
    PT eQ (tensorOp (fun q => pureProjector (u q))) =
      tensorOp (fun q => pureProjector (if (eQ q).2 = false then star (u q) else u q)) := by
  rw [PT_tensorOp]
  congr 1
  funext q
  by_cases h : (eQ q).2 = false <;> simp [h, pp_transpose]
omit [Fintype E] in
theorem sep_PT_trace_nonneg (P : Op Q) (hPP : Pᴴ * P = P) (M : Op Q) (hM : FullySeparable M) :
    0 ≤ (PT eQ M * P).trace.re := by
  obtain ⟨k, w, v, hw, -, -, rfl⟩ := hM
  rw [PT_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [PT_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, PT_pp,
    tensorOp_pp, tr_rank1 _ _ hPP]
  exact mul_nonneg (hw i) (re_star_dot_self_nonneg _)
end PTsec
section Formula
variable {V E Q : Type} [Fintype V] [Fintype E] [Fintype Q]
variable (par chi : E → V) (eQ : Q ≃ E × Bool)
def gpoly (s : ℝ) : ℝ := ∑ U : Finset V, (-1 : ℝ) ^ (U.card + ecount par chi U) * s ^ U.card
theorem gibbs_formula (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) (x β : ℝ) (Hop : Op Q)
    (hH : (-β : ℂ) • Hop = (x : ℂ) • ∑ v, QU par chi eQ {v}) :
    gibbs Hop β = ((2 : ℂ) ^ Fintype.card Q)⁻¹ •
      ∑ U : Finset V, ((Real.tanh x : ℝ) : ℂ) ^ U.card • QU par chi eQ U := by
  have hc : Complex.cosh (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]; exact_mod_cast (Real.cosh_pos x).ne'
  have hE := exp_expand par chi eQ (x : ℂ) hc Finset.univ
  rw [Finset.powerset_univ] at hE
  simp only [gibbs]
  rw [hH, hE, Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, trace_QU par chi eQ hinc]
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.card_empty, pow_zero, one_mul, smul_smul, ← Complex.ofReal_tanh]
  congr 1
  have h2 : ((2 : ℂ) ^ Fintype.card Q) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h3 : Complex.cosh (x : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ hc
  field_simp
theorem trace_PT_Proj (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) (t : ℝ) :
    (PT eQ (((2 : ℂ) ^ Fintype.card Q)⁻¹ • ∑ U : Finset V, (t : ℂ) ^ U.card • QU par chi eQ U) *
      Proj par chi eQ).trace = (((2 : ℝ) ^ Fintype.card V)⁻¹ * gpoly par chi t : ℝ) := by
  rw [PT_smul, PT_sum, smul_mul_assoc, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
  simp_rw [PT_smul, PT_QU, smul_mul_assoc, QU_mul_Proj, smul_smul, Matrix.trace_smul,
    trace_Proj par chi eQ hinc, smul_eq_mul]
  unfold gpoly
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U _
  have h2 : ((2 : ℂ) ^ Fintype.card Q) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [pow_add]
  field_simp
theorem not_sep_generic (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) (t : ℝ)
    (hneg : gpoly par chi t < 0) :
    ¬ FullySeparable (((2 : ℂ) ^ Fintype.card Q)⁻¹ •
      ∑ U : Finset V, (t : ℂ) ^ U.card • QU par chi eQ U) := by
  intro hsep
  have hPP : (Proj par chi eQ)ᴴ * Proj par chi eQ = Proj par chi eQ := by
    rw [Proj_conjTranspose, Proj_mul_self]
  have h1 := sep_PT_trace_nonneg eQ _ hPP _ hsep
  rw [trace_PT_Proj par chi eQ hinc, Complex.ofReal_re] at h1
  have : 0 < ((2 : ℝ) ^ Fintype.card V)⁻¹ := by positivity
  nlinarith
end Formula
section Tree
theorem mem_ctv {b h : ℕ} {p : List (Fin b)} :
    p ∈ completeTreeVertices b h ↔ p.length ≤ h := by
  unfold completeTreeVertices
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, f, rfl⟩
    simp only [List.length_ofFn]
    omega
  · intro hp
    exact ⟨p.length, by omega, p.get, List.ofFn_get p⟩
variable (b h : ℕ)
abbrev TV := {p : List (Fin b) // p ∈ completeTreeVertices b h}
abbrev TE := {p : TV b h // p.1 ≠ []}
def tpar (e : TE b h) : TV b h :=
  ⟨e.1.1.dropLast, mem_ctv.2 (by have := mem_ctv.1 e.1.2; simp only [List.length_dropLast]; omega)⟩
def tchi (e : TE b h) : TV b h := e.1
theorem tpar_ne_tchi (e : TE b h) : tpar b h e ≠ tchi b h e := by
  intro he
  have h1 := congrArg (fun v : TV b h => v.1.length) he
  simp only [tpar, tchi, List.length_dropLast] at h1
  have : e.1.1.length ≠ 0 := by
    intro h0; exact e.2 (List.length_eq_zero_iff.1 h0)
  omega
theorem tinc (hb : 1 ≤ b) (hh : 1 ≤ h) (v : TV b h) : ∃ e, tpar b h e = v ∨ tchi b h e = v := by
  by_cases hv : v.1 = []
  · refine ⟨⟨⟨[⟨0, hb⟩], mem_ctv.2 (by simp; omega)⟩, by simp⟩, Or.inl ?_⟩
    apply Subtype.ext
    simp [tpar, hv]
  · exact ⟨⟨v, hv⟩, Or.inr rfl⟩
theorem ecount_eq_edgeCount (U : Finset (TV b h)) :
    ecount (tpar b h) (tchi b h) U = SPE_TW.edgeCount (U.map (Function.Embedding.subtype _)) := by
  unfold ecount SPE_TW.edgeCount
  refine Finset.card_bij (fun e _ => e.1.1) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coe_subtype]
    refine ⟨⟨e.1, he.2, rfl⟩, e.2, ⟨tpar b h e, he.1, rfl⟩⟩
  · intro e₁ _ e₂ _ h12
    exact Subtype.ext (Subtype.ext h12)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coe_subtype] at hp
    obtain ⟨⟨v, hvU, rfl⟩, hne, ⟨w, hwU, hw⟩⟩ := hp
    refine ⟨⟨v, hne⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hvU⟩
    have : tpar b h ⟨v, hne⟩ = w := Subtype.ext (by simp [tpar, hw])
    rw [this]; exact hwU
theorem gpoly_eq_treePoly (s : ℝ) :
    gpoly (tpar b h) (tchi b h) s = SPE_TW.treePoly b h s := by
  unfold gpoly SPE_TW.treePoly
  refine Finset.sum_nbij' (fun U => U.map (Function.Embedding.subtype _))
    (fun U' => U'.subtype (· ∈ completeTreeVertices b h)) ?_ ?_ ?_ ?_ ?_
  · intro U _
    simp only [Finset.mem_powerset]
    intro p hp
    simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hp
    obtain ⟨v, _, rfl⟩ := hp
    exact v.2
  · intro _ _; exact Finset.mem_univ _
  · intro U _
    ext v
    simp
  · intro U' hU'
    exact Finset.subtype_map_of_mem (fun x hx => Finset.mem_powerset.1 hU' hx)
  · intro U _
    rw [ecount_eq_edgeCount, Finset.card_map]
end Tree
section Final
theorem treePoly_zero (b : ℕ) (s : ℝ) : SPE_TW.treePoly b 0 s = 1 - s := by
  have hV : completeTreeVertices b 0 = insert [] ∅ := by
    ext p; simp [mem_ctv, List.length_eq_zero_iff]
  rw [SPE_TW.treePoly, hV, Finset.sum_powerset_insert (by simp)]
  simp [SPE_TW.edgeCount, Finset.filter_singleton]
  ring
theorem tree_deg (b h : ℕ) (v : TV b h) {i1 : DecidableEq (TV b h)}
    {i2 : DecidablePred (fun e : TE b h => tpar b h e = v)}
    {i3 : DecidablePred (fun e : TE b h => tchi b h e = v)} :
    ((Finset.univ.filter (fun e => tpar b h e = v)).image (tchi b h)).card +
      ((Finset.univ.filter (fun e => tchi b h e = v)).image (tpar b h)).card ≤ b + 1 := by
  have hA : ((Finset.univ.filter (fun e => tpar b h e = v)).image (tchi b h)).card ≤ b := by
    refine (Finset.card_image_le).trans ?_
    calc (Finset.univ.filter (fun e => tpar b h e = v)).card
        ≤ (Finset.univ : Finset (Fin b)).card := by
          refine Finset.card_le_card_of_injOn (fun e => e.1.1.getLast e.2)
            (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
          intro e1 h1 e2 h2 h12
          have h1' : tpar b h e1 = v := (Finset.mem_filter.1 (Finset.mem_coe.1 h1)).2
          have h2' : tpar b h e2 = v := (Finset.mem_filter.1 (Finset.mem_coe.1 h2)).2
          have hd : e1.1.1.dropLast = e2.1.1.dropLast := by
            have := congrArg Subtype.val (h1'.trans h2'.symm)
            simpa [tpar] using this
          have h12' : e1.1.1.getLast e1.2 = e2.1.1.getLast e2.2 := h12
          apply Subtype.ext; apply Subtype.ext
          rw [← List.dropLast_append_getLast e1.2, ← List.dropLast_append_getLast e2.2, hd, h12']
      _ = b := by simp
  have hB : ((Finset.univ.filter (fun e => tchi b h e = v)).image (tpar b h)).card ≤ 1 := by
    refine (Finset.card_image_le).trans ?_
    refine Finset.card_le_one.2 (fun e1 h1 e2 h2 => ?_)
    have h1' : tchi b h e1 = v := (Finset.mem_filter.1 h1).2
    have h2' : tchi b h e2 = v := (Finset.mem_filter.1 h2).2
    exact Subtype.ext (by simpa [tchi] using h1'.trans h2'.symm)
  omega
section Wham
variable {V E Q I : Type} [Fintype V] [Fintype E] [Fintype Q] [Fintype I]
  (par chi : E → V) (eQ : Q ≃ E × Bool)
omit [Fintype V] [Fintype E] in
theorem mem_supp_word (v : V) (q : Q) :
    q ∈ pauliSupport (word par chi eQ v) ↔ (par (eQ q).1 = v ∨ chi (eQ q).1 = v) := by
  unfold pauliSupport
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, word]
  split_ifs with h1 h2 <;> simp_all
def wham (eV : I ≃ V) (J : ℝ) (hJ : J ≠ 0) (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) :
    PauliHamiltonian Q I where
  term i := word par chi eQ (eV i)
  coeff _ := -J
  nonidentity i := by
    obtain ⟨e, he⟩ := hinc (eV i)
    exact ⟨eQ.symm (e, false), (mem_supp_word par chi eQ _ _).2 (by simpa using he)⟩
  nonzero _ := neg_ne_zero.2 hJ
theorem wham_coeff (eV : I ≃ V) (J : ℝ) (hJ : J ≠ 0)
    (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) (i : I) :
    (wham par chi eQ eV J hJ hinc).coeff i = -J := rfl
theorem wham_degree (eV : I ≃ V) (J : ℝ) (hJ : J ≠ 0)
    (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) (i : I) :
    degree (overlapGraph (wham par chi eQ eV J hJ hinc)) i ≤
      ((Finset.univ.filter (fun e => par e = eV i)).image chi).card +
      ((Finset.univ.filter (fun e => chi e = eV i)).image par).card := by
  unfold degree
  refine le_trans (Finset.card_le_card (t := (((Finset.univ.filter (fun e => par e = eV i)).image chi) ∪
      ((Finset.univ.filter (fun e => chi e = eV i)).image par)).image eV.symm) ?_) ?_
  · intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    obtain ⟨hij, hnd⟩ := hj'
    obtain ⟨q, hq1, hq2⟩ := Finset.not_disjoint_iff.1 hnd
    have hq1' := (mem_supp_word par chi eQ _ _).1 hq1
    have hq2' := (mem_supp_word par chi eQ _ _).1 hq2
    have hvw : eV i ≠ eV j := fun h' => hij (eV.injective h')
    rw [Finset.mem_image]
    refine ⟨eV j, ?_, by simp⟩
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases hq1' with h1 | h1 <;> rcases hq2' with h2 | h2
    · exact absurd (h1.symm.trans h2) hvw
    · exact Or.inl ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, h2⟩
    · exact Or.inr ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, h2⟩
    · exact absurd (h1.symm.trans h2) hvw
  · exact Finset.card_image_le.trans (Finset.card_union_le _ _)
theorem wham_commute [inst : DecidableEq Q] (eV : I ≃ V) (J : ℝ) (hJ : J ≠ 0)
    (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) (hpc : ∀ e, par e ≠ chi e) (i j : I) :
    Commute (pauliOp ((wham par chi eQ eV J hJ hinc).term i))
      (pauliOp ((wham par chi eQ eV J hJ hinc).term j)) := by
  obtain rfl : inst = Classical.decEq _ := Subsingleton.elim _ _
  show Commute (pauliOp (word par chi eQ (eV i))) (pauliOp (word par chi eQ (eV j)))
  rw [pauliOp_word _ _ _ hpc, pauliOp_word _ _ _ hpc]
  exact QU_comm _ _ _ _ _
theorem wham_ham (eV : I ≃ V) (J : ℝ) (hJ : J ≠ 0)
    (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) (hpc : ∀ e, par e ≠ chi e) (β : ℝ) :
    (-β : ℂ) • hamiltonian (wham par chi eQ eV J hJ hinc) =
      ((β * J : ℝ) : ℂ) • ∑ v, QU par chi eQ {v} := by
  unfold hamiltonian
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv eV _ _ (fun i => ?_)
  show (-β : ℂ) • (((-J : ℝ) : ℂ) • pauliOp (word par chi eQ (eV i))) =
    ((β * J : ℝ) : ℂ) • QU par chi eQ {eV i}
  rw [pauliOp_word _ _ _ hpc, smul_smul]
  congr 1
  push_cast
  ring
theorem wham_not_sep [inst : DecidableEq Q] (eV : I ≃ V) (J : ℝ) (hJ : J ≠ 0)
    (hinc : ∀ v, ∃ e, par e = v ∨ chi e = v) (hpc : ∀ e, par e ≠ chi e) (β : ℝ)
    (hneg : gpoly par chi (Real.tanh (β * J)) < 0) :
    ¬ FullySeparable (gibbs (hamiltonian (wham par chi eQ eV J hJ hinc)) β) := by
  obtain rfl : inst = Classical.decEq _ := Subsingleton.elim _ _
  rw [gibbs_formula par chi eQ hinc (β * J) β _ (wham_ham par chi eQ eV J hJ hinc hpc β)]
  exact not_sep_generic par chi eQ hinc _ hneg
end Wham
theorem tree_witness (b h : ℕ) (hb : 1 ≤ b) (hh : 1 ≤ h) (J β : ℝ) (hJ : 0 < J)
    (hneg : SPE_TW.treePoly b h (Real.tanh (β * J)) < 0) :
    ∃ (n m : ℕ) (H : PauliHamiltonian (Fin n) (Fin m)),
      (∀ i, |H.coeff i| = J) ∧ DegreeBound (overlapGraph H) (b + 1) ∧
      (∀ i j, Commute (pauliOp (H.term i)) (pauliOp (H.term j))) ∧
      ¬ FullySeparable (gibbs (hamiltonian H) β) := by
  have hinc := tinc b h hb hh
  have hpc := tpar_ne_tchi b h
  refine ⟨Fintype.card (TE b h × Bool), Fintype.card (TV b h),
    wham (tpar b h) (tchi b h) (Fintype.equivFin (TE b h × Bool)).symm
      (Fintype.equivFin (TV b h)).symm J hJ.ne' hinc, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [wham_coeff, abs_neg, abs_of_pos hJ]
  · intro i
    exact (wham_degree (tpar b h) (tchi b h) (Fintype.equivFin (TE b h × Bool)).symm
      (Fintype.equivFin (TV b h)).symm J hJ.ne' hinc i).trans (tree_deg b h _)
  · exact wham_commute (tpar b h) (tchi b h) (Fintype.equivFin (TE b h × Bool)).symm
      (Fintype.equivFin (TV b h)).symm J hJ.ne' hinc hpc
  · refine wham_not_sep (tpar b h) (tchi b h) (Fintype.equivFin (TE b h × Bool)).symm
      (Fintype.equivFin (TV b h)).symm J hJ.ne' hinc hpc β ?_
    rw [gpoly_eq_treePoly]
    exact hneg
end Final
end SPE_TW2
open SharpPauliEntanglement.Exact
theorem solution (Δ : ℕ) (hΔ : 2 ≤ Δ) (J β : ℝ) (hJ : 0 ≤ J) (hβ : 0 ≤ β)
    (hz : criticalZ Δ < β * J) :
    ∃ (n m : ℕ) (H : PauliHamiltonian (Fin n) (Fin m)),
      (∀ i, |H.coeff i| = J) ∧ DegreeBound (overlapGraph H) Δ ∧
      (∀ i j, Commute (pauliOp (H.term i)) (pauliOp (H.term j))) ∧
      ¬ FullySeparable (gibbs (hamiltonian H) β) := by
  obtain ⟨-, -, -, -, -, hz0, -, htanh⟩ := threshold_params Δ hΔ
  have hJpos : 0 < J := by
    rcases eq_or_lt_of_le hJ with h0 | h0
    · rw [← h0, mul_zero] at hz; linarith
    · exact h0
  have hT1 : criticalT Δ < 1 := htanh ▸ Real.tanh_lt_one _
  have hs : criticalT Δ < Real.tanh (β * J) := by
    by_contra hcon
    push Not at hcon
    have h1 := Real.artanh_le_artanh (Real.neg_one_lt_tanh _) hT1 hcon
    rw [Real.artanh_tanh] at h1
    have : criticalZ Δ = Real.artanh (criticalT Δ) := rfl
    linarith
  have hΔ1 : Δ - 1 + 1 = Δ := by omega
  obtain ⟨h, hneg⟩ := SPE_TW.treePoly_neg' (Δ - 1) (by omega) (Real.tanh (β * J))
    (by rw [hΔ1]; exact hs) (Real.tanh_lt_one _)
  have hh : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0
      rw [SPE_TW2.treePoly_zero] at hneg
      linarith [Real.tanh_lt_one (β * J)]
    · exact h0
  obtain ⟨n, m, H, h1, h2, h3, h4⟩ :=
    SPE_TW2.tree_witness (Δ - 1) h (by omega) hh J β hJpos hneg
  refine ⟨n, m, H, h1, ?_, h3, h4⟩
  rwa [hΔ1] at h2
