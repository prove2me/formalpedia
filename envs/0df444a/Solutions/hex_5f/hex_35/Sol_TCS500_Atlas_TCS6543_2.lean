-- Prove2me | solution 2 for TCS500.Atlas.TCS6543
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:41:09.195704+00:00
-- url     : https://prove2.me/submissions/4ab723bf-5960-4acc-93fc-077c96ef817e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning
import Theorems.hex_ad.hex_c6.Thm_Atlas500_B_fp_comp
import Theorems.hex_5b.hex_68.Thm_Atlas500_B_fp_concat
import Theorems.hex_ea.hex_65.Thm_Atlas500_B_fp_tuple2
import Theorems.hex_ed.hex_ef.Thm_Atlas500_B_fp_field
import Theorems.hex_67.hex_0e.Thm_Atlas500_B_fp_unary_mul
import Theorems.hex_70.hex_e0.Thm_Atlas500_B_fp_le_indicator
import Theorems.hex_87.hex_02.Thm_Atlas500_B_fp_iterate_of_fp
import Theorems.hex_fc.hex_87.Thm_Atlas500_B_fp_clip_len
import Theorems.hex_45.hex_ee.Thm_Atlas500_B_fp_polyBound
import Theorems.hex_60.hex_89.Thm_TCS500_Atlas_TCS7294
open Atlas500.B
open scoped BigOperators

namespace JuntaDT

theorem sim_length (M : TM) : ∀ (t : ℕ) (r : ℕ → Bool) (s : Config M) (out : Word),
    sim M t r s = some out → out.length ≤ s.revOutput.length + t := by
  intro t
  induction t with
  | zero => intro r s out h; simp [sim] at h
  | succ t ih =>
    intro r s out h
    simp only [sim] at h
    split at h
    · simp at h; subst h; simp
    · have := ih _ _ _ h
      simp at this
      cases ‹Option Bool› <;> simp at this ⊢ <;> omega

theorem fp_length {f : Word → Word} (hf : FP f) : ∃ A a : ℕ, ∀ w, (f w).length ≤ polyBound A a w.length := by
  obtain ⟨M, B, k, h⟩ := hf
  refine ⟨B, k, fun w => ?_⟩
  have := sim_length M _ _ _ _ (h w)
  simpa [initial] using this


noncomputable def pf (i : ℕ) : Word → Word := Classical.choose (fp_field i)
theorem pf_fp (i : ℕ) : FP (pf i) := (Classical.choose_spec (fp_field i)).1
theorem pf_tuple (i : ℕ) (xs : List Word) (hi : i < xs.length) : pf i (tuple xs) = xs[i] :=
  (Classical.choose_spec (fp_field i)).2 xs hi

theorem polyBound_mono {A a L L' : ℕ} (h : L ≤ L') : polyBound A a L ≤ polyBound A a L' := by
  unfold polyBound; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- the constant `[true]` -/
noncomputable def one (w : Word) : Word := unary (if (pf 0 w).length ≤ (pf 0 w).length then 1 else 0)
theorem one_eq (w : Word) : one w = [true] := by simp [one, unary]
theorem fp_one : FP one := fp_le_indicator _ _ (pf_fp 0) (pf_fp 0)

noncomputable def bit (v : Word) : Word :=
  unary (if (pf 1 v ++ pf 1 v).length ≤ (pf 0 v).length then 1 else 0)

/-- capped doubling step on states `tuple [cap, 1^x]` -/
noncomputable def step (v : Word) : Word :=
  tuple [pf 0 v, unary ((pf 1 v).length * (one v ++ bit v).length)]

theorem fp_step : FP step := by
  have hb : FP bit := fp_le_indicator _ _ (fp_concat _ _ (pf_fp 1) (pf_fp 1)) (pf_fp 0)
  exact fp_tuple2 _ _ (pf_fp 0) (fp_unary_mul _ _ (pf_fp 1) (fp_concat _ _ fp_one hb))

theorem step_tuple (c : Word) (x : ℕ) :
    step (tuple [c, unary x]) =
      tuple [c, unary (x * (1 + if x + x ≤ c.length then 1 else 0))] := by
  have h0 : pf 0 (tuple [c, unary x]) = c := pf_tuple 0 _ (by simp)
  have h1 : pf 1 (tuple [c, unary x]) = unary x := pf_tuple 1 _ (by simp)
  simp only [step, bit, h0, h1, one_eq]
  simp [unary, Nat.add_comm]

theorem step_garbage (v : Word) : ∀ i, ∃ x, step^[i+1] v = tuple [pf 0 v, unary x] ∧
    x ≤ 2 * (pf 1 v).length + (pf 0 v).length := by
  intro i
  induction i with
  | zero =>
    refine ⟨(pf 1 v).length * (one v ++ bit v).length, rfl, ?_⟩
    simp only [one_eq, bit, unary, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]
    split_ifs <;> omega
  | succ i ih =>
    obtain ⟨x, hx, hb⟩ := ih
    refine ⟨x * (1 + if x + x ≤ (pf 0 v).length then 1 else 0), ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hx, step_tuple]
    · split_ifs with h <;> omega

theorem step_good (c : Word) (s : ℕ) (hc : 2 ^ s ≤ c.length) :
    ∀ i ≤ s, step^[i] (tuple [c, [true]]) = tuple [c, unary (2 ^ i)] := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega), step_tuple]
    have : 2 ^ i + 2 ^ i ≤ c.length := by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hi
      rw [pow_succ] at this; omega
    simp [this, pow_succ]

noncomputable def itr (u : Word) : Word :=
  step^[(u.takeWhile id).length] (u.drop ((u.takeWhile id).length + 1))

theorem fp_itr : FP itr := by
  obtain ⟨A0, a0, h0⟩ := fp_length (pf_fp 0)
  obtain ⟨A1, a1, h1⟩ := fp_length (pf_fp 1)
  refine fp_iterate_of_fp step fp_step (8 * (A0 + A1) + 3) (a0 + a1 + 1) (fun u i _ => ?_)
  set rest := u.drop ((u.takeWhile id).length + 1)
  have hr : rest.length ≤ u.length := by simp [rest]
  have hp : ∀ (A a L : ℕ), polyBound A a L ≤ (A0 + A1 + A) * (L + 1) ^ (a0 + a1 + a) := by
    intro A a L; unfold polyBound
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have e0 := le_trans (h0 rest) (polyBound_mono (A := A0) (a := a0) hr)
  have e1 := le_trans (h1 rest) (polyBound_mono (A := A1) (a := a1) hr)
  have q0 : polyBound A0 a0 u.length ≤ (A0 + A1) * (u.length + 1) ^ (a0 + a1) := by
    unfold polyBound; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have q1 : polyBound A1 a1 u.length ≤ (A0 + A1) * (u.length + 1) ^ (a0 + a1) := by
    unfold polyBound; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have big : (u.length + 1) ^ (a0 + a1) ≤ (u.length + 1) ^ (a0 + a1 + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have one_le : u.length + 1 ≤ (u.length + 1) ^ (a0 + a1 + 1) := by
    calc u.length + 1 = (u.length + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hP := Nat.one_le_pow (a0 + a1) (u.length + 1) (by omega)
  unfold polyBound
  cases i with
  | zero =>
    simp only [Function.iterate_zero, id]
    have expand : (8 * (A0 + A1) + 3) * (u.length + 1) ^ (a0 + a1 + 1) =
        8 * ((A0 + A1) * (u.length + 1) ^ (a0 + a1 + 1)) + 3 * (u.length + 1) ^ (a0 + a1 + 1) := by ring
    omega
  | succ i =>
    obtain ⟨x, hx, hb⟩ := step_garbage rest i
    rw [hx]
    simp only [tuple, frame, unary, List.flatMap_cons, List.flatMap_nil, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil]
    have hmul : (A0 + A1) * (u.length + 1) ^ (a0 + a1) ≤ (A0 + A1) * (u.length + 1) ^ (a0 + a1 + 1) :=
      Nat.mul_le_mul_left _ big
    have expand : (8 * (A0 + A1) + 3) * (u.length + 1) ^ (a0 + a1 + 1) =
        8 * ((A0 + A1) * (u.length + 1) ^ (a0 + a1 + 1)) + 3 * (u.length + 1) ^ (a0 + a1 + 1) := by ring
    omega


/-- prefix coins -/
theorem sum_take {R5 d : ℕ} (g : Word → ℝ) :
    ∑ r : Fin (R5 + d) → Bool, g ((List.ofFn r).take R5) = 2^d * ∑ r : Fin R5 → Bool, g (List.ofFn r) := by
  rw [← (Fin.appendEquiv R5 d).sum_comp]
  rw [Fintype.sum_prod_type]
  have : ∀ (a : Fin R5 → Bool) (b : Fin d → Bool),
      (List.ofFn ((Fin.appendEquiv R5 d) (a, b))).take R5 = List.ofFn a := by
    intro a b; show (List.ofFn (Fin.append a b)).take R5 = _
    rw [List.ofFn_fin_append]; simp
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]; push_cast; rfl

theorem dollars_take {R5 R : ℕ} (h : R5 ≤ R) (g : Word → ℝ) :
    dollars R (fun r => g ((List.ofFn r).take R5)) = dollars R5 (fun r => g (List.ofFn r)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold dollars
  rw [sum_take g, pow_add]
  field_simp

theorem sum_prefix {X : Type} [Fintype X] (D : X → ℝ) (hD : ∑ x, D x = 1) {m5 d : ℕ}
    (H : (Fin m5 → X) → ℝ) :
    ∑ xs : Fin (m5 + d) → X, (∏ i, D (xs i)) * H (fun i => xs (Fin.castAdd d i)) =
      ∑ ys : Fin m5 → X, (∏ i, D (ys i)) * H ys := by
  rw [← (Fin.appendEquiv m5 d).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.appendEquiv_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have hz : ∑ zs : Fin d → X, ∏ i, D (zs i) = 1 := by
    rw [← Fintype.prod_sum (fun _ : Fin d => D)]; simp [hD]
  refine Finset.sum_congr rfl (fun ys _ => ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum, hz, mul_one]


theorem sum_prefix_le {X : Type} [Fintype X] (D : X → ℝ) (hD : ∑ x, D x = 1) {m5 m : ℕ}
    (h : m5 ≤ m) (H : (Fin m5 → X) → ℝ) :
    ∑ xs : Fin m → X, (∏ i, D (xs i)) * H (fun i => xs (Fin.castLE h i)) =
      ∑ ys : Fin m5 → X, (∏ i, D (ys i)) * H ys := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact sum_prefix D hD H

def flat {n m : ℕ} (f : Cube n → Bool) (xs : Fin m → Cube n) : Word :=
  (List.ofFn (fun i => (List.ofFn (xs i)) ++ [f (xs i)])).flatten

theorem flat_length {n m : ℕ} (f : Cube n → Bool) (xs : Fin m → Cube n) :
    (flat f xs).length = m * (n + 1) := by
  simp [flat, List.length_flatten, List.sum_ofFn]

theorem flat_take {n m5 m : ℕ} (h : m5 ≤ m) (f : Cube n → Bool) (xs : Fin m → Cube n) :
    (flat f xs).take (m5 * (n + 1)) = flat f (fun i => xs (Fin.castLE h i)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold flat
  rw [List.ofFn_add, List.flatten_append, List.take_append_of_le_length
    (by simp [List.length_flatten, List.sum_ofFn]), List.take_of_length_le
    (by simp [List.length_flatten, List.sum_ofFn])]

theorem trainingInput_eq {n m : ℕ} (P : Word) (f : Cube n → Bool) (xs : Fin m → Cube n) :
    trainingInput P f xs = tuple [P, flat f xs] := rfl


def clipw (v : Word) (k : ℕ) : Word := v.take k ++ List.replicate (k - v.length) false

theorem clipw_length (v : Word) (k : ℕ) : (clipw v k).length = k := by
  simp [clipw]; omega

theorem clipw_of_le (v : Word) (k : ℕ) (h : k ≤ v.length) : clipw v k = v.take k := by
  simp [clipw, Nat.sub_eq_zero_of_le h]


theorem cube_of_length {N : ℕ} (l : Word) (hl : l.length = N) : ∃ c : Cube N, List.ofFn c = l := by
  subst hl; exact ⟨fun i => l.get i, List.ofFn_get l⟩

theorem coin_distribution (n : ℕ) : distribution (coinDist n) := by
  refine ⟨fun _ => by unfold coinDist; positivity, ?_⟩
  simp [coinDist, Finset.card_univ]


/-! ### Juntas are small decision trees -/

def build {n : ℕ} (f : Cube n → Bool) : List (Fin n) → Cube n → BT n
  | [], x0 => .leaf (f x0)
  | i :: l, x0 => .node i (build f l (Function.update x0 i false)) (build f l (Function.update x0 i true))

theorem build_nodes {n : ℕ} (f : Cube n → Bool) : ∀ (l : List (Fin n)) (x0 : Cube n),
    (build f l x0).nodes + 1 = 2 ^ (l.length + 1) := by
  intro l
  induction l with
  | nil => intro x0; simp [build, BT.nodes]
  | cons i l ih =>
    intro x0
    simp only [build, BT.nodes, List.length_cons]
    have h1 := ih (Function.update x0 i false)
    have h2 := ih (Function.update x0 i true)
    rw [pow_succ]; omega

theorem build_predict {n : ℕ} (f : Cube n → Bool) (x : Cube n) : ∀ (l : List (Fin n)) (x0 : Cube n),
    (build f l x0).predict x = f (fun j => if j ∈ l then x j else x0 j) := by
  intro l
  induction l with
  | nil => intro x0; simp [build, BT.predict]
  | cons i l ih =>
    intro x0
    simp only [build, BT.predict]
    cases hx : x i
    · rw [if_neg (by simp), ih]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp [hx]
      · simp [hj]
    · rw [if_pos rfl, ih]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp [hx]
      · simp [hj]

theorem bt_of_junta {n s : ℕ} {f : Cube n → Bool} (hf : junta n s f) :
    ∃ T : BT n, T.nodes ≤ 2 ^ s + 2 ^ s ∧ ∀ x, T.predict x = f x := by
  obtain ⟨u, hu, hdep⟩ := hf
  refine ⟨build f u.toList (fun _ => false), ?_, fun x => ?_⟩
  · have h := build_nodes f u.toList (fun _ => false)
    rw [Finset.length_toList] at h
    have : 2 ^ (u.card + 1) ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  · rw [build_predict]
    exact hdep _ _ (fun i hi => by simp [hi])

/-! ### The input translation, with `2^s` computed by capped doubling -/

noncomputable def fw (w : Word) : Word := clipw (pf 3 (pf 0 w)) (one w).length
noncomputable def uw (w : Word) : Word := pf 1 (pf 0 w) ++ fw w ++ tuple [pf 1 w, one w]
noncomputable def ew (w : Word) : Word := pf 1 (itr (uw w))
noncomputable def lenw (w : Word) : Word := pf 0 (pf 0 w) ++ (ew w ++ ew w) ++ pf 2 (pf 0 w)
noncomputable def m5w (B5 k5 : ℕ) (w : Word) : Word := unary (polyBound B5 k5 (lenw w).length)
noncomputable def cntw (B5 k5 : ℕ) (w : Word) : Word :=
  unary ((m5w B5 k5 w).length * (pf 0 (pf 0 w)).length) ++ m5w B5 k5 w
noncomputable def Tw (B5 k5 : ℕ) (w : Word) : Word :=
  tuple [tuple [pf 0 (pf 0 w), ew w ++ ew w] ++ tuple [pf 2 (pf 0 w), pf 3 (pf 0 w)],
    clipw (pf 1 w) (cntw B5 k5 w).length]

theorem fp_ew : FP ew := by
  have hfw : FP fw := fp_clip_len _ _ (fp_comp _ _ (pf_fp 0) (pf_fp 3)) fp_one
  have huw : FP uw := fp_concat _ _ (fp_concat _ _ (fp_comp _ _ (pf_fp 0) (pf_fp 1)) hfw)
    (fp_tuple2 _ _ (pf_fp 1) fp_one)
  exact fp_comp (fun w => itr (uw w)) (pf 1) (fp_comp _ _ huw fp_itr) (pf_fp 1)

theorem fp_Tw (B5 k5 : ℕ) : FP (Tw B5 k5) := by
  have a := fp_comp _ _ (pf_fp 0) (pf_fp 0)
  have c := fp_comp _ _ (pf_fp 0) (pf_fp 2)
  have d := fp_comp _ _ (pf_fp 0) (pf_fp 3)
  have hee : FP (fun w => ew w ++ ew w) := fp_concat _ _ fp_ew fp_ew
  have hl : FP lenw := fp_concat _ _ (fp_concat _ _ a hee) c
  have hm : FP (m5w B5 k5) := fp_comp lenw (fun v => unary (polyBound B5 k5 v.length)) hl
    (fp_polyBound B5 k5)
  have hc : FP (cntw B5 k5) := fp_concat _ _ (fp_unary_mul _ _ hm a) hm
  exact fp_tuple2 _ _ (fp_concat _ _ (fp_tuple2 _ _ a hee) (fp_tuple2 _ _ c d))
    (fp_clip_len _ _ (pf_fp 1) hc)

theorem takeWhile_unary (s : ℕ) (r : Word) :
    (unary s ++ false :: r).takeWhile id = unary s := by
  induction s with
  | zero => simp [unary]
  | succ s ih => simp only [unary, List.replicate_succ, List.cons_append] at ih ⊢; simp [ih]

theorem ew_eq (n s t : ℕ) (P : Word) (hP : P = tuple [unary n, unary s, unary t, []]) (S : Word)
    (hS : 2 ^ s ≤ S.length) : ew (tuple [P, S]) = unary (2 ^ s) := by
  have h0 : pf 0 (tuple [P, S]) = P := pf_tuple 0 _ (by simp)
  have h1 : pf 1 (tuple [P, S]) = S := pf_tuple 1 _ (by simp)
  have q1 : pf 1 P = unary s := by rw [hP]; exact pf_tuple 1 _ (by simp)
  have q3 : pf 3 P = [] := by rw [hP]; exact pf_tuple 3 _ (by simp)
  have hu : uw (tuple [P, S]) = unary s ++ false :: tuple [S, [true]] := by
    simp only [uw, fw, h0, h1, q1, q3, one_eq]; simp [clipw]
  have hi : itr (unary s ++ false :: tuple [S, [true]]) = tuple [S, unary (2 ^ s)] := by
    unfold itr
    rw [takeWhile_unary]
    have : (unary s ++ false :: tuple [S, [true]]).drop ((unary s).length + 1) = tuple [S, [true]] := by
      simp [unary, List.drop_append]
    rw [this]
    simpa [unary] using step_good S s hS s le_rfl
  unfold ew; rw [hu, hi]; exact pf_tuple 1 _ (by simp)

theorem Tw_eq (B5 k5 n s t : ℕ) {m m5 : ℕ} (hm : m5 = polyBound B5 k5 (n + (2 ^ s + 2 ^ s) + t))
    (h : m5 ≤ m) (hcap : 2 ^ s ≤ m * (n + 1)) (f : Cube n → Bool) (xs : Fin m → Cube n) :
    Tw B5 k5 (tuple [tuple [unary n, unary s, unary t, []], flat f xs]) =
      tuple [tuple [unary n, unary (2 ^ s + 2 ^ s), unary t, []],
        flat f (fun i => xs (Fin.castLE h i))] := by
  have h0 : pf 0 (tuple [tuple [unary n, unary s, unary t, []], flat f xs]) =
      tuple [unary n, unary s, unary t, []] := pf_tuple 0 _ (by simp)
  have h1 : pf 1 (tuple [tuple [unary n, unary s, unary t, []], flat f xs]) = flat f xs :=
    pf_tuple 1 _ (by simp)
  have q0 : pf 0 (tuple [unary n, unary s, unary t, []]) = unary n := pf_tuple 0 _ (by simp)
  have q2 : pf 2 (tuple [unary n, unary s, unary t, []]) = unary t := pf_tuple 2 _ (by simp)
  have q3 : pf 3 (tuple [unary n, unary s, unary t, []]) = [] := pf_tuple 3 _ (by simp)
  have he : ew (tuple [tuple [unary n, unary s, unary t, []], flat f xs]) = unary (2 ^ s) :=
    ew_eq n s t _ rfl _ (by rw [flat_length]; exact hcap)
  have hc : (cntw B5 k5 (tuple [tuple [unary n, unary s, unary t, []], flat f xs])).length
      = m5 * (n + 1) := by
    simp only [cntw, m5w, lenw, h0, q0, q2, he]
    simp only [unary, List.length_append, List.length_replicate, hm]
    ring
  have hle : m5 * (n + 1) ≤ (flat f xs).length := by
    rw [flat_length]; exact Nat.mul_le_mul_right _ h
  unfold Tw
  rw [h0, h1, q0, q2, q3, he, hc, clipw_of_le _ _ hle, flat_take h]
  simp [tuple, unary]


theorem Tw_length (B5 k5 n s t : ℕ) {m m5 : ℕ} (hm : m5 = polyBound B5 k5 (n + (2 ^ s + 2 ^ s) + t))
    (h : m5 ≤ m) (hcap : 2 ^ s ≤ m * (n + 1)) (f : Cube n → Bool) (xs : Fin m → Cube n) :
    (Tw B5 k5 (tuple [tuple [unary n, unary s, unary t, []], flat f xs])).length ≤
      5 * (tuple [tuple [unary n, unary s, unary t, []], flat f xs]).length := by
  rw [Tw_eq B5 k5 n s t hm h hcap]
  simp only [tuple, frame, unary, List.flatMap_cons, List.flatMap_nil, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil, flat_length]
  have : m5 * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right _ h
  generalize 2 ^ s = P at *
  omega

/-! ### The reduction learner -/

noncomputable def redLearner (L5 : Sampler Word Word) (B5 k5 : ℕ) : Sampler Word Word where
  B := L5.B * 5 ^ L5.k
  k := L5.k
  sample w r := L5.sample (Tw B5 k5 w) (clipw r (polyBound L5.B L5.k (Tw B5 k5 w).length))

theorem fast_red (L5 : Sampler Word Word) (B5 k5 : ℕ) (hL : fastSampler id id L5) :
    fastSampler id id (redLearner L5 B5 k5) := by
  obtain ⟨F5, hF5, hF5'⟩ := hL
  have hT0 : FP (fun z => Tw B5 k5 (pf 0 z)) := fp_comp _ _ (pf_fp 0) (fp_Tw B5 k5)
  have hR : FP (fun z => unary (polyBound L5.B L5.k (Tw B5 k5 (pf 0 z)).length)) :=
    fp_comp (fun z => Tw B5 k5 (pf 0 z)) (fun v => unary (polyBound L5.B L5.k v.length)) hT0
      (fp_polyBound _ _)
  have hC := fp_clip_len _ _ (pf_fp 1) hR
  have hIn := fp_tuple2 _ _ hT0 hC
  refine ⟨_, fp_comp _ F5 hIn hF5, fun x r hr => ?_⟩
  have e0 : pf 0 (tuple [id x, r]) = x := pf_tuple 0 _ (by simp)
  have e1 : pf 1 (tuple [id x, r]) = r := pf_tuple 1 _ (by simp)
  simp only [e0, e1, unary, List.length_replicate]
  exact hF5' (Tw B5 k5 x) _ (by simp [randLen]; omega)

theorem tcs6543_of_tcs7294 (h : tcs7294) : tcs6543 := by
  obtain ⟨L5, B5, k5, hfast, hL5⟩ := h
  refine ⟨redLearner L5 B5 k5, (B5 + 1) * 2 ^ k5, k5 + 1, fast_red L5 B5 k5 hfast, ?_⟩
  intro n s t b hn ht hb f D hf hD hU
  have hDc : D = coinDist n := hU rfl
  subst hDc
  have spec := hL5 n (2 ^ s + 2 ^ s) t b hn ht hb f (coinDist n) (bt_of_junta hf.2) hD
    (fun _ => rfl)
  simp only [id, ↓reduceIte] at spec ⊢
  obtain ⟨hout5, hfit5⟩ := spec
  set m5 := polyBound B5 k5 (n + (2 ^ s + 2 ^ s) + t) with hm5
  set m := polyBound ((B5 + 1) * 2 ^ k5) (k5 + 1) (n + 2 ^ s + t) with hm
  have hX : 1 ≤ n + 2 ^ s + t + 1 := by generalize 2 ^ s = P; omega
  have hle : m5 ≤ m := by
    rw [hm5, hm, polyBound, polyBound, pow_succ]
    calc B5 * (n + (2 ^ s + 2 ^ s) + t + 1) ^ k5
        ≤ B5 * (2 * (n + 2 ^ s + t + 1)) ^ k5 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by generalize 2 ^ s = P; omega) _)
      _ = (B5 * 2 ^ k5) * (n + 2 ^ s + t + 1) ^ k5 * 1 := by rw [mul_pow]; ring
      _ ≤ ((B5 + 1) * 2 ^ k5) * ((n + 2 ^ s + t + 1) ^ k5 * (n + 2 ^ s + t + 1)) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hX
  have hcap : 2 ^ s ≤ m * (n + 1) := by
    have h1 : 1 ≤ (B5 + 1) * 2 ^ k5 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h2 : 1 ≤ (n + 2 ^ s + t + 1) ^ k5 := Nat.one_le_pow _ _ (by omega)
    have h3 : n + 2 ^ s + t + 1 ≤ m := by
      rw [hm, polyBound, pow_succ]
      calc n + 2 ^ s + t + 1 = 1 * (1 * (n + 2 ^ s + t + 1)) := by ring
        _ ≤ _ := by rw [← mul_assoc, mul_assoc]; exact Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)
    calc 2 ^ s ≤ m * 1 := by omega
      _ ≤ m * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  have hT : ∀ xs : Fin m → Cube n,
      Tw B5 k5 (trainingInput (tuple [unary n, unary s, unary t, []]) f xs) =
        trainingInput (tuple [unary n, unary (2 ^ s + 2 ^ s), unary t, []]) f
          (fun i => xs (Fin.castLE hle i)) := fun xs => Tw_eq B5 k5 n s t hm5 hle hcap f xs
  have hR : ∀ xs : Fin m → Cube n,
      polyBound L5.B L5.k (Tw B5 k5 (trainingInput (tuple [unary n, unary s, unary t, []]) f xs)).length
        ≤ randLen (redLearner L5 B5 k5) id (trainingInput (tuple [unary n, unary s, unary t, []]) f xs) := by
    intro xs
    have hl := Tw_length B5 k5 n s t hm5 hle hcap f xs
    rw [← trainingInput_eq] at hl
    simp only [randLen, redLearner, id, polyBound]
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine ⟨fun xs coins => ?_, ?_⟩
  · obtain ⟨c5, hc5⟩ := cube_of_length (clipw (List.ofFn coins)
      (polyBound L5.B L5.k (Tw B5 k5 (trainingInput (tuple [unary n, unary s, unary t, []]) f xs)).length))
      (N := randLen L5 id (trainingInput (tuple [unary n, unary (2 ^ s + 2 ^ s), unary t, []]) f
          (fun i => xs (Fin.castLE hle i))))
      (by rw [clipw_length, randLen, hT]; rfl)
    obtain ⟨hc, h1, h2, h3, h4⟩ := hout5 (fun i => xs (Fin.castLE hle i)) c5
    refine ⟨hc, h1, h2, h3, ?_⟩
    rw [h4, hc5]; simp only [redLearner]; rw [hT]; rfl
  · have hmean : ∀ (G : Word → ℝ) (xs : Fin m → Cube n),
        mean (redLearner L5 B5 k5) id (trainingInput (tuple [unary n, unary s, unary t, []]) f xs) G =
          mean L5 id (trainingInput (tuple [unary n, unary (2 ^ s + 2 ^ s), unary t, []]) f
            (fun i => xs (Fin.castLE hle i))) G := by
      intro G xs
      rw [← hT xs]
      unfold mean
      have hcl : ∀ r : Cube (randLen (redLearner L5 B5 k5) id
          (trainingInput (tuple [unary n, unary s, unary t, []]) f xs)),
          (redLearner L5 B5 k5).sample (trainingInput (tuple [unary n, unary s, unary t, []]) f xs)
            (List.ofFn r) =
          L5.sample (Tw B5 k5 (trainingInput (tuple [unary n, unary s, unary t, []]) f xs))
            ((List.ofFn r).take (randLen L5 id
              (Tw B5 k5 (trainingInput (tuple [unary n, unary s, unary t, []]) f xs)))) := by
        intro r
        show L5.sample (Tw B5 k5 _) (clipw (List.ofFn r) _) = _
        rw [clipw_of_le _ _ ((hR xs).trans List.length_ofFn.ge)]
        rfl
      simp only [hcl]
      exact dollars_take (hR xs) (fun v => G (L5.sample _ v))
    have hDsum : ∑ x, coinDist n x = 1 := hD.2
    have key : fit (redLearner L5 B5 k5) (tuple [unary n, unary s, unary t, []]) f (coinDist n) m
        (1 / (t:ℝ)) = fit L5 (tuple [unary n, unary (2 ^ s + 2 ^ s), unary t, []]) f (coinDist n) m5
        (1 / (t:ℝ)) := by
      unfold fit
      simp only [hmean]
      exact sum_prefix_le (coinDist n) hDsum hle (fun ys => mean L5 id
        (trainingInput (tuple [unary n, unary (2 ^ s + 2 ^ s), unary t, []]) f ys) _)
    show fit (redLearner L5 B5 k5) (tuple [unary n, unary s, unary t, []]) f (coinDist n) m
        (1 / (t:ℝ)) ≥ 2 / 3
    rw [key]
    exact hfit5

end JuntaDT

theorem solution : Atlas500.B.tcs6543 := JuntaDT.tcs6543_of_tcs7294 TCS500.Atlas.TCS7294
