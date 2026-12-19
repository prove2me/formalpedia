-- Prove2me | solution 1 for TCS500.Atlas.TCS7294
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T06:02:24.059188+00:00
-- url     : https://prove2.me/submissions/8a924a83-5736-44c4-b607-b9ae420fefc4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_45.hex_56.Def_TCS500_B_Learning
import Theorems.hex_ad.hex_c6.Thm_Atlas500_B_fp_comp
import Theorems.hex_5b.hex_68.Thm_Atlas500_B_fp_concat
import Theorems.hex_ea.hex_65.Thm_Atlas500_B_fp_tuple2
import Theorems.hex_ed.hex_ef.Thm_Atlas500_B_fp_field
import Theorems.hex_fc.hex_87.Thm_Atlas500_B_fp_clip_len
import Theorems.hex_45.hex_ee.Thm_Atlas500_B_fp_polyBound
import Theorems.hex_67.hex_0e.Thm_Atlas500_B_fp_unary_mul
import Theorems.hex_86.hex_13.Thm_TCS500_Atlas_TCS5358
open Atlas500.B
open scoped BigOperators

namespace DT2DNF

theorem bt_dnf {n : ℕ} (T : BT n) : ∃ terms : List (List (Fin n × Bool)),
    terms.length ≤ T.nodes ∧ ∀ x, T.predict x = terms.any (fun t => t.all (fun l => x l.1 == l.2)) := by
  induction T with
  | leaf b =>
    cases b
    · exact ⟨[], by simp [BT.nodes], fun x => by simp [BT.predict]⟩
    · exact ⟨[[]], by simp [BT.nodes], fun x => by simp [BT.predict]⟩
  | node i l r ihl ihr =>
    obtain ⟨tl, hl1, hl2⟩ := ihl
    obtain ⟨tr, hr1, hr2⟩ := ihr
    refine ⟨tl.map (List.cons (i, false)) ++ tr.map (List.cons (i, true)), ?_, fun x => ?_⟩
    · simp [BT.nodes]; omega
    · cases hx : x i <;> simp [BT.predict, hx, hl2, hr2, List.any_map, Function.comp_def]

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

/-! ### The input translation -/

noncomputable def pf (i : ℕ) : Word → Word := Classical.choose (fp_field i)
theorem pf_fp (i : ℕ) : FP (pf i) := (Classical.choose_spec (fp_field i)).1
theorem pf_tuple (i : ℕ) (xs : List Word) (hi : i < xs.length) : pf i (tuple xs) = xs[i] :=
  (Classical.choose_spec (fp_field i)).2 xs hi

def clipw (v : Word) (k : ℕ) : Word := v.take k ++ List.replicate (k - v.length) false

theorem clipw_length (v : Word) (k : ℕ) : (clipw v k).length = k := by
  simp [clipw]; omega

theorem clipw_of_le (v : Word) (k : ℕ) (h : k ≤ v.length) : clipw v k = v.take k := by
  simp [clipw, Nat.sub_eq_zero_of_le h]

noncomputable def lenw (w : Word) : Word :=
  pf 0 (pf 0 w) ++ pf 1 (pf 0 w) ++ pf 2 (pf 0 w) ++ pf 2 (pf 0 w)

noncomputable def m5w (B5 k5 : ℕ) (w : Word) : Word := unary (polyBound B5 k5 (lenw w).length)

noncomputable def cntw (B5 k5 : ℕ) (w : Word) : Word :=
  unary ((m5w B5 k5 w).length * (pf 0 (pf 0 w)).length) ++ m5w B5 k5 w

noncomputable def Tw (B5 k5 : ℕ) (w : Word) : Word :=
  tuple [tuple [pf 0 (pf 0 w), pf 1 (pf 0 w)] ++ tuple [pf 2 (pf 0 w), pf 2 (pf 0 w)],
    clipw (pf 1 w) (cntw B5 k5 w).length]

theorem fp_lenw : FP lenw := by
  have a := fp_comp _ _ (pf_fp 0) (pf_fp 0)
  have b := fp_comp _ _ (pf_fp 0) (pf_fp 1)
  have c := fp_comp _ _ (pf_fp 0) (pf_fp 2)
  exact fp_concat _ _ (fp_concat _ _ (fp_concat _ _ a b) c) c

theorem fp_m5w (B5 k5 : ℕ) : FP (m5w B5 k5) :=
  fp_comp lenw (fun v => unary (polyBound B5 k5 v.length)) fp_lenw (fp_polyBound B5 k5)

theorem fp_cntw (B5 k5 : ℕ) : FP (cntw B5 k5) :=
  fp_concat _ _ (fp_unary_mul _ _ (fp_m5w B5 k5) (fp_comp _ _ (pf_fp 0) (pf_fp 0))) (fp_m5w B5 k5)

theorem fp_Tw (B5 k5 : ℕ) : FP (Tw B5 k5) := by
  have a := fp_comp _ _ (pf_fp 0) (pf_fp 0)
  have b := fp_comp _ _ (pf_fp 0) (pf_fp 1)
  have c := fp_comp _ _ (pf_fp 0) (pf_fp 2)
  exact fp_tuple2 _ _ (fp_concat _ _ (fp_tuple2 _ _ a b) (fp_tuple2 _ _ c c))
    (fp_clip_len _ _ (pf_fp 1) (fp_cntw B5 k5))

theorem Tw_eq (B5 k5 n s t : ℕ) {m m5 : ℕ} (hm : m5 = polyBound B5 k5 (n + s + t + t)) (h : m5 ≤ m)
    (f : Cube n → Bool) (xs : Fin m → Cube n) :
    Tw B5 k5 (tuple [tuple [unary n, unary s, unary t, []], flat f xs]) =
      tuple [tuple [unary n, unary s, unary t, unary t], flat f (fun i => xs (Fin.castLE h i))] := by
  have h0 : pf 0 (tuple [tuple [unary n, unary s, unary t, []], flat f xs]) =
      tuple [unary n, unary s, unary t, []] := pf_tuple 0 _ (by simp)
  have h1 : pf 1 (tuple [tuple [unary n, unary s, unary t, []], flat f xs]) = flat f xs :=
    pf_tuple 1 _ (by simp)
  have q0 : pf 0 (tuple [unary n, unary s, unary t, []]) = unary n := pf_tuple 0 _ (by simp)
  have q1 : pf 1 (tuple [unary n, unary s, unary t, []]) = unary s := pf_tuple 1 _ (by simp)
  have q2 : pf 2 (tuple [unary n, unary s, unary t, []]) = unary t := pf_tuple 2 _ (by simp)
  have hc : (cntw B5 k5 (tuple [tuple [unary n, unary s, unary t, []], flat f xs])).length
      = m5 * (n + 1) := by
    simp only [cntw, m5w, lenw, h0, q0, q1, q2]
    simp only [unary, List.length_append, List.length_replicate, hm]
    ring
  have hle : m5 * (n + 1) ≤ (flat f xs).length := by
    rw [flat_length]; exact Nat.mul_le_mul_right _ h
  unfold Tw
  rw [h0, h1, q0, q1, q2, hc, clipw_of_le _ _ hle, flat_take h]
  simp [tuple]

theorem Tw_length (B5 k5 n s t : ℕ) {m m5 : ℕ} (hm : m5 = polyBound B5 k5 (n + s + t + t)) (h : m5 ≤ m)
    (f : Cube n → Bool) (xs : Fin m → Cube n) :
    (Tw B5 k5 (tuple [tuple [unary n, unary s, unary t, []], flat f xs])).length ≤
      2 * (tuple [tuple [unary n, unary s, unary t, []], flat f xs]).length := by
  rw [Tw_eq B5 k5 n s t hm h]
  simp only [tuple, frame, unary, List.flatMap_cons, List.flatMap_nil, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil, flat_length]
  have : m5 * (n + 1) ≤ m * (n + 1) := Nat.mul_le_mul_right _ h
  omega


/-! ### The reduction learner -/

noncomputable def redLearner (L5 : Sampler Word Word) (B5 k5 : ℕ) : Sampler Word Word where
  B := L5.B * 2 ^ L5.k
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

theorem cube_of_length {N : ℕ} (l : Word) (hl : l.length = N) : ∃ c : Cube N, List.ofFn c = l := by
  subst hl; exact ⟨fun i => l.get i, List.ofFn_get l⟩

theorem coin_distribution (n : ℕ) : distribution (coinDist n) := by
  refine ⟨fun _ => by unfold coinDist; positivity, ?_⟩
  simp [coinDist, Finset.card_univ]

theorem dnf_of_bt {n s : ℕ} {f : Cube n → Bool}
    (hf : ∃ T : BT n, T.nodes ≤ s ∧ ∀ x, T.predict x = f x) : DNF n s f := by
  obtain ⟨T, hTs, hTf⟩ := hf
  obtain ⟨terms, ht1, ht2⟩ := bt_dnf T
  refine ⟨?_, terms, le_trans ht1 hTs, fun x => by rw [← hTf, ht2]⟩
  have : 1 ≤ T.nodes := by cases T <;> (simp [BT.nodes]; try omega)
  omega

theorem tcs7294_of_tcs5358 (h : tcs5358) : tcs7294 := by
  obtain ⟨L5, B5, k5, hfast, hL5⟩ := h
  refine ⟨redLearner L5 B5 k5, B5 * 2 ^ k5, k5, fast_red L5 B5 k5 hfast, ?_⟩
  intro n s t b hn ht hb f D hf hD hU
  have hDc : D = coinDist n := hU rfl
  subst hDc
  have spec := hL5 n s t t hn (by omega) (by omega) f (coinDist n) (dnf_of_bt hf) hD
    (fun h => absurd h (by decide))
  simp only [id, Bool.false_eq_true, ↓reduceIte] at spec ⊢
  obtain ⟨hout5, hfit5⟩ := spec
  set m5 := polyBound B5 k5 (n + s + t + t) with hm5
  set m := polyBound (B5 * 2 ^ k5) k5 (n + s + t) with hm
  have hle : m5 ≤ m := by
    rw [hm5, hm, polyBound, polyBound, mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  -- the translation on actual inputs
  have hT : ∀ xs : Fin m → Cube n,
      Tw B5 k5 (trainingInput (tuple [unary n, unary s, unary t, []]) f xs) =
        trainingInput (tuple [unary n, unary s, unary t, unary t]) f
          (fun i => xs (Fin.castLE hle i)) := fun xs => Tw_eq B5 k5 n s t hm5 hle f xs
  have hR : ∀ xs : Fin m → Cube n,
      polyBound L5.B L5.k (Tw B5 k5 (trainingInput (tuple [unary n, unary s, unary t, []]) f xs)).length
        ≤ randLen (redLearner L5 B5 k5) id (trainingInput (tuple [unary n, unary s, unary t, []]) f xs) := by
    intro xs
    have hl := Tw_length B5 k5 n s t hm5 hle f xs
    rw [← trainingInput_eq] at hl
    simp only [randLen, redLearner, id, polyBound]
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine ⟨fun xs coins => ?_, ?_⟩
  · obtain ⟨c5, hc5⟩ := cube_of_length (clipw (List.ofFn coins)
      (polyBound L5.B L5.k (Tw B5 k5 (trainingInput (tuple [unary n, unary s, unary t, []]) f xs)).length))
      (N := randLen L5 id (trainingInput (tuple [unary n, unary s, unary t, unary t]) f
          (fun i => xs (Fin.castLE hle i))))
      (by rw [clipw_length, randLen, hT]; rfl)
    obtain ⟨hc, h1, h2, h3, h4⟩ := hout5 (fun i => xs (Fin.castLE hle i)) c5
    refine ⟨hc, h1, h2, h3, ?_⟩
    rw [h4, hc5]; simp only [redLearner]; rw [hT]; rfl
  · have hmean : ∀ (G : Word → ℝ) (xs : Fin m → Cube n),
        mean (redLearner L5 B5 k5) id (trainingInput (tuple [unary n, unary s, unary t, []]) f xs) G =
          mean L5 id (trainingInput (tuple [unary n, unary s, unary t, unary t]) f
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
        (1 / (t:ℝ)) = fit L5 (tuple [unary n, unary s, unary t, unary t]) f (coinDist n) m5
        (1 / (t:ℝ)) := by
      unfold fit
      simp only [hmean]
      exact sum_prefix_le (coinDist n) hDsum hle (fun ys => mean L5 id
        (trainingInput (tuple [unary n, unary s, unary t, unary t]) f ys) _)
    have hpow : (1 / 2 : ℝ) ^ t ≤ (1 / 2) ^ 3 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    show fit (redLearner L5 B5 k5) (tuple [unary n, unary s, unary t, []]) f (coinDist n) m
        (1 / (t:ℝ)) ≥ 2 / 3
    rw [key]
    linarith [hfit5]

end DT2DNF

theorem solution : Atlas500.B.tcs7294 := DT2DNF.tcs7294_of_tcs5358 TCS500.Atlas.TCS5358
