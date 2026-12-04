-- Prove2me | solution 1 for CompositeLB.DetLip.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:52:33.803308+00:00
-- url     : https://prove2.me/submissions/81340628-eb30-4fe7-9f79-5b1e05fb94f5

import Mathlib
import Definitions.hex_fc.hex_0d.Def_CompositeLB_DetLip_Model
import Theorems.hex_db.hex_6f.Thm_CompositeLB_DetLip_avgF_hard_min
import Theorems.hex_50.hex_55.Thm_CompositeLB_DetLip_suboptimality_bound
import Theorems.hex_17.hex_e7.Thm_CompositeLB_DetLip_lemma_2
import Theorems.hex_e0.hex_7e.Thm_CompositeLB_DetLip_lemma_3

open CompositeLB.DetLip ShorNonsmooth.AlmostDiff

namespace T1Aux

lemma subgrad_add {d : ℕ} {f g : E d → ℝ} {x G H : E d}
    (hf : IsSubgradient f x G) (hg : IsSubgradient g x H) :
    IsSubgradient (fun y => f y + g y) x (G + H) := by
  intro y; have := hf y; have := hg y; simp only [inner_add_left] at *; linarith

lemma subgrad_smul {d : ℕ} {f : E d → ℝ} {x G : E d} (c : ℝ) (hc : 0 ≤ c)
    (hf : IsSubgradient f x G) : IsSubgradient (fun y => c * f y) x (c • G) := by
  intro y; have := hf y; rw [inner_smul_left]; simp only [RCLike.conj_to_real]
  nlinarith

lemma subgrad_const {d : ℕ} (x : E d) (c : ℝ) : IsSubgradient (fun _ => c) x 0 := by
  intro y; simp

lemma subgrad_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → E d → ℝ) (x : E d)
    (h : ∀ i ∈ s, ∃ G, IsSubgradient (f i) x G) :
    ∃ G, IsSubgradient (fun y => ∑ i ∈ s, f i y) x G := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by intro y; simp⟩
  | insert a s ha ih =>
    obtain ⟨G, hG⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨H, hH⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨G + H, ?_⟩
    have := subgrad_add hG hH
    simpa [Finset.sum_insert ha] using this

lemma subgrad_abs {d : ℕ} (c : ℝ) (w x : E d) :
    ∃ G, IsSubgradient (fun y => |c - inner ℝ y w|) x G := by
  by_cases h : 0 ≤ c - inner ℝ x w
  · refine ⟨-w, fun y => ?_⟩
    show |c - inner ℝ y w| - |c - inner ℝ x w| ≥ inner ℝ (-w) (y - x)
    rw [inner_neg_left, inner_sub_right, real_inner_comm y w, real_inner_comm x w] at *
    rw [abs_of_nonneg h]; have := le_abs_self (c - inner ℝ y w); linarith
  · refine ⟨w, fun y => ?_⟩
    show |c - inner ℝ y w| - |c - inner ℝ x w| ≥ inner ℝ w (y - x)
    rw [inner_sub_right, real_inner_comm y w, real_inner_comm x w] at *
    rw [abs_of_neg (lt_of_not_ge h)]; have := neg_abs_le (c - inner ℝ y w); linarith

lemma hardFt_subgrad {d : ℕ} (b : ℝ) (k : ℕ) (v : ℕ → E d) (δ : ℕ → ℝ)
    (hδ : ∀ r, 0 ≤ δ r) (t : ℕ) (x : E d) : ∃ G, IsSubgradient (hardFt b k v δ t) x G := by
  obtain ⟨G1, h1⟩ := subgrad_abs b (v 0) x
  have h1' := subgrad_smul (1 / Real.sqrt 2) (by positivity) h1
  obtain ⟨G2, h2⟩ := subgrad_sum (Finset.Ico 1 t)
    (fun r y => δ r * |inner ℝ y (v (r - 1)) - inner ℝ y (v r)|) x (by
      intro r _
      obtain ⟨G, hG⟩ := subgrad_abs 0 (v (r - 1) - v r) x
      refine ⟨δ r • G, ?_⟩
      have := subgrad_smul (δ r) (hδ r) (f := fun y => |0 - inner ℝ y (v (r - 1) - v r)|)
        (G := G) hG
      intro y; have := this y
      have e : ∀ z : E d, |0 - inner ℝ z (v (r - 1) - v r)| =
          |inner ℝ z (v (r - 1)) - inner ℝ z (v r)| := by
        intro z; rw [inner_sub_right, zero_sub, abs_neg]
      simp only [e] at this
      simpa only [inner_smul_left, RCLike.conj_to_real] using this)
  have h2' := subgrad_smul (1 / (2 * Real.sqrt (k : ℝ))) (by positivity) h2
  exact ⟨_, subgrad_add h1' h2'⟩

lemma hardFt_cont {d : ℕ} (b : ℝ) (k : ℕ) (v : ℕ → E d) (δ : ℕ → ℝ) (t : ℕ) :
    Continuous (hardFt b k v δ t) := by
  unfold hardFt
  fun_prop

lemma prox_exists {d : ℕ} (g : E d → ℝ) (hg : Continuous g) (β : ℝ) (x : E d) :
    ∃ u, IsProx g (Metric.closedBall (0 : E d) 1) β x u := by
  obtain ⟨u, hu, hmin⟩ := (isCompact_closedBall (0 : E d) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (f := fun w => g w + β / 2 * ‖x - w‖ ^ 2) (by fun_prop)
  exact ⟨u, hu, fun w hw => hmin hw⟩

lemma hardF_eq_hardFt {d : ℕ} (b : ℝ) (k : ℕ) (v : ℕ → E d) (δ : ℕ → ℝ) :
    hardF b k v δ = hardFt b k v δ (k + 1) := by
  funext x; unfold hardF hardFt; rfl

lemma hardF_val {d k : ℕ} (b : ℝ) (v : ℕ → E d) (δ : ℕ → ℝ)
    (t : ℕ) (ht : 1 ≤ t) (htk : t ≤ k) (hδt : δ t = 0) (x : E d)
    (hx : ∀ r, t ≤ r → r ≤ k → inner ℝ x (v r) = 0) :
    hardF b k v δ x = hardFt b k v δ t x := by
  unfold hardF hardFt
  congr 2
  have hsplit : Finset.Icc 1 k = Finset.Ico 1 t ∪ Finset.Icc t k := by
    ext r; simp; omega
  rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro r; simp; omega)]
  rw [Finset.sum_eq_zero (s := Finset.Icc t k), add_zero]
  intro r hr
  simp only [Finset.mem_Icc] at hr
  rcases eq_or_lt_of_le hr.1 with h | h
  · subst h; simp [hδt]
  · rw [hx r hr.1 hr.2, hx (r - 1) (by omega) (by omega)]; simp

lemma convex_of_subgrad {d : ℕ} (g : E d → ℝ) (h : ∀ x, ∃ G, IsSubgradient g x G)
    (S : Set (E d)) (hS : Convex ℝ S) : ConvexOn ℝ S g := by
  refine ⟨hS, ?_⟩
  intro x _ y _ a c ha hc hac
  obtain ⟨G, hG⟩ := h (a • x + c • y)
  have h1 := hG x; have h2 := hG y
  have hc' : c = 1 - a := by linarith
  subst hc'
  have e1 : x - (a • x + (1 - a) • y) = (1 - a) • (x - y) := by module
  have e2 : y - (a • x + (1 - a) • y) = (-a) • (x - y) := by module
  rw [e1, inner_smul_right] at h1
  rw [e2, inner_smul_right] at h2
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left (ge_iff_le.mp h1) ha,
    mul_le_mul_of_nonneg_left (ge_iff_le.mp h2) hc]

lemma hardF_sub_le {d k : ℕ} (b : ℝ) (v : ℕ → E d) (δ : ℕ → ℝ)
    (hδ : ∀ r, δ r = 0 ∨ δ r = 1) (x y : E d) :
    hardF b k v δ x - hardF b k v δ y ≤ 1 / Real.sqrt 2 * |inner ℝ (x - y) (v 0)| +
      1 / (2 * Real.sqrt (k : ℝ)) * ∑ r ∈ Finset.Icc 1 k,
        |inner ℝ (x - y) (v (r - 1)) - inner ℝ (x - y) (v r)| := by
  unfold hardF
  have h0 : |b - inner ℝ x (v 0)| - |b - inner ℝ y (v 0)| ≤ |inner ℝ (x - y) (v 0)| := by
    have := abs_sub_abs_le_abs_sub (b - inner ℝ x (v 0)) (b - inner ℝ y (v 0))
    rw [inner_sub_left]; rw [show b - inner ℝ x (v 0) - (b - inner ℝ y (v 0)) =
      -(inner ℝ x (v 0) - inner ℝ y (v 0)) by ring, abs_neg] at this; exact this
  have h1 : ∑ r ∈ Finset.Icc 1 k, δ r * |inner ℝ x (v (r - 1)) - inner ℝ x (v r)| -
      ∑ r ∈ Finset.Icc 1 k, δ r * |inner ℝ y (v (r - 1)) - inner ℝ y (v r)| ≤
      ∑ r ∈ Finset.Icc 1 k, |inner ℝ (x - y) (v (r - 1)) - inner ℝ (x - y) (v r)| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro r _
    have := abs_sub_abs_le_abs_sub (inner ℝ x (v (r - 1)) - inner ℝ x (v r))
      (inner ℝ y (v (r - 1)) - inner ℝ y (v r))
    simp only [inner_sub_left]
    rw [show inner ℝ x (v (r - 1)) - inner ℝ y (v (r - 1)) - (inner ℝ x (v r) - inner ℝ y (v r))
      = inner ℝ x (v (r - 1)) - inner ℝ x (v r) - (inner ℝ y (v (r - 1)) - inner ℝ y (v r)) by ring]
    have hn := abs_nonneg (inner ℝ x (v (r - 1)) - inner ℝ x (v r) -
      (inner ℝ y (v (r - 1)) - inner ℝ y (v r)))
    rcases hδ r with h | h <;> rw [h] <;> nlinarith
  have c1 : 0 ≤ 1 / Real.sqrt 2 := by positivity
  have c2 : 0 ≤ 1 / (2 * Real.sqrt (k : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h0 c1, mul_le_mul_of_nonneg_left h1 c2]

lemma bound_le {d k : ℕ} (hk : 1 ≤ k) (v : ℕ → E d)
    (hv : Orthonormal ℝ (fun r : Fin (k + 1) => v r)) (z : E d) :
    1 / Real.sqrt 2 * |inner ℝ z (v 0)| +
      1 / (2 * Real.sqrt (k : ℝ)) * ∑ r ∈ Finset.Icc 1 k,
        |inner ℝ z (v (r - 1)) - inner ℝ z (v r)| ≤ Real.sqrt 2 * ‖z‖ := by
  set w : ℕ → ℝ := fun j => inner ℝ z (v j) with hw
  set S := ∑ j ∈ Finset.range (k + 1), w j ^ 2 with hS
  have hBessel : S ≤ ‖z‖ ^ 2 := by
    have := hv.sum_inner_products_le z (s := Finset.univ)
    rw [hS, ← Fin.sum_univ_eq_sum_range (fun j => w j ^ 2)]
    refine le_trans (le_of_eq ?_) this
    apply Finset.sum_congr rfl; intro j _
    simp [hw, real_inner_comm]
  have hsplit : S = w 0 ^ 2 + ∑ r ∈ Finset.Icc 1 k, w r ^ 2 := by
    rw [hS, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rfl
  have hshift : ∑ r ∈ Finset.Icc 1 k, w (r - 1) ^ 2 ≤ S := by
    have : ∑ r ∈ Finset.Icc 1 k, w (r - 1) ^ 2 = ∑ j ∈ Finset.range k, w j ^ 2 := by
      rw [Finset.range_eq_Ico]
      rw [show Finset.Icc 1 k = Finset.Ico (0 + 1) (k + 1) by ext; simp]
      rw [← Finset.sum_Ico_add' (f := fun r => w (r - 1) ^ 2)]
      simp
    rw [this, hS]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by intro j; simp; omega)
      (fun _ _ _ => sq_nonneg _)
  set T := ∑ r ∈ Finset.Icc 1 k, |w (r - 1) - w r| with hT
  have hCS : T ^ 2 ≤ k * ∑ r ∈ Finset.Icc 1 k, (w (r - 1) - w r) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 k) (f := fun r => |w (r - 1) - w r|)
    simpa [sq_abs] using this
  have hsq : ∑ r ∈ Finset.Icc 1 k, (w (r - 1) - w r) ^ 2 ≤
      2 * ∑ r ∈ Finset.Icc 1 k, w (r - 1) ^ 2 + 2 * ∑ r ∈ Finset.Icc 1 k, w r ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro r _; nlinarith [sq_nonneg (w (r - 1) + w r)]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk := Real.sq_sqrt hkpos.le
  have hskpos := Real.sqrt_pos.mpr hkpos
  set u := 1 / (2 * Real.sqrt (k : ℝ)) * T with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ^ 2 ≤ ‖z‖ ^ 2 - w 0 ^ 2 / 2 := by
    have : u ^ 2 = T ^ 2 / (4 * k) := by
      rw [hu, mul_pow, div_pow, mul_pow, hsk]; ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s2p : 0 < Real.sqrt 2 := by positivity
  set a := 1 / Real.sqrt 2 * |w 0| with ha
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a ^ 2 = w 0 ^ 2 / 2 := by rw [ha, mul_pow, div_pow, s2, sq_abs]; ring
  show a + u ≤ Real.sqrt 2 * ‖z‖
  have hz : 0 ≤ Real.sqrt 2 * ‖z‖ := by positivity
  have : (a + u) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
    rw [mul_pow, s2]; nlinarith [sq_nonneg (a - u)]
  nlinarith

lemma hardF_lip {d k : ℕ} (hk : 1 ≤ k) (b : ℝ) (v : ℕ → E d) (δ : ℕ → ℝ)
    (hv : Orthonormal ℝ (fun r : Fin (k + 1) => v r))
    (hδ : ∀ r, δ r = 0 ∨ δ r = 1) (x y : E d) :
    |hardF b k v δ x - hardF b k v δ y| ≤ Real.sqrt 2 * ‖x - y‖ := by
  rw [abs_le]; constructor
  · have := le_trans (hardF_sub_le b v δ hδ y x) (bound_le hk v hv (y - x))
    rw [norm_sub_rev] at this; linarith
  · exact le_trans (hardF_sub_le b v δ hδ x y) (bound_le hk v hv (x - y))

lemma exists_orth {d : ℕ} (S : Finset (E d)) (hS : S.card < d) :
    ∃ v : E d, ‖v‖ = 1 ∧ ∀ w ∈ S, inner ℝ w v = 0 := by
  set K : Submodule ℝ (E d) := Submodule.span ℝ (S : Set (E d))
  have h1 : Module.finrank ℝ K ≤ S.card := finrank_span_finset_le_card S
  have h2 := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h2
  have h3 : 0 < Module.finrank ℝ Kᗮ := by omega
  obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp h3 |> fun h => h)
  refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
  · intro w hw
    rw [inner_smul_right]
    have : inner ℝ w y = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hw) hyK
    rw [this, mul_zero]

open Classical in
noncomputable def pickOrth {d : ℕ} (S : Finset (E d)) : E d :=
  if h : ∃ v : E d, ‖v‖ = 1 ∧ ∀ w ∈ S, inner ℝ w v = 0 then h.choose else 0

lemma pickOrth_spec {d : ℕ} (S : Finset (E d)) (hS : S.card < d) :
    ‖pickOrth S‖ = 1 ∧ ∀ w ∈ S, inner ℝ w (pickOrth S) = 0 := by
  have h := exists_orth S hS
  unfold pickOrth; rw [dif_pos h]; exact h.choose_spec

structure St (m d : ℕ) where
  t : ℕ
  V : ℕ → E d
  Ns : ℕ → Finset (Fin m)
  hist : List (Response d)

noncomputable def canon {m d : ℕ} (g : E d → ℝ) (q : Query m d) : Response d :=
  ⟨g q.pt, Classical.epsilon (fun G => IsSubgradient g q.pt G),
   Classical.epsilon (fun u => IsProx g (Metric.closedBall (0 : E d) 1) q.beta q.pt u)⟩

lemma canon_valid {m d : ℕ} (g : E d → ℝ) (q : Query m d)
    (hG : ∃ G, IsSubgradient g q.pt G)
    (hP : ∃ u, IsProx g (Metric.closedBall (0 : E d) 1) q.beta q.pt u) :
    (canon g q).val = g q.pt ∧ IsSubgradient g q.pt (canon g q).grad ∧
      IsProx g (Metric.closedBall (0 : E d) 1) q.beta q.pt (canon g q).prox :=
  ⟨rfl, Classical.epsilon_spec hG, Classical.epsilon_spec hP⟩

open Classical in
noncomputable def δof {m : ℕ} (Ns : ℕ → Finset (Fin m)) (i : Fin m) (r : ℕ) : ℝ :=
  if i ∈ Ns r then 0 else 1

lemma δof_01 {m : ℕ} (Ns : ℕ → Finset (Fin m)) (i : Fin m) (r : ℕ) :
    δof Ns i r = 0 ∨ δof Ns i r = 1 := by
  unfold δof; split_ifs <;> simp

def dflt (d : ℕ) : Response d := ⟨0, 0, 0⟩

section Sim
variable {m d : ℕ} (A : DetAlg m d) (b : ℝ) (k P : ℕ)

noncomputable def pts (h : List (Response d)) : Finset (E d) :=
  (Finset.range (h.length + 1)).image (fun j => (A (h.take j)).pt)

def isRep (s : St m d) : Prop := ∃ j, j < s.hist.length ∧ A (s.hist.take j) = A s.hist

open Classical in
noncomputable def fresh (s : St m d) : St m d :=
  if (A s.hist).comp ∈ s.Ns s.t then s
  else if (s.Ns s.t).card < P then
    ⟨s.t, s.V, Function.update s.Ns s.t (insert (A s.hist).comp (s.Ns s.t)), s.hist⟩
  else ⟨s.t + 1,
    Function.update s.V s.t (pickOrth ((Finset.range s.t).image s.V ∪ pts A s.hist)),
    Function.update s.Ns (s.t + 1) {(A s.hist).comp}, s.hist⟩

open Classical in
noncomputable def core (s : St m d) : St m d := if isRep A s then s else fresh A P s

open Classical in
noncomputable def resp (s : St m d) : Response d :=
  if h : isRep A s then s.hist.getD (Nat.find h) (dflt d)
  else canon (hardFt b k (core A P s).V (δof (core A P s).Ns (A s.hist).comp) (core A P s).t)
    (A s.hist)

noncomputable def step (s : St m d) : St m d :=
  ⟨(core A P s).t, (core A P s).V, (core A P s).Ns, s.hist ++ [resp A b k P s]⟩

noncomputable def sim : ℕ → St m d
  | 0 => ⟨1, fun _ => pickOrth ∅, fun _ => ∅, []⟩
  | n + 1 => step A b k P (sim n)

lemma fresh_hist (s : St m d) : (fresh A P s).hist = s.hist := by
  unfold fresh; split_ifs <;> rfl

lemma core_hist (s : St m d) : (core A P s).hist = s.hist := by
  unfold core; split_ifs
  · rfl
  · exact fresh_hist A P s

lemma sim_len (n : ℕ) : (sim A b k P n).hist.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sim, step, ih]

lemma sim_succ_hist (n : ℕ) : (sim A b k P (n + 1)).hist =
    (sim A b k P n).hist ++ [resp A b k P (sim A b k P n)] := rfl

lemma sim_take (n j : ℕ) (hj : j ≤ n) : (sim A b k P n).hist.take j = (sim A b k P j).hist := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · rw [sim_succ_hist, List.take_append_of_le_length (by rw [sim_len]; omega), ih (by omega)]
    · have : j = n + 1 := by omega
      subst this; rw [List.take_of_length_le (by rw [sim_len])]

lemma sim_getD (n j : ℕ) (hj : j < n) :
    (sim A b k P n).hist.getD j (dflt d) = resp A b k P (sim A b k P j) := by
  have h1 := sim_take A b k P n (j + 1) hj
  rw [sim_succ_hist] at h1
  have : (sim A b k P n).hist.getD j (dflt d) =
      ((sim A b k P n).hist.take (j + 1)).getD j (dflt d) := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    simp
  rw [this, h1, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [sim_len])]
  simp [sim_len]

def Ext (s s' : St m d) : Prop :=
  s.t ≤ s'.t ∧ (∀ r < s.t, s'.V r = s.V r) ∧ (∀ r < s.t, s'.Ns r = s.Ns r) ∧
    s.Ns s.t ⊆ s'.Ns s.t

lemma Ext.refl (s : St m d) : Ext s s := ⟨le_rfl, fun _ _ => rfl, fun _ _ => rfl, subset_rfl⟩

lemma Ext.trans {s s' s'' : St m d} (h1 : Ext s s') (h2 : Ext s' s'') : Ext s s'' := by
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  refine ⟨le_trans a1 a2, fun r hr => ?_, fun r hr => ?_, ?_⟩
  · rw [b2 r (by omega), b1 r hr]
  · rw [c2 r (by omega), c1 r hr]
  · rcases eq_or_lt_of_le a1 with h | h
    · rw [h] at d1 ⊢; exact d1.trans (h ▸ d2)
    · rw [c2 s.t h]; exact d1

def Good (k P n : ℕ) (s : St m d) : Prop :=
  (1 ≤ s.t ∧ s.t ≤ k) ∧ (s.t - 1) * P + (s.Ns s.t).card ≤ n ∧ (∀ r, (s.Ns r).card ≤ P) ∧
    (∀ r, 1 ≤ r → r < s.t → (s.Ns r).card = P) ∧
    (∀ i j, i < s.t → j < s.t → inner ℝ (s.V i) (s.V j) = if i = j then (1 : ℝ) else 0)

lemma pts_card (h : List (Response d)) : (pts A h).card ≤ h.length + 1 := by
  unfold pts; exact Finset.card_image_le.trans (by simp)

lemma core_props (s : St m d) (n N : ℕ) (hP : 1 ≤ P) (hN : N ≤ k * P)
    (hd : k + N + 1 ≤ d) (hlen : s.hist.length = n) (hn : n < N) (hg : Good k P n s) :
    Good k P (n + 1) (core A P s) ∧
    (∀ r, s.t ≤ r → r < (core A P s).t → ∀ w ∈ pts A s.hist, inner ℝ w ((core A P s).V r) = 0) ∧
    Ext s (core A P s) ∧
    (¬ isRep A s → (A s.hist).comp ∈ (core A P s).Ns (core A P s).t) := by
  obtain ⟨⟨ha1, ha2⟩, hb, hc, hdd, he⟩ := hg
  unfold Good Ext
  unfold core
  split_ifs with hrep
  · exact ⟨⟨⟨ha1, ha2⟩, by omega, hc, hdd, he⟩, fun r h1 h2 => by omega, Ext.refl s,
      fun h => absurd hrep h⟩
  unfold fresh
  split_ifs with h1 h2
  · exact ⟨⟨⟨ha1, ha2⟩, by omega, hc, hdd, he⟩, fun r h1 h2 => by omega, Ext.refl s,
      fun _ => h1⟩
  · dsimp only
    refine ⟨⟨⟨ha1, ha2⟩, ?_, ?_, ?_, he⟩, fun r h1 h2 => by omega, ?_, ?_⟩
    · simp only [Function.update_self]
      have := Finset.card_insert_le (A s.hist).comp (s.Ns s.t); omega
    · intro r
      by_cases hr : r = s.t
      · subst hr; simp only [Function.update_self]
        have := Finset.card_insert_le (A s.hist).comp (s.Ns s.t); omega
      · rw [Function.update_of_ne hr]; exact hc r
    · intro r hr1 hr2
      rw [Function.update_of_ne (by omega)]; exact hdd r hr1 hr2
    · refine ⟨le_rfl, fun _ _ => rfl, fun r hr => Function.update_of_ne (by omega) _ _, ?_⟩
      simp only [Function.update_self]; exact Finset.subset_insert _ _
    · intro _; simp
  · dsimp only
    have hcard : (s.Ns s.t).card = P := le_antisymm (hc _) (not_lt.mp h2)
    have htP : s.t * P ≤ n := by
      have : (s.t - 1) * P + P = s.t * P := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha1]
      omega
    have htk : s.t < k := by
      by_contra hcon
      have : k * P ≤ s.t * P := Nat.mul_le_mul_right P (not_lt.mp hcon)
      omega
    have hScard : ((Finset.range s.t).image s.V ∪ pts A s.hist).card < d := by
      have h4 := Finset.card_union_le ((Finset.range s.t).image s.V) (pts A s.hist)
      have h3 : ((Finset.range s.t).image s.V).card ≤ s.t :=
        Finset.card_image_le.trans (by simp)
      have h5 := pts_card A s.hist
      omega
    set S := (Finset.range s.t).image s.V ∪ pts A s.hist with hS
    obtain ⟨hv1, hv2⟩ := pickOrth_spec S hScard
    refine ⟨⟨⟨by omega, by omega⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [Function.update_self, Finset.card_singleton, Nat.add_sub_cancel]
      omega
    · intro r
      by_cases hr : r = s.t + 1
      · subst hr; simp; omega
      · rw [Function.update_of_ne hr]; exact hc r
    · intro r hr1 hr2
      rw [Function.update_of_ne (by omega)]
      rcases Nat.lt_or_ge r s.t with h | h
      · exact hdd r hr1 h
      · have : r = s.t := by omega
        subst this; exact hcard
    · intro i j hi hj
      have orth : ∀ i < s.t, inner ℝ (s.V i) (pickOrth S) = 0 := fun i hi =>
        hv2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))
      rcases Nat.lt_or_ge i s.t with hi' | hi' <;> rcases Nat.lt_or_ge j s.t with hj' | hj'
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact he i j hi' hj'
      · have : j = s.t := by omega
        subst this
        rw [Function.update_self, Function.update_of_ne (show i ≠ s.t by omega), orth i hi',
          if_neg (by omega)]
      · have : i = s.t := by omega
        subst this
        rw [Function.update_self, Function.update_of_ne (show j ≠ s.t by omega), real_inner_comm,
          orth j hj', if_neg (by omega)]
      · have hi'' : i = s.t := by omega
        have hj'' : j = s.t := by omega
        subst hi'' hj''
        rw [Function.update_self, if_pos rfl, real_inner_self_eq_norm_sq, hv1]; norm_num
    · intro r hr1 hr2 w hw
      have : r = s.t := by omega
      subst this
      simp only [Function.update_self]
      exact hv2 w (Finset.mem_union_right _ hw)
    · refine ⟨by simp, fun r hr => Function.update_of_ne (by omega) _ _,
        fun r hr => Function.update_of_ne (by omega) _ _, ?_⟩
      rw [Function.update_of_ne (by omega)]
    · intro _; simp

noncomputable def Qs (n : ℕ) : Query m d := A (sim A b k P n).hist
noncomputable def Rs (n : ℕ) : Response d := resp A b k P (sim A b k P n)

lemma pts_sim (n : ℕ) : pts A (sim A b k P n).hist =
    (Finset.range (n + 1)).image (fun j => (Qs A b k P j).pt) := by
  unfold pts; rw [sim_len]
  apply Finset.image_congr
  intro j hj
  simp only [Finset.coe_range, Set.mem_Iio] at hj
  simp only [Qs, sim_take A b k P n j (by omega)]

lemma isRep_iff (n : ℕ) : isRep A (sim A b k P n) ↔ ∃ j, j < n ∧ Qs A b k P j = Qs A b k P n := by
  unfold isRep Qs; rw [sim_len]
  constructor
  · rintro ⟨j, hj, h⟩; exact ⟨j, hj, by rw [← sim_take A b k P n j hj.le]; exact h⟩
  · rintro ⟨j, hj, h⟩; exact ⟨j, hj, by rw [sim_take A b k P n j hj.le]; exact h⟩

lemma rep_resp (n : ℕ) (h : isRep A (sim A b k P n)) :
    ∃ j1, j1 < n ∧ Qs A b k P j1 = Qs A b k P n ∧ Rs A b k P n = Rs A b k P j1 ∧
      ∀ j, j < n → Qs A b k P j = Qs A b k P n → j1 ≤ j := by
  classical
  have hspec := Nat.find_spec h
  have hlt : Nat.find h < n := lt_of_lt_of_eq hspec.1 (sim_len A b k P n)
  refine ⟨Nat.find h, hlt, ?_, ?_, ?_⟩
  · unfold Qs; rw [← sim_take A b k P n _ hlt.le]; exact hspec.2
  · unfold Rs; rw [← sim_getD A b k P n (Nat.find h) hlt, resp, dif_pos h]
  · intro j hj hq
    apply Nat.find_min' h
    refine ⟨by rw [sim_len]; exact hj, ?_⟩
    rw [sim_take A b k P n j hj.le]; exact hq

lemma memo (n : ℕ) : ∀ j, j < n → Qs A b k P j = Qs A b k P n → Rs A b k P j = Rs A b k P n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hj hq
    have hrep : isRep A (sim A b k P n) := (isRep_iff A b k P n).mpr ⟨j, hj, hq⟩
    obtain ⟨j1, hj1, hq1, hR, hmin⟩ := rep_resp A b k P n hrep
    have hle := hmin j hj hq
    rw [hR]
    rcases eq_or_lt_of_le hle with h | h
    · rw [h]
    · exact (ih j hj j1 h (hq1.trans hq.symm)).symm

lemma fresh_resp (n : ℕ) (h : ¬ isRep A (sim A b k P n)) :
    Rs A b k P n = canon (hardFt b k (sim A b k P (n + 1)).V
      (δof (sim A b k P (n + 1)).Ns (Qs A b k P n).comp) (sim A b k P (n + 1)).t) (Qs A b k P n) := by
  unfold Rs resp; rw [dif_neg h]; rfl

lemma sim_inv (N : ℕ) (hk : 1 ≤ k) (hP : 1 ≤ P) (hN : N ≤ k * P) (hd : k + N + 1 ≤ d) :
    ∀ n, n ≤ N → Good k P n (sim A b k P n) ∧
      (∀ j < n, ∀ r, (sim A b k P (j + 1)).t ≤ r → r < (sim A b k P n).t →
        inner ℝ (Qs A b k P j).pt ((sim A b k P n).V r) = 0) ∧
      (∀ j ≤ n, Ext (sim A b k P j) (sim A b k P n)) ∧
      (∀ j < n, ¬ isRep A (sim A b k P j) →
        (Qs A b k P j).comp ∈ (sim A b k P (j + 1)).Ns (sim A b k P (j + 1)).t) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨⟨⟨le_rfl, hk⟩, by simp [sim], fun r => by simp [sim], fun r h1 h2 => by
      simp [sim] at h2; omega, ?_⟩, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun j hj => by rw [Nat.le_zero.mp hj]; exact Ext.refl _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    intro i j hi hj
    simp only [sim] at hi hj ⊢
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    have := (pickOrth_spec (∅ : Finset (E d)) (by simp; omega)).1
    rw [if_pos rfl, real_inner_self_eq_norm_sq, this]; norm_num
  | succ n ih =>
    intro hn
    obtain ⟨hg, horth, hext, hmem⟩ := ih (by omega)
    obtain ⟨hg', hnew, hext', hmem'⟩ := core_props A k P (sim A b k P n) n N hP hN hd
      (sim_len A b k P n) (by omega) hg
    refine ⟨hg', ?_, ?_, ?_⟩
    · intro j hj r hr1 hr2
      rcases Nat.lt_or_ge j n with hjn | hjn
      · rcases Nat.lt_or_ge r (sim A b k P n).t with hr | hr
        · have e : (sim A b k P (n + 1)).V r = (sim A b k P n).V r := hext'.2.1 r hr
          rw [e]; exact horth j hjn r hr1 hr
        · exact hnew r hr hr2 _ (by
            rw [pts_sim]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      · have : j = n := by omega
        subst this; omega
    · intro j hj
      rcases Nat.lt_or_ge j (n + 1) with h | h
      · exact (hext j (by omega)).trans hext'
      · rw [show j = n + 1 by omega]; exact Ext.refl _
    · intro j hj hr
      rcases Nat.lt_or_ge j n with hjn | hjn
      · exact hmem j hjn hr
      · have : j = n := by omega
        subst this; exact hmem' hr

end Sim

noncomputable def extV {d : ℕ} (V0 : ℕ → E d) (t0 : ℕ) (X : Finset (E d)) : ℕ → ℕ → E d
  | 0 => V0
  | j + 1 => Function.update (extV V0 t0 X j) (t0 + j)
      (pickOrth ((Finset.range (t0 + j)).image (extV V0 t0 X j) ∪ X))

lemma extV_props {d : ℕ} (V0 : ℕ → E d) (t0 k : ℕ) (X : Finset (E d)) (hX : k + X.card < d)
    (hV0 : ∀ i j, i < t0 → j < t0 → inner ℝ (V0 i) (V0 j) = if i = j then (1 : ℝ) else 0) :
    ∀ j, t0 + j ≤ k + 1 →
      (∀ i l, i < t0 + j → l < t0 + j →
        inner ℝ (extV V0 t0 X j i) (extV V0 t0 X j l) = if i = l then (1 : ℝ) else 0) ∧
      (∀ r < t0, extV V0 t0 X j r = V0 r) ∧
      (∀ r, t0 ≤ r → r < t0 + j → ∀ w ∈ X, inner ℝ w (extV V0 t0 X j r) = 0) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun i l hi hl => ?_, fun _ _ => rfl, fun r h1 h2 => by omega⟩
    exact hV0 i l (by omega) (by omega)
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    set W := extV V0 t0 X j with hW
    have hScard : ((Finset.range (t0 + j)).image W ∪ X).card < d := by
      have h4 := Finset.card_union_le ((Finset.range (t0 + j)).image W) X
      have h5 : ((Finset.range (t0 + j)).image W).card ≤ t0 + j :=
        Finset.card_image_le.trans (by simp)
      omega
    set S := (Finset.range (t0 + j)).image W ∪ X with hS
    obtain ⟨hv1, hv2⟩ := pickOrth_spec S hScard
    have e : extV V0 t0 X (j + 1) = Function.update W (t0 + j) (pickOrth S) := rfl
    rw [e]
    have orth : ∀ i < t0 + j, inner ℝ (W i) (pickOrth S) = 0 := fun i hi =>
      hv2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))
    refine ⟨?_, fun r hr => ?_, fun r hr1 hr2 w hw => ?_⟩
    · intro i l hi hl
      rcases Nat.lt_or_ge i (t0 + j) with hi' | hi' <;>
        rcases Nat.lt_or_ge l (t0 + j) with hl' | hl'
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact h1 i l hi' hl'
      · have : l = t0 + j := by omega
        subst this
        rw [Function.update_self, Function.update_of_ne (show i ≠ t0 + j by omega), orth i hi',
          if_neg (by omega)]
      · have : i = t0 + j := by omega
        subst this
        rw [Function.update_self, Function.update_of_ne (show l ≠ t0 + j by omega),
          real_inner_comm, orth l hl', if_neg (by omega)]
      · have hi'' : i = t0 + j := by omega
        have hl'' : l = t0 + j := by omega
        subst hi'' hl''
        rw [Function.update_self, if_pos rfl, real_inner_self_eq_norm_sq, hv1]; norm_num
    · rw [Function.update_of_ne (by omega)]; exact h2 r hr
    · rcases Nat.lt_or_ge r (t0 + j) with h | h
      · rw [Function.update_of_ne (by omega)]; exact h3 r hr1 h w hw
      · have : r = t0 + j := by omega
        subst this
        rw [Function.update_self]; exact hv2 w (Finset.mem_union_right _ hw)

open Classical in
noncomputable def extN {m : ℕ} (P : ℕ) (S : Finset (Fin m)) : Finset (Fin m) :=
  if h : ∃ T, S ⊆ T ∧ T.card = P then h.choose else S

lemma extN_spec {m : ℕ} (P : ℕ) (S : Finset (Fin m)) (h1 : S.card ≤ P) (h2 : P ≤ m) :
    S ⊆ extN P S ∧ (extN P S).card = P := by
  have h : ∃ T, S ⊆ T ∧ T.card = P :=
    Finset.exists_superset_card_eq h1 (by simpa using h2)
  unfold extN; rw [dif_pos h]; exact h.choose_spec

lemma extN_sup {m : ℕ} (P : ℕ) (S : Finset (Fin m)) : S ⊆ extN P S := by
  unfold extN; split_ifs with h
  · exact h.choose_spec.1
  · exact subset_rfl

lemma sum_δof {m : ℕ} (Ns : ℕ → Finset (Fin m)) (r : ℕ) :
    ∑ i : Fin m, δof Ns i r = ((m - (Ns r).card : ℕ) : ℝ) := by
  classical
  unfold δof
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [Finset.filter_not, Finset.card_sdiff]
  simp

theorem core_thm (m k N d : ℕ) (b : ℝ) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hN : N ≤ k * (m - m / 2)) (hd : k + N + 1 ≤ d) (A : DetAlg m d) :
    ∃ (V : ℕ → E d) (δ : Fin m → ℕ → ℝ) (O : Oracle m d),
      Orthonormal ℝ (fun r : Fin (k + 1) => V r) ∧ (∀ i r, δ i r = 0 ∨ δ i r = 1) ∧
      (∀ r ∈ Finset.Icc 1 k, ∑ i : Fin m, δ i r = ((m / 2 : ℕ) : ℝ)) ∧
      IsValidOracle (fun i => hardF b k V (δ i)) (Metric.closedBall (0 : E d) 1) O ∧
      ∀ n < N, inner ℝ (query A O n).pt (V k) = 0 := by
  classical
  set P := m - m / 2 with hPdef
  have hP : 1 ≤ P := by omega
  have hPm : P ≤ m := by omega
  have hinv := sim_inv A b k P N hk hP hN hd
  obtain ⟨⟨⟨htN1, htNk⟩, -, hcN, hdN, heN⟩, horthN, hextN, -⟩ := hinv N le_rfl
  set sN := sim A b k P N with hsN
  set tN := sN.t with htN
  set X : Finset (E d) := (Finset.range N).image (fun j => (Qs A b k P j).pt) with hX
  have hXc : X.card ≤ N := Finset.card_image_le.trans (by simp)
  obtain ⟨hVo, hVagree, hVX⟩ := extV_props sN.V tN k X (by omega) heN (k + 1 - tN) (by omega)
  set Vf := extV sN.V tN X (k + 1 - tN) with hVf
  have htk1 : tN + (k + 1 - tN) = k + 1 := by omega
  rw [htk1] at hVo hVX
  set Nf : ℕ → Finset (Fin m) := fun r => if r < tN then sN.Ns r else extN P (sN.Ns r) with hNf
  have hNsup : ∀ r, sN.Ns r ⊆ Nf r := by
    intro r; simp only [hNf]; split_ifs
    · exact subset_rfl
    · exact extN_sup P _
  have hNlow : ∀ r < tN, Nf r = sN.Ns r := fun r hr => by simp only [hNf, if_pos hr]
  have hNcard : ∀ r, 1 ≤ r → (Nf r).card = P := by
    intro r hr; simp only [hNf]; split_ifs with h
    · exact hdN r hr h
    · exact (extN_spec P _ (hcN r) hPm).2
  set δf : Fin m → ℕ → ℝ := fun i => δof Nf i with hδf
  have hδ01 : ∀ i r, δf i r = 0 ∨ δf i r = 1 := fun i r => δof_01 Nf i r
  have hδnn : ∀ i r, 0 ≤ δf i r := fun i r => by rcases hδ01 i r with h | h <;> rw [h] <;> norm_num
  have hON : Orthonormal ℝ (fun r : Fin (k + 1) => Vf r) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hVo i j i.2 j.2]
    simp [Fin.ext_iff]
  -- query points are orthogonal to every direction from their post-step progress on
  have hxorth : ∀ j < N, ∀ r, (sim A b k P (j + 1)).t ≤ r → r ≤ k →
      inner ℝ (Qs A b k P j).pt (Vf r) = 0 := by
    intro j hj r hr1 hr2
    rcases Nat.lt_or_ge r tN with h | h
    · rw [hVagree r h]; exact horthN j hj r hr1 h
    · exact hVX r h (by omega) _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))
  set f : Fin m → E d → ℝ := fun i => hardF b k Vf (δf i) with hf
  let Valid : Response d → Query m d → Prop := fun R q =>
    R.val = f q.comp q.pt ∧ IsSubgradient (f q.comp) q.pt R.grad ∧
      IsProx (f q.comp) (Metric.closedBall (0 : E d) 1) q.beta q.pt R.prox
  have hvalid : ∀ j < N, Valid (Rs A b k P j) (Qs A b k P j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_cases hrep : isRep A (sim A b k P j)
      · obtain ⟨j1, hj1, hq1, hR, -⟩ := rep_resp A b k P j hrep
        rw [hR, ← hq1]; exact ih j1 hj1 (by omega)
      · obtain ⟨⟨⟨ht1, htk⟩, -⟩, -, -, -⟩ := hinv (j + 1) (by omega)
        have hmem := (hinv (j + 1) (by omega)).2.2.2 j (by omega) hrep
        have hext := hextN (j + 1) (by omega)
        set s' := sim A b k P (j + 1) with hs'
        set i := (Qs A b k P j).comp with hi
        set x := (Qs A b k P j).pt with hx
        have hts : s'.t ≤ tN := hext.1
        have hg : hardFt b k s'.V (δof s'.Ns i) s'.t = hardFt b k Vf (δf i) s'.t := by
          funext y
          unfold hardFt
          have hV : ∀ r < s'.t, s'.V r = Vf r := fun r hr => by
            rw [hVagree r (by omega), hext.2.1 r hr]
          rw [hV 0 (by omega)]
          congr 2
          apply Finset.sum_congr rfl
          intro r hr
          simp only [Finset.mem_Ico] at hr
          have hδe : δof s'.Ns i r = δf i r := by
            simp only [hδf, δof, hNlow r (by omega), hext.2.2.1 r hr.2]
          rw [hδe, hV r hr.2, hV (r - 1) (by omega)]
        have hδt : δf i s'.t = 0 := by
          simp only [hδf, δof]
          rw [if_pos (hNsup _ (hext.2.2.2 hmem))]
        have hxo : ∀ r, s'.t ≤ r → r ≤ k → inner ℝ x (Vf r) = 0 :=
          fun r h1 h2 => hxorth j hj r h1 h2
        have hR := fresh_resp A b k P j hrep
        rw [← hs', hg] at hR
        obtain ⟨cv, cg, cp⟩ := canon_valid (hardFt b k Vf (δf i) s'.t) (Qs A b k P j)
          (hardFt_subgrad b k Vf (δf i) (hδnn i) s'.t _)
          (prox_exists _ (hardFt_cont b k Vf (δf i) s'.t) _ _)
        rw [hR]
        refine ⟨?_, ?_, ?_⟩
        · rw [cv]; simp only [hf]
          exact (hardF_val b Vf (δf i) s'.t ht1 htk hδt x hxo).symm
        · exact lemma_2 hk b Vf (δf i) hON (hδ01 i) s'.t ht1 htk hδt x hxo _ cg
        · exact (lemma_3 hk b Vf (δf i) hON (hδ01 i) s'.t ht1 htk hδt x hxo _
            (Qs A b k P j).beta_pos _).mp cp
  let O : Oracle m d := fun q =>
    if h : ∃ j, j < N ∧ Qs A b k P j = q then Rs A b k P (Nat.find h)
    else canon (f q.comp) q
  have hOQ : ∀ n < N, O (Qs A b k P n) = Rs A b k P n := by
    intro n hn
    have h : ∃ j, j < N ∧ Qs A b k P j = Qs A b k P n := ⟨n, hn, rfl⟩
    show (if h : ∃ j, j < N ∧ Qs A b k P j = Qs A b k P n then Rs A b k P (Nat.find h)
      else canon (f (Qs A b k P n).comp) (Qs A b k P n)) = _
    rw [dif_pos h]
    have hle : Nat.find h ≤ n := Nat.find_min' h ⟨hn, rfl⟩
    rcases eq_or_lt_of_le hle with e | e
    · rw [e]
    · exact memo A b k P n _ e (Nat.find_spec h).2
  have hhist : ∀ n ≤ N, history A O n = (sim A b k P n).hist := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [history, ih (by omega), sim_succ_hist]
      congr 2
      exact hOQ n (by omega)
  have hquery : ∀ n < N, query A O n = Qs A b k P n := by
    intro n hn; unfold query Qs; rw [hhist n hn.le]
  refine ⟨Vf, δf, O, hON, hδ01, ?_, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_Icc] at hr
    simp only [hδf]; rw [sum_δof, hNcard r hr.1]
    congr 1; omega
  · intro q
    by_cases h : ∃ j, j < N ∧ Qs A b k P j = q
    · have hs := Nat.find_spec h
      have hO : O q = Rs A b k P (Nat.find h) := dif_pos h
      rw [hO]
      have := hvalid _ hs.1
      rw [hs.2] at this
      exact this
    · have hO : O q = canon (f q.comp) q := dif_neg h
      rw [hO]
      have e : f q.comp = hardFt b k Vf (δf q.comp) (k + 1) := by
        simp only [hf]; rw [hardF_eq_hardFt]
      have := canon_valid (f q.comp) q (e ▸ hardFt_subgrad b k Vf (δf q.comp) (hδnn _) _ _)
        (prox_exists _ (e ▸ hardFt_cont b k Vf (δf q.comp) (k + 1)) _ _)
      exact this
  · intro n hn
    rw [hquery n hn]
    obtain ⟨⟨⟨_, htk⟩, -⟩, -, -, -⟩ := hinv (n + 1) (by omega)
    exact hxorth n hn k htk le_rfl

lemma scale_subgrad {d : ℕ} (g : E d → ℝ) (lam B : ℝ) (hlam : 0 ≤ lam) (hB : 0 < B)
    (x G : E d) (h : IsSubgradient g (B⁻¹ • x) G) :
    IsSubgradient (fun y => lam * g (B⁻¹ • y)) x ((lam / B) • G) := by
  intro y
  have := h (B⁻¹ • y)
  rw [← smul_sub, inner_smul_right] at this
  rw [inner_smul_left, RCLike.conj_to_real]
  have e : lam / B * inner ℝ G (y - x) = lam * (B⁻¹ * inner ℝ G (y - x)) := by
    rw [div_eq_mul_inv]; ring
  rw [e]; show lam * g (B⁻¹ • y) - lam * g (B⁻¹ • x) ≥ _
  nlinarith [mul_le_mul_of_nonneg_left (ge_iff_le.mp this) hlam]

lemma scale_prox {d : ℕ} (g : E d → ℝ) (lam B β : ℝ) (hlam : 0 < lam) (hB : 0 < B)
    (x u : E d) (h : IsProx g (Metric.closedBall (0 : E d) 1) (β * B ^ 2 / lam) (B⁻¹ • x) u) :
    IsProx (fun y => lam * g (B⁻¹ • y)) (Metric.closedBall (0 : E d) B) β x (B • u) := by
  obtain ⟨hu, hmin⟩ := h
  have hBne : B ≠ 0 := hB.ne'
  have key : ∀ w : E d, lam * g (B⁻¹ • (B • w)) + β / 2 * ‖x - B • w‖ ^ 2 =
      lam * (g w + β * B ^ 2 / lam / 2 * ‖B⁻¹ • x - w‖ ^ 2) := by
    intro w
    rw [smul_smul, inv_mul_cancel₀ hBne, one_smul]
    have : x - B • w = B • (B⁻¹ • x - w) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hBne, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hB]
    field_simp
  refine ⟨?_, fun w hw => ?_⟩
  · simp only [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hB]; nlinarith
  · have hw' : B⁻¹ • w ∈ Metric.closedBall (0 : E d) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right] at hw ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)]
      rw [inv_mul_le_iff₀ hB]; linarith
    have h1 := hmin _ hw'
    have ew : w = B • (B⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hBne, one_smul]
    show lam * g (B⁻¹ • (B • u)) + β / 2 * ‖x - B • u‖ ^ 2 ≤
      lam * g (B⁻¹ • w) + β / 2 * ‖x - w‖ ^ 2
    rw [key u]
    conv_rhs => rw [ew, key (B⁻¹ • w)]
    exact mul_le_mul_of_nonneg_left h1 hlam.le

end T1Aux

open T1Aux in
theorem solution :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (m : ℕ) (L B ε : ℝ),
        2 ≤ m → 0 < L → 0 < B → 0 < ε → ε < L * B / 12 →
        ∃ d : ℕ, (d : ℝ) ≤ C * ((m : ℝ) * L * B / ε) ∧
          ∀ A : DetAlg m d,
            ∃ (f : Fin m → E d → ℝ) (O : Oracle m d),
              (∀ i : Fin m,
                ConvexOn ℝ (Metric.closedBall (0 : E d) B) (f i) ∧
                IsLipschitzOn L (f i) (Metric.closedBall (0 : E d) B)) ∧
              IsValidOracle f (Metric.closedBall (0 : E d) B) O ∧
              ∃ xstar ∈ Metric.closedBall (0 : E d) B,
                (∀ y ∈ Metric.closedBall (0 : E d) B,
                  avgF f xstar ≤ avgF f y) ∧
                ∀ n : ℕ,
                  (n : ℝ) + 1 ≤ c * ((m : ℝ) * L * B / ε) →
                    ε ≤ avgF f (query A O n).pt - avgF f xstar := by
  refine ⟨1 / 48, 1, by norm_num, by norm_num, ?_⟩
  intro m L B ε hm hL hB hε hεLB
  set R := L * B / ε with hR
  have hR12 : 12 < R := by rw [hR, lt_div_iff₀ hε]; linarith
  set k := ⌊R / 12⌋₊ with hkdef
  have hk1 : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
  have hkle : (k : ℝ) ≤ R / 12 := Nat.floor_le (by linarith)
  have hklt : R / 12 < k + 1 := Nat.lt_floor_add_one _
  set P := m - m / 2 with hPdef
  have h2P : m ≤ 2 * P := by omega
  have hPm : P ≤ m := by omega
  have h2P' : (m : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast h2P
  have hPm' : (P : ℝ) ≤ m := by exact_mod_cast hPm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  set N := k * P with hN
  have hmR : (m : ℝ) * L * B / ε = m * R := by rw [hR]; ring
  refine ⟨k + N + 1, ?_, ?_⟩
  · rw [hmR, hN]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left hPm' (show (0 : ℝ) ≤ k by positivity),
      mul_le_mul_of_nonneg_right hkle (show (0 : ℝ) ≤ m by positivity)]
  intro A
  set lam := L * B / Real.sqrt 2 with hlam
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hlam0 : 0 < lam := by positivity
  let T : Response (k + N + 1) → Response (k + N + 1) := fun r =>
    ⟨lam * r.val, (lam / B) • r.grad, B • r.prox⟩
  let U : Query m (k + N + 1) → Query m (k + N + 1) := fun q =>
    ⟨q.comp, B⁻¹ • q.pt, q.beta * B ^ 2 / lam, by have := q.beta_pos; positivity⟩
  let A' : DetAlg m (k + N + 1) := fun h => U (A (h.map T))
  set b : ℝ := 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) with hb
  obtain ⟨V, δ, O', hV, hδ, hsum, hO', horth⟩ :=
    core_thm m k N (k + N + 1) b hm hk1 le_rfl le_rfl A'
  set g : Fin m → E (k + N + 1) → ℝ := fun i => hardF b k V (δ i) with hg
  let f : Fin m → E (k + N + 1) → ℝ := fun i x => lam * g i (B⁻¹ • x)
  let O : Oracle m (k + N + 1) := fun q => T (O' (U q))
  have hhist : ∀ n, history A O n = (history A' O' n).map T := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [history, history, ih, List.map_append]; rfl
  have hq : ∀ n, (query A O n).pt = B • (query A' O' n).pt := by
    intro n
    show (A (history A O n)).pt = B • (U (A ((history A' O' n).map T))).pt
    rw [hhist n]; show _ = B • (B⁻¹ • _)
    rw [smul_smul, mul_inv_cancel₀ hB.ne', one_smul]
  have havg : ∀ y, avgF f y = lam * avgF g (B⁻¹ • y) := by
    intro y; unfold avgF; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have hsubg : ∀ i x, ∃ G, IsSubgradient (g i) x G := by
    intro i x; simp only [hg]; rw [hardF_eq_hardFt]
    exact hardFt_subgrad b k V (δ i) (fun r => by rcases hδ i r with h | h <;> rw [h] <;> norm_num) _ x
  obtain ⟨hmin0, hmin1, hmin2, hmin3⟩ := avgF_hard_min hm hk1 b V δ hV hδ hsum hb
  set xb : E (k + N + 1) := b • ∑ r ∈ Finset.range (k + 1), V r with hxb
  refine ⟨f, O, ?_, ?_, B • xb, ?_, ?_, ?_⟩
  · intro i
    constructor
    · apply convex_of_subgrad _ _ _ (convex_closedBall _ _)
      intro x
      obtain ⟨G, hG⟩ := hsubg i (B⁻¹ • x)
      exact ⟨_, scale_subgrad (g i) lam B hlam0.le hB x G hG⟩
    · intro x _ y _
      show |lam * g i (B⁻¹ • x) - lam * g i (B⁻¹ • y)| ≤ L * ‖x - y‖
      rw [← mul_sub, abs_mul, abs_of_pos hlam0]
      have h1 := hardF_lip hk1 b V (δ i) hV (hδ i) (B⁻¹ • x) (B⁻¹ • y)
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hB)] at h1
      have e : lam * (Real.sqrt 2 * (B⁻¹ * ‖x - y‖)) = L * ‖x - y‖ := by
        rw [hlam]; field_simp
      calc lam * |g i (B⁻¹ • x) - g i (B⁻¹ • y)|
          ≤ lam * (Real.sqrt 2 * (B⁻¹ * ‖x - y‖)) := mul_le_mul_of_nonneg_left h1 hlam0.le
        _ = L * ‖x - y‖ := e
  · intro q
    obtain ⟨hv, hgr, hpx⟩ := hO' (U q)
    refine ⟨?_, ?_, ?_⟩
    · show lam * (O' (U q)).val = lam * g q.comp (B⁻¹ • q.pt)
      rw [hv]
    · exact scale_subgrad (g q.comp) lam B hlam0.le hB q.pt _ hgr
    · exact scale_prox (g q.comp) lam B q.beta hlam0 hB q.pt _ hpx
  · simp only [Metric.mem_closedBall, dist_zero_right]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hB, hmin3, mul_one]
  · intro y _
    rw [havg, havg, smul_smul, inv_mul_cancel₀ hB.ne', one_smul, hmin2]
    rw [mul_zero]; exact mul_nonneg hlam0.le (hmin1 _)
  · intro n hn
    have hnN : n < N := by
      have h1 : (m : ℝ) * R / 48 ≤ (N : ℝ) := by
        rw [hN]; push_cast
        have hk24 : R / 24 ≤ (k : ℝ) := by linarith
        nlinarith [mul_le_mul hk24 h2P' (by positivity) (by positivity)]
      rw [hmR] at hn
      have : (n : ℝ) + 1 ≤ N := by linarith
      exact_mod_cast (show (n + 1 : ℝ) ≤ N by exact_mod_cast this)
    have hx := horth n hnN
    have hstar_min : ∀ y ∈ Metric.closedBall (0 : E (k + N + 1)) 1,
        avgF (fun i => hardF b k V (δ i)) xb ≤ avgF (fun i => hardF b k V (δ i)) y := by
      intro y _; rw [hmin2]; exact hmin1 y
    obtain ⟨hgap, -⟩ := suboptimality_bound hm hk1 b V δ hV hδ hsum hb
      (query A' O' n).pt xb hx
      (by simp only [Metric.mem_closedBall, dist_zero_right]; rw [hmin3]) hstar_min
    rw [havg, havg, hq, smul_smul, inv_mul_cancel₀ hB.ne', one_smul, smul_smul,
      inv_mul_cancel₀ hB.ne', one_smul, ← mul_sub]
    have hkey : ε ≤ lam * (b / (6 * Real.sqrt (k : ℝ))) := by
      have hkpos : (0 : ℝ) < k := by linarith
      have hsk : Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * k := by
        rw [← Real.sqrt_mul hkpos.le, show Real.sqrt 2 * (k : ℝ) = Real.sqrt (2 * (k : ℝ) ^ 2) by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hkpos.le]]
        apply Real.sqrt_le_sqrt; push_cast; nlinarith
      have hsk0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
      have hsk1 : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have e : lam * (b / (6 * Real.sqrt (k : ℝ))) =
          L * B / (6 * Real.sqrt 2 * (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
        rw [hlam, hb]; field_simp
      rw [e, le_div_iff₀ (by positivity)]
      have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have hRk : 12 * ε * k ≤ L * B := by
        have := hkle; rw [hR, le_div_iff₀ (by norm_num : (0 : ℝ) < 12),
          le_div_iff₀ hε] at this
        linarith
      calc ε * (6 * Real.sqrt 2 * (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)))
          ≤ ε * (6 * Real.sqrt 2 * (Real.sqrt 2 * k)) := by gcongr
        _ = 12 * ε * k := by nlinarith
        _ ≤ L * B := hRk
    calc ε ≤ lam * (b / (6 * Real.sqrt (k : ℝ))) := hkey
      _ ≤ lam * (avgF g (query A' O' n).pt - avgF g xb) :=
        mul_le_mul_of_nonneg_left hgap hlam0.le
