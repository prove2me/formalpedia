-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.Aux.reservoir_partition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:11:11.290375+00:00
-- url     : https://prove2.me/submissions/eca5657c-3c65-4a60-bbcb-6854f6d06c52

import Theorems.hex_7e.hex_64.Thm_ThinningSprinkling306_ToughCycles_robust_toughness_sampling
import Theorems.hex_70.hex_75.Thm_ThinningSprinkling306_ToughCycles_Aux_sampleProbability_eq_sum

open Filter Finset
open ThinningSprinkling306.ToughCycles
open Classical

namespace RPAux

noncomputable def qw (K : ℕ) (ε : ℝ) (l : Fin (K + 1)) : ℝ := if l = 0 then 1 - ε else ε / K

noncomputable def wt {N K : ℕ} (ε : ℝ) (x : Fin N → Fin (K + 1)) : ℝ := ∏ v, qw K ε (x v)

lemma sum_wt_mul {N K : ℕ} (ε : ℝ) (h : Fin N → Fin (K + 1) → ℝ) :
    ∑ x : Fin N → Fin (K + 1), wt ε x * ∏ v, h v (x v) = ∏ v, ∑ l, qw K ε l * h v l := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [wt, ← Finset.prod_mul_distrib]

lemma qw_nonneg {K : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (l : Fin (K + 1)) : 0 ≤ qw K ε l := by
  unfold qw; split_ifs <;> [linarith; positivity]

lemma wt_nonneg {N K : ℕ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (x : Fin N → Fin (K + 1)) :
    0 ≤ wt ε x := Finset.prod_nonneg fun v _ => qw_nonneg h0 h1 _

lemma sum_qw_ind {K : ℕ} (hK : 0 < K) (ε : ℝ) (i : Fin (K + 1)) (hi : i ≠ 0) :
    ∑ l, qw K ε l * (if l = i then 1 else 0) = ε / K := by
  simp [qw, hi]

lemma sum_qw {K : ℕ} (hK : 0 < K) (ε : ℝ) : ∑ l : Fin (K + 1), qw K ε l = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [qw, Fin.succ_ne_zero, if_false, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  field_simp
  ring

lemma sum_wt {N K : ℕ} (hK : 0 < K) (ε : ℝ) :
    ∑ x : Fin N → Fin (K + 1), wt ε x = 1 := by
  have := sum_wt_mul (N := N) (K := K) ε (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at this
  rw [this, Finset.prod_eq_one]
  intro v _; exact sum_qw hK ε

lemma pp_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (probabilityParameter p : ℝ) = p := by
  show max 0 (min 1 p) = p
  rw [min_eq_right h1, max_eq_right h0]

noncomputable def Vx {N K : ℕ} (x : Fin N → Fin (K + 1)) (i : Fin (K + 1)) : Finset (Fin N) :=
  univ.filter fun v => x v = i

lemma marginal {N K : ℕ} (hK : 0 < K) (ε : ℝ) (i : Fin (K + 1)) (hi : i ≠ 0)
    (E : Finset (Fin N) → Prop) :
    ∑ x : Fin N → Fin (K + 1), wt ε x * (if E (Vx x i) then 1 else 0)
      = ∑ S ∈ univ.filter E, (ε / K) ^ S.card * (1 - ε / K) ^ (N - S.card) := by
  have key : ∀ S : Finset (Fin N), (ε / K) ^ S.card * (1 - ε / K) ^ (N - S.card) =
      ∑ x : Fin N → Fin (K + 1), wt ε x *
        ∏ v, (if (x v = i ↔ v ∈ S) then (1 : ℝ) else 0) := by
    intro S
    rw [sum_wt_mul ε (fun v l => if (l = i ↔ v ∈ S) then (1 : ℝ) else 0)]
    have h1 : ∀ v, ∑ l, qw K ε l * (if (l = i ↔ v ∈ S) then (1 : ℝ) else 0) =
        if v ∈ S then ε / K else 1 - ε / K := by
      intro v
      by_cases hv : v ∈ S
      · simp only [hv, iff_true, if_true]; exact sum_qw_ind hK ε i hi
      · simp only [hv, iff_false, if_false]
        have h2 := sum_qw_ind hK ε i hi
        have h3 := sum_qw hK ε
        have : ∀ l, qw K ε l * (if ¬ l = i then (1 : ℝ) else 0) =
            qw K ε l - qw K ε l * (if l = i then 1 else 0) := by
          intro l; split_ifs <;> simp_all
        rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_sub_distrib, h2, h3]
    rw [Finset.prod_congr rfl fun v _ => h1 v, Finset.prod_ite]
    simp only [Finset.prod_const]
    congr 2
    · congr 1; ext v; simp
    · have : (univ.filter fun v => v ∉ S).card = N - S.card := by
        rw [Finset.filter_not, Finset.card_sdiff_of_subset (by intro v; simp)]
        simp
      rw [this]
  rw [Finset.sum_congr rfl fun S _ => key S, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have : ∀ S : Finset (Fin N), ∏ v, (if (x v = i ↔ v ∈ S) then (1 : ℝ) else 0) =
      if Vx x i = S then 1 else 0 := by
    intro S
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h; ext v; simp [Vx, h v]
    · intro h v _; rw [← h]; simp [Vx]
  simp_rw [this]
  rw [Finset.sum_ite_eq]
  simp

/-- the finite-sum form of sampleProbability with clean parameter. -/
noncomputable def sp (N : ℕ) (p : ℝ) (E : Finset (Fin N) → Prop) : ℝ :=
  ∑ S ∈ univ.filter E, p ^ S.card * (1 - p) ^ (N - S.card)

lemma sample_eq_sp {N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (E : Finset (Fin N) → Prop) :
    sampleProbability p E = sp N p E := by
  rw [Aux.sampleProbability_eq_sum, pp_eq h0 h1, sp]

lemma sp_compl {N : ℕ} (p : ℝ) (E : Finset (Fin N) → Prop) :
    sp N p E + sp N p (fun S => ¬ E S) = 1 := by
  unfold sp
  rw [Finset.sum_filter_add_sum_filter_not]
  have := Finset.sum_pow_mul_eq_add_pow p (1 - p) (univ : Finset (Fin N))
  rw [Finset.powerset_univ] at this
  simp only [Finset.card_univ, Fintype.card_fin] at this
  rw [this]; simp

lemma sp_mono {N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (E F : Finset (Fin N) → Prop)
    (h : ∀ S, E S → F S) : sp N p E ≤ sp N p F := by
  unfold sp
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h S
  · intro S _ _; have : 0 ≤ 1 - p := by linarith
    positivity


lemma exp_neg_card {N K : ℕ} (x : Fin N → Fin (K + 1)) (i : Fin (K + 1)) (P : Fin N → Prop) :
    Real.exp (-(((Vx x i).filter P).card : ℝ)) =
      ∏ v, (if x v = i ∧ P v then Real.exp (-1) else 1) := by
  have hc : (((Vx x i).filter P).card : ℝ) = ∑ v, (if x v = i ∧ P v then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole, Vx, Finset.filter_filter]
  rw [hc, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs <;> simp

lemma hall_tail0 {N K : ℕ} (hK : 0 < K) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (i : Fin (K + 1)) (hi : i ≠ 0) (P : Fin N → Prop) (m : ℕ) :
    ∑ x : Fin N → Fin (K + 1), wt ε x * (if ((Vx x i).filter P).card < m then 1 else 0)
      ≤ Real.exp m * Real.exp (-(ε / K) / 2 * (univ.filter P).card) := by
  have hpt : ∀ x : Fin N → Fin (K + 1),
      wt ε x * (if ((Vx x i).filter P).card < m then (1 : ℝ) else 0) ≤
        Real.exp m * (wt ε x * ∏ v, (if x v = i ∧ P v then Real.exp (-1) else 1)) := by
    intro x
    rw [← exp_neg_card]
    have hw := wt_nonneg (K := K) hε0 hε1 x
    split_ifs with h
    · have : (1 : ℝ) ≤ Real.exp m * Real.exp (-(((Vx x i).filter P).card : ℝ)) := by
        rw [← Real.exp_add]; apply Real.one_le_exp
        have : (((Vx x i).filter P).card : ℝ) ≤ m := by exact_mod_cast h.le
        linarith
      nlinarith
    · rw [mul_zero]; positivity
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [sum_wt_mul ε (fun v l => if l = i ∧ P v then Real.exp (-1) else 1)]
  have hp0 : 0 ≤ ε / K := by positivity
  have he : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_eq_one_div]
    rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have h1 : ∀ v, ∑ l, qw K ε l * (if l = i ∧ P v then Real.exp (-1) else 1) =
      if P v then 1 - ε / K + ε / K * Real.exp (-1) else 1 := by
    intro v
    by_cases hv : P v
    · simp only [hv, and_true]
      have : ∀ l, qw K ε l * (if l = i then Real.exp (-1) else 1) =
          qw K ε l + (Real.exp (-1) - 1) * (qw K ε l * if l = i then 1 else 0) := by
        intro l; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_qw hK, sum_qw_ind hK ε i hi]
      simp; ring
    · simp [hv, sum_qw hK]
  rw [Finset.prod_congr rfl fun v _ => h1 v, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  rw [show -(ε / K) / 2 * ((univ.filter P).card : ℝ) = ((univ.filter P).card : ℝ) * (-(ε / K) / 2)
    by ring, Real.exp_nat_mul]
  apply pow_le_pow_left₀
  · have hpk : ε / K ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK)]
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    nlinarith [Real.exp_pos (-1)]
  · have := Real.add_one_le_exp (-(ε / K) / 2)
    nlinarith

lemma hall_tail {N K : ℕ} (hK : 0 < K) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (i : Fin (K + 1)) (hi : i ≠ 0) (P : Fin N → Prop) (m : ℕ)
    (F : (Fin N → Fin (K + 1)) → Finset (Fin N)) (hF : ∀ x w, w ∈ F x ↔ x w = i ∧ P w)
    (A : Finset (Fin N)) (hA : ∀ w, w ∈ A ↔ P w) :
    ∑ x : Fin N → Fin (K + 1), wt ε x * (if (F x).card < m then 1 else 0)
      ≤ Real.exp m * Real.exp (-(ε / K) / 2 * A.card) := by
  have h1 : ∀ x, F x = (Vx x i).filter P := by
    intro x; ext w; rw [hF]; simp [Vx]
  have h2 : A = univ.filter P := by ext w; rw [hA]; simp
  simp_rw [h1, h2]
  exact hall_tail0 hK hε0 hε1 i hi P m

lemma c_tail {N K : ℕ} (hK : 0 < K) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (r : ℝ) :
    ∑ x : Fin N → Fin (K + 1), wt ε x * (if r < ((univ.filter fun v => x v ≠ 0).card : ℝ) then 1 else 0)
      ≤ Real.exp (-r + 2 * ε * N) := by
  have hpt : ∀ x : Fin N → Fin (K + 1),
      wt ε x * (if r < ((univ.filter fun v => x v ≠ 0).card : ℝ) then (1 : ℝ) else 0) ≤
        Real.exp (-r) * (wt ε x * ∏ v, (if x v ≠ 0 then Real.exp 1 else 1)) := by
    intro x
    have hw := wt_nonneg (K := K) hε0 hε1 x
    have hc : ∏ v, (if x v ≠ 0 then Real.exp 1 else 1) =
        Real.exp (((univ.filter fun v => x v ≠ 0).card : ℝ)) := by
      have : (((univ.filter fun v => x v ≠ 0).card : ℝ)) = ∑ v, (if x v ≠ 0 then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole]
      rw [this, Real.exp_sum]
      refine Finset.prod_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [hc]
    split_ifs with h
    · have : (1 : ℝ) ≤ Real.exp (-r) * Real.exp (((univ.filter fun v => x v ≠ 0).card : ℝ)) := by
        rw [← Real.exp_add]; apply Real.one_le_exp; linarith
      nlinarith
    · rw [mul_zero]; positivity
  refine (Finset.sum_le_sum fun x _ => hpt x).trans ?_
  rw [← Finset.mul_sum, sum_wt_mul ε (fun v l => if l ≠ 0 then Real.exp 1 else 1)]
  have h1 : ∑ l, qw K ε l * (if l ≠ 0 then Real.exp 1 else 1) = 1 + ε * (Real.exp 1 - 1) := by
    rw [Fin.sum_univ_succ]
    simp only [qw, Fin.succ_ne_zero, if_false, if_true, ne_eq, not_false_eq_true, not_true_eq_false,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    field_simp; ring
  rw [Finset.prod_congr rfl fun v _ => h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.exp_add, mul_comm (2 * ε) _, Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply pow_le_pow_left₀
  · have := Real.exp_one_gt_d9; nlinarith
  · have h3 := Real.exp_one_lt_d9
    have := Real.add_one_le_exp (2 * ε)
    nlinarith


lemma tough_mono {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {t s : ℝ}
    (h : ToughOn G W t) (hst : s ≤ t) : ToughOn G W s := by
  intro S hS h2
  have := h S hS h2
  have hc : (0 : ℝ) ≤ (components G (W \ S)).card := by positivity
  nlinarith

lemma walk_stuck {N : ℕ} (G : SimpleGraph (Fin N)) (W : Finset (Fin N)) (v : Fin N)
    (hiso : ∀ w ∈ W, ¬ G.Adj v w) :
    ∀ (a b : (W : Set (Fin N))) (_ : (G.induce (W : Set (Fin N))).Walk a b), a.1 = v → b.1 = v := by
  intro a b p
  induction p with
  | nil => exact id
  | @cons x y z h q ih =>
    intro ha
    exfalso
    have h' : G.Adj x.1 y.1 := h
    rw [ha] at h'
    exact hiso y.1 y.2 h'

lemma component_eq_singleton {N : ℕ} (G : SimpleGraph (Fin N)) (W : Finset (Fin N)) (v : Fin N)
    (hv : v ∈ W) (hiso : ∀ w ∈ W, ¬ G.Adj v w) : component G W v = {v} := by
  ext u
  simp only [component, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, hu, hr⟩
    obtain ⟨p⟩ := hr
    exact walk_stuck G W v hiso _ _ p rfl
  · rintro rfl
    exact ⟨hv, hv, hv, SimpleGraph.Reachable.refl _⟩

lemma mem_component_self {N : ℕ} (G : SimpleGraph (Fin N)) (W : Finset (Fin N)) (u : Fin N)
    (hu : u ∈ W) : u ∈ component G W u := by
  simp only [component, Finset.mem_filter]
  exact ⟨hu, hu, hu, SimpleGraph.Reachable.refl _⟩

noncomputable def Nb {N : ℕ} (G : SimpleGraph (Fin N)) (I : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter fun w => ∃ u ∈ I, G.Adj u w

lemma nb_bound {N : ℕ} (G : SimpleGraph (Fin N)) (t : ℝ) (hG : Tough G t) (ht : 0 ≤ t)
    (I : Finset (Fin N)) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) (hne : I.Nonempty) :
    min t ((N : ℝ) - 1) * I.card ≤ (Nb G I).card := by
  set W := univ \ Nb G I with hW
  have hIW : I ⊆ W := by
    intro v hv
    simp only [hW, Nb, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_exists,
      not_and]
    intro u hu; exact hind u hu v hv
  have hiso : ∀ v ∈ I, ∀ w ∈ W, ¬ G.Adj v w := by
    intro v hv w hw hadj
    simp only [hW, Nb, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and] at hw
    exact hw ⟨v, hv, hadj⟩
  have hsub : I.image (fun v => ({v} : Finset (Fin N))) ⊆ components G W := by
    intro C hC
    simp only [Finset.mem_image] at hC
    obtain ⟨v, hv, rfl⟩ := hC
    simp only [components, Finset.mem_image]
    exact ⟨v, hIW hv, component_eq_singleton G W v (hIW hv) (hiso v hv)⟩
  have hcardI : I.card ≤ (components G W).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h)] at this
  have htough := hG (Nb G I) (Finset.subset_univ _)
  have hmin : min t ((N : ℝ) - 1) ≤ t := min_le_left _ _
  by_cases h2 : 2 ≤ I.card
  · have hc := htough (le_trans h2 hcardI)
    have : (I.card : ℝ) ≤ (components G W).card := by exact_mod_cast hcardI
    have hI0 : (0 : ℝ) ≤ I.card := by positivity
    nlinarith
  · have h1 : I.card = 1 := by
      have := hne.card_pos; omega
    rw [h1]
    by_cases hex : ∃ u ∈ W, u ∉ I
    · obtain ⟨u, huW, huI⟩ := hex
      have hsub2 : insert (component G W u) (I.image (fun v => ({v} : Finset (Fin N)))) ⊆
          components G W := by
        refine Finset.insert_subset ?_ hsub
        simp only [components, Finset.mem_image]; exact ⟨u, huW, rfl⟩
      have hnot : component G W u ∉ I.image (fun v => ({v} : Finset (Fin N))) := by
        intro hm
        simp only [Finset.mem_image] at hm
        obtain ⟨v, hv, hveq⟩ := hm
        have := mem_component_self G W u huW
        rw [← hveq, Finset.mem_singleton] at this
        exact huI (this ▸ hv)
      have := Finset.card_le_card hsub2
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h), h1] at this
      have hc := htough this
      have : (2 : ℝ) ≤ (components G W).card := by exact_mod_cast this
      push_cast
      nlinarith
    · push Not at hex
      have hWI : W ⊆ I := fun u hu => hex u hu
      have hcardW : W.card ≤ 1 := h1 ▸ Finset.card_le_card hWI
      have : (Nb G I).card + W.card = N := by
        rw [hW, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        have := Finset.card_le_univ (Nb G I)
        simp only [Finset.card_univ, Fintype.card_fin] at this ⊢
        omega
      have : (N : ℝ) - 1 ≤ (Nb G I).card := by
        have h' : N ≤ (Nb G I).card + 1 := by omega
        have : (N : ℝ) ≤ (Nb G I).card + 1 := by exact_mod_cast h'
        linarith
      push_cast
      have := min_le_right t ((N : ℝ) - 1)
      linarith


lemma sum_subsets_pow {N : ℕ} (y : ℝ) (hy : 0 ≤ y) (hyN : (N : ℝ) * y ≤ 1)
    (𝓘 : Finset (Finset (Fin N))) (h𝓘 : ∀ I ∈ 𝓘, I.Nonempty) :
    ∑ I ∈ 𝓘, y ^ I.card ≤ 3 * N * y := by
  have hall : ∑ I : Finset (Fin N), y ^ I.card = (y + 1) ^ N := by
    have := Finset.sum_pow_mul_eq_add_pow y 1 (univ : Finset (Fin N))
    rw [Finset.powerset_univ] at this
    simpa using this
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin N)))
    (fun I => I.Nonempty) (fun I => y ^ I.card)
  have hempty : (univ.filter fun I : Finset (Fin N) => ¬ I.Nonempty) = {∅} := by
    ext I; simp [Finset.not_nonempty_iff_eq_empty]
  rw [hempty, Finset.sum_singleton, Finset.card_empty, pow_zero, hall] at hsplit
  have hsub : ∑ I ∈ 𝓘, y ^ I.card ≤ ∑ I ∈ univ.filter (fun I : Finset (Fin N) => I.Nonempty), y ^ I.card := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro I hI; simp [h𝓘 I hI]
    · intro I _ _; positivity
  have h1 : (y + 1) ^ N ≤ Real.exp (N * y) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp y]) N
  have h2 : Real.exp (N * y) - 1 ≤ (N * y) * Real.exp (N * y) := by
    have h3 := Real.add_one_le_exp (-(N * y))
    have h4 : Real.exp (-(N * y)) * Real.exp (N * y) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 := Real.exp_pos (N * y)
    nlinarith
  have h6 : Real.exp (N * y) ≤ 3 := by
    have := Real.exp_le_exp.2 hyN
    have h7 := Real.exp_one_lt_d9
    linarith
  have hNy : 0 ≤ (N : ℝ) * y := by positivity
  nlinarith


lemma core {N K : ℕ} (G : SimpleGraph (Fin N)) (t a b ε δ : ℝ) (hK : 2 ≤ K)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hGt : Tough G t) (ht0 : 0 ≤ t)
    (hT : 1 - (2 : ℝ) ^ (-(b * (ε / K) ^ 2 * t)) ≤
      sampleProbability (ε / K) (fun W => ToughOn G W (a * (ε / K) ^ 2 * t)))
    (hap : 1 ≤ a * (ε / K) ^ 2 * t)
    (hnum : K * (2 : ℝ) ^ (-(b * (ε / K) ^ 2 * t)) +
        3 * K * N * Real.exp (2 - (ε / K) * min t ((N : ℝ) - 1) / 2) +
        Real.exp (-(δ * N) + 2 * ε * N) < 1)
    (hyN : (N : ℝ) * Real.exp (2 - (ε / K) * min t ((N : ℝ) - 1) / 2) ≤ 1) :
    ∃ V : Fin (K + 1) → Finset (Fin N),
        (∀ i i', i ≠ i' → Disjoint (V i) (V i')) ∧
        (1 - δ) * (N : ℝ) ≤ ((V 0).card : ℝ) ∧
        (∀ i : Fin (K + 1), i ≠ 0 → ToughOn G (V i) 1) ∧
        (∀ i : Fin (K + 1), i ≠ 0 → ∀ I : Finset (Fin N), I ⊆ V 0 →
          (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
          2 * I.card ≤ ((V i).filter fun w => ∃ u ∈ I, G.Adj u w).card) := by
  have hK0 : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  set p := ε / K with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one hKr]; have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  set y := Real.exp (2 - p * min t ((N : ℝ) - 1) / 2) with hy
  set idx := (univ : Finset (Fin (K + 1))).erase 0 with hidx
  have hcard : idx.card = K := by
    rw [hidx, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  set 𝓘 := (univ : Finset (Finset (Fin N))).filter
    (fun I => I.Nonempty ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) with h𝓘
  let f1 : (Fin N → Fin (K + 1)) → ℝ := fun x =>
    ∑ i ∈ idx, (if ¬ ToughOn G (Vx x i) 1 then 1 else 0)
  let f2 : (Fin N → Fin (K + 1)) → ℝ := fun x =>
    ∑ i ∈ idx, ∑ I ∈ 𝓘, (if ((Vx x i).filter fun w => ∃ u ∈ I, G.Adj u w).card < 2 * I.card
      then 1 else 0)
  let f3 : (Fin N → Fin (K + 1)) → ℝ := fun x =>
    if δ * N < ((univ.filter fun v => x v ≠ 0).card : ℝ) then 1 else 0
  -- bound for f1
  have b1 : ∑ x, wt ε x * f1 x ≤ K * (2 : ℝ) ^ (-(b * p ^ 2 * t)) := by
    simp only [f1, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i ∈ idx, ∑ x, wt ε x * (if ¬ ToughOn G (Vx x i) 1 then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ (-(b * p ^ 2 * t)) := by
      intro i hi
      have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
      have hm := marginal (N := N) hK0 ε i hi0 (fun W => ¬ ToughOn G W 1)
      have hm' : (∑ x, wt ε x * (if ¬ ToughOn G (Vx x i) 1 then (1 : ℝ) else 0)) =
          sp N p (fun W => ¬ ToughOn G W 1) := by
        rw [sp, hp]; convert hm
      rw [hm']
      have h1 := sp_mono hp0 hp1 (fun W => ¬ ToughOn G W 1)
        (fun W => ¬ ToughOn G W (a * p ^ 2 * t)) (fun W hW h => hW (tough_mono h hap))
      have h2 := sp_compl (N := N) p (fun W => ToughOn G W (a * p ^ 2 * t))
      rw [sample_eq_sp hp0 hp1] at hT
      unfold sp at h1 h2 hT ⊢
      linarith
    calc _ ≤ ∑ i ∈ idx, (2 : ℝ) ^ (-(b * p ^ 2 * t)) := Finset.sum_le_sum this
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  -- bound for f2
  have b2 : ∑ x, wt ε x * f2 x ≤ 3 * K * N * y := by
    simp only [f2, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hI : ∀ i ∈ idx, ∑ x, ∑ I ∈ 𝓘, wt ε x *
        (if ((Vx x i).filter fun w => ∃ u ∈ I, G.Adj u w).card < 2 * I.card then (1 : ℝ) else 0)
        ≤ 3 * N * y := by
      intro i hi
      have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
      rw [Finset.sum_comm]
      have hterm : ∀ I ∈ 𝓘, ∑ x, wt ε x *
          (if ((Vx x i).filter fun w => ∃ u ∈ I, G.Adj u w).card < 2 * I.card then (1 : ℝ) else 0)
          ≤ y ^ I.card := by
        intro I hI
        simp only [h𝓘, Finset.mem_filter, Finset.mem_univ, true_and] at hI
        have h1 := hall_tail hK0 hε0.le hε1 i hi0 (fun w => ∃ u ∈ I, G.Adj u w) (2 * I.card)
          (fun x => (Vx x i).filter fun w => ∃ u ∈ I, G.Adj u w)
          (by intro x w; simp [Vx]) (Nb G I) (by intro w; simp [Nb])
        have hnb := nb_bound G t hGt ht0 I hI.2 hI.1
        refine h1.trans ?_
        rw [hy, ← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.2
        push_cast
        have : -(ε / K) / 2 * ((Nb G I).card : ℝ) ≤ -(ε / K) / 2 * (min t ((N : ℝ) - 1) * I.card) := by
          have : 0 ≤ (ε / K) / 2 := by positivity
          nlinarith
        rw [← hp] at this ⊢
        nlinarith
      refine (Finset.sum_le_sum hterm).trans ?_
      have hy0 : 0 ≤ y := (Real.exp_pos _).le
      exact sum_subsets_pow y hy0 hyN 𝓘 (fun I hI => by
        simp only [h𝓘, Finset.mem_filter] at hI; exact hI.2.1)
    calc _ ≤ ∑ i ∈ idx, 3 * (N : ℝ) * y := Finset.sum_le_sum hI
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
  have b3 : ∑ x, wt ε x * f3 x ≤ Real.exp (-(δ * N) + 2 * ε * N) :=
    c_tail hK0 hε0.le hε1 (δ * N)
  -- existence of a good labeling
  have hex : ∃ x : Fin N → Fin (K + 1), f1 x + f2 x + f3 x < 1 := by
    by_contra hcon
    push Not at hcon
    have hs := sum_wt (N := N) hK0 ε
    have : ∑ x, wt ε x * 1 ≤ ∑ x, wt ε x * (f1 x + f2 x + f3 x) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hcon x) (wt_nonneg hε0.le hε1 x)
    simp only [mul_one, mul_add, Finset.sum_add_distrib] at this
    linarith
  obtain ⟨x, hx⟩ := hex
  have hf1 : 0 ≤ f1 x := Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hf2 : 0 ≤ f2 x := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun I _ => by
    split_ifs <;> norm_num
  have hf3 : 0 ≤ f3 x := by simp only [f3]; split_ifs <;> norm_num
  refine ⟨Vx x, ?_, ?_, ?_, ?_⟩
  · intro i i' hii'
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Vx, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    exact hii' (hv ▸ hv')
  · have hc : ¬ (δ * N < ((univ.filter fun v => x v ≠ 0).card : ℝ)) := by
      intro hc
      have : f3 x = 1 := by simp only [f3, hc, if_true]
      linarith
    · push Not at hc
      have : (Vx x 0).card + (univ.filter fun v => x v ≠ 0).card = N := by
        rw [Vx, Finset.card_filter_add_card_filter_not]; simp
      have : ((Vx x 0).card : ℝ) + ((univ.filter fun v => x v ≠ 0).card : ℝ) = N := by
        exact_mod_cast this
      linarith
  · intro i hi
    by_contra hnt
    have : (1 : ℝ) ≤ f1 x := by
      have := Finset.single_le_sum (f := fun i => (if ¬ ToughOn G (Vx x i) 1 then (1 : ℝ) else 0))
        (fun i _ => by split_ifs <;> norm_num) (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
      simp only [hnt, not_false_eq_true, if_true] at this
      exact this
    linarith
  · intro i hi I hIsub hind
    by_cases hne : I.Nonempty
    · by_contra hlt
      push Not at hlt
      have hI𝓘 : I ∈ 𝓘 := by
        simp only [h𝓘, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hne, hind⟩
      have : (1 : ℝ) ≤ f2 x := by
        have h1 := Finset.single_le_sum
          (f := fun I => (if ((Vx x i).filter fun w => ∃ u ∈ I, G.Adj u w).card < 2 * I.card
            then (1 : ℝ) else 0)) (fun I _ => by split_ifs <;> norm_num) hI𝓘
        have h2 := Finset.single_le_sum
          (f := fun i => ∑ I ∈ 𝓘, (if ((Vx x i).filter fun w => ∃ u ∈ I, G.Adj u w).card < 2 * I.card
            then (1 : ℝ) else 0))
          (fun i _ => Finset.sum_nonneg fun I _ => by split_ifs <;> norm_num)
          (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
        simp only [hlt, if_true] at h1
        exact h1.trans h2
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]


def Kf (N : ℕ) : ℕ := 4 * (Nat.log 2 N + 1) + 1

lemma Kf_stop (N : ℕ) : (1 - 1 / 4 : ℝ) ^ (Kf N - 1) * (N : ℝ) < 2 := by
  set m := Nat.log 2 N
  have hk : Kf N - 1 = 4 * (m + 1) := by simp [Kf, m]
  rw [hk, pow_mul]
  have hN : (N : ℝ) < 2 ^ (m + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have h1 : ((1 - 1 / 4 : ℝ) ^ 4) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (1 / 2 : ℝ) ^ (m + 1) * 2 ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
  have h3 : (0 : ℝ) ≤ ((1 - 1 / 4 : ℝ) ^ 4) ^ (m + 1) := by positivity
  have h4 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have h5 : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 h4, mul_lt_mul_of_pos_left hN h5]

lemma Kf_le (N : ℕ) (hL : 1 ≤ Real.log N) : (Kf N : ℝ) ≤ 17 * Real.log N := by
  have hN0 : N ≠ 0 := by
    rintro rfl; simp at hL; linarith
  set m := Nat.log 2 N
  have h2m : ((2 : ℕ) ^ m : ℝ) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN0
  push_cast at h2m
  have hlog : (m : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2m
  have hl2 := Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have : (m : ℝ) ≤ 2 * Real.log N := by nlinarith
  simp only [Kf]; push_cast
  linarith

lemma Kf_ge (N : ℕ) : 5 ≤ Kf N := by unfold Kf; omega

lemma r_pt (ε M L p t : ℝ) (hε0 : 0 < ε) (hL1 : 1 ≤ L) (hpl : ε / (17 * L) ≤ p) (hp0 : 0 ≤ p)
    (htM : M * L ^ 3 ≤ t) (hM : 170 / ε ≤ M) : 6 * L + 4 ≤ p * t := by
  have hL0 : 0 < L := by linarith
  have h1 : ε / (17 * L) * (M * L ^ 3) ≤ p * t :=
    mul_le_mul hpl htM (by have : 0 < M := lt_of_lt_of_le (by positivity) hM; positivity) hp0
  have h2 : ε / (17 * L) * (M * L ^ 3) = ε * M * L ^ 2 / 17 := by field_simp
  have h3 : 170 / ε * ε = 170 := by field_simp
  have h4 : 170 ≤ M * ε := by rw [← h3]; exact mul_le_mul_of_nonneg_right hM hε0.le
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg L)
  have h6 := mul_nonneg (by linarith : (0 : ℝ) ≤ L - 1) (by linarith : (0 : ℝ) ≤ 10 * L + 4)
  have h7 : ε * M * L ^ 2 / 17 = M * ε * L ^ 2 / 17 := by ring
  linarith

lemma r_pN (ε L p : ℝ) (N : ℕ) (hε0 : 0 < ε) (hL1 : 1 ≤ L) (hpl : ε / (17 * L) ≤ p) (hp0 : 0 ≤ p)
    (hL3 : L ^ 3 ≤ ε / 340 * N) (hN2 : (2 : ℝ) ≤ N) : 6 * L + 4 ≤ p * ((N : ℝ) - 1) := by
  have hL0 : 0 < L := by linarith
  have hL2 : L ^ 2 ≤ L ^ 3 := by
    have := mul_le_mul_of_nonneg_left hL1 (sq_nonneg L)
    nlinarith
  have hN1 : 170 * L ^ 2 / ε ≤ (N : ℝ) - 1 := by
    have h1 : L ^ 2 ≤ ε / 340 * N := le_trans hL2 hL3
    have h2 : 170 * L ^ 2 / ε ≤ (N : ℝ) / 2 := by
      rw [div_le_iff₀ hε0]
      have : ε / 340 * N * 170 = ε * (N / 2) := by ring
      nlinarith
    linarith
  have h1 : ε / (17 * L) * (170 * L ^ 2 / ε) ≤ p * ((N : ℝ) - 1) :=
    mul_le_mul hpl hN1 (by positivity) hp0
  have h2 : ε / (17 * L) * (170 * L ^ 2 / ε) = 10 * L := by field_simp; ring
  linarith

set_option maxHeartbeats 1000000 in
lemma step {N : ℕ} (G : SimpleGraph (Fin N)) (t a b ε δ M : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hεδ : ε ≤ δ / 4) (hδ : 0 < δ)
    (hM : 170 / ε + 2312 / (b * ε ^ 2) + 289 / (a * ε ^ 2) ≤ M)
    (hL7 : 7 ≤ Real.log N) (hL3 : Real.log N ^ 3 ≤ ε / 340 * N)
    (htM : M * Real.log N ^ 3 ≤ t) (hNδ : 8 / δ ≤ N) (hGt : Tough G t)
    (hT : 1 - (2 : ℝ) ^ (-(b * (ε / Kf N) ^ 2 * t)) ≤
      sampleProbability (ε / Kf N) (fun W => ToughOn G W (a * (ε / Kf N) ^ 2 * t))) :
    ∃ k : ℕ, 2 ≤ k ∧
      (1 - 1 / 4 : ℝ) ^ (k - 1) * (N : ℝ) < 2 ∧
      ∃ V : Fin (k + 1) → Finset (Fin N),
        (∀ i i', i ≠ i' → Disjoint (V i) (V i')) ∧
        (1 - δ) * (N : ℝ) ≤ ((V 0).card : ℝ) ∧
        (∀ i : Fin (k + 1), i ≠ 0 → ToughOn G (V i) 1) ∧
        (∀ i : Fin (k + 1), i ≠ 0 → ∀ I : Finset (Fin N), I ⊆ V 0 →
          (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
          2 * I.card ≤ ((V i).filter fun w => ∃ u ∈ I, G.Adj u w).card) := by
  refine ⟨Kf N, by have := Kf_ge N; omega, Kf_stop N, ?_⟩
  set L := Real.log N with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hNpos : (0 : ℝ) < N := by
    by_contra h; push Not at h
    have : (N : ℝ) = 0 := le_antisymm h (by positivity)
    rw [hLdef, this, Real.log_zero] at hL7; linarith
  have hNexp : Real.exp L = N := Real.exp_log hNpos
  set K := Kf N with hKdef
  have hKle : (K : ℝ) ≤ 17 * L := Kf_le N hL1
  have hK5 : (5 : ℝ) ≤ K := by exact_mod_cast Kf_ge N
  set p := ε / K with hp
  have hpl : ε / (17 * L) ≤ p := div_le_div_of_nonneg_left hε0.le (by positivity) hKle
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by rw [hp, div_le_one (by linarith)]; linarith
  have hεL : 0 < ε / (17 * L) := by positivity
  have hL3pos : 0 < L ^ 3 := by positivity
  have hMpos1 : 170 / ε ≤ M := by
    have : 0 ≤ 2312 / (b * ε ^ 2) := by positivity
    have : 0 ≤ 289 / (a * ε ^ 2) := by positivity
    linarith
  have hMpos2 : 2312 / (b * ε ^ 2) ≤ M := by
    have : 0 ≤ 170 / ε := by positivity
    have : 0 ≤ 289 / (a * ε ^ 2) := by positivity
    linarith
  have hMpos3 : 289 / (a * ε ^ 2) ≤ M := by
    have : 0 ≤ 170 / ε := by positivity
    have : 0 ≤ 2312 / (b * ε ^ 2) := by positivity
    linarith
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hMpos1
  have ht0 : 0 ≤ t := le_trans (by positivity) htM
  -- p^2 t ≥ ε^2 M L / 289
  have hp2t : ε ^ 2 * M * L / 289 ≤ p ^ 2 * t := by
    have h1 : (ε / (17 * L)) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hεL.le hpl 2
    have h2 : (ε / (17 * L)) ^ 2 * (M * L ^ 3) ≤ p ^ 2 * t :=
      mul_le_mul h1 htM (by positivity) (by positivity)
    have h3 : (ε / (17 * L)) ^ 2 * (M * L ^ 3) = ε ^ 2 * M * L / 289 := by
      field_simp; ring
    linarith
  have hap : 1 ≤ a * p ^ 2 * t := by
    have h1 : 289 / (a * ε ^ 2) * (a * ε ^ 2) = 289 := by field_simp
    have h2 : 289 ≤ M * (a * ε ^ 2) := by
      rw [← h1]; exact mul_le_mul_of_nonneg_right hMpos3 (by positivity)
    have : a * (ε ^ 2 * M * L / 289) ≤ a * (p ^ 2 * t) := mul_le_mul_of_nonneg_left hp2t ha.le
    nlinarith
  have hbig : 8 * L ≤ b * p ^ 2 * t := by
    have h1 : 2312 / (b * ε ^ 2) * (b * ε ^ 2) = 2312 := by field_simp
    have h2 : 2312 ≤ M * (b * ε ^ 2) := by
      rw [← h1]; exact mul_le_mul_of_nonneg_right hMpos2 (by positivity)
    have : b * (ε ^ 2 * M * L / 289) ≤ b * (p ^ 2 * t) := mul_le_mul_of_nonneg_left hp2t hb.le
    nlinarith
  -- tough term
  have hexpL : L * Real.exp (-(2 * L)) ≤ Real.exp (-L) := by
    have h1 : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    have h2 : Real.exp L * Real.exp (-(2 * L)) = Real.exp (-L) := by rw [← Real.exp_add]; ring_nf
    nlinarith [Real.exp_pos (-(2 * L))]
  have hT1 : (K : ℝ) * (2 : ℝ) ^ (-(b * p ^ 2 * t)) ≤ 17 * Real.exp (-L) := by
    have h1 : (2 : ℝ) ^ (-(b * p ^ 2 * t)) ≤ Real.exp (-(2 * L)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.2
      have := Real.log_two_gt_d9
      nlinarith
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(b * p ^ 2 * t)) := by positivity
    calc (K : ℝ) * (2 : ℝ) ^ (-(b * p ^ 2 * t)) ≤ 17 * L * Real.exp (-(2 * L)) :=
          mul_le_mul hKle h1 h2 (by positivity)
      _ = 17 * (L * Real.exp (-(2 * L))) := by ring
      _ ≤ 17 * Real.exp (-L) := by linarith
  -- Hall term
  set τ := min t ((N : ℝ) - 1) with hτ
  have hpt : 6 * L + 4 ≤ p * t := r_pt ε M L p t hε0 hL1 hpl hp0.le htM hMpos1
  have hpN : 6 * L + 4 ≤ p * ((N : ℝ) - 1) := r_pN ε L p N hε0 hL1 hpl hp0.le hL3 (by
        have := Real.add_one_le_exp L
        rw [hNexp] at this; linarith)
  have hpτ : 6 * L + 4 ≤ p * τ := by
    rcases min_choice t ((N : ℝ) - 1) with h | h <;> rw [hτ, h] <;> assumption
  set y := Real.exp (2 - p * τ / 2) with hy
  have hy3 : y ≤ Real.exp (-(3 * L)) := Real.exp_le_exp.2 (by linarith)
  have hNy : (N : ℝ) * y ≤ 1 := by
    rw [← hNexp]
    calc Real.exp L * y ≤ Real.exp L * Real.exp (-(3 * L)) :=
          mul_le_mul_of_nonneg_left hy3 (Real.exp_pos _).le
      _ = Real.exp (-(2 * L)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hH : 3 * K * N * y ≤ 51 * Real.exp (-L) := by
    have h1 : (N : ℝ) * y ≤ Real.exp (-(2 * L)) := by
      rw [← hNexp]
      calc Real.exp L * y ≤ Real.exp L * Real.exp (-(3 * L)) :=
            mul_le_mul_of_nonneg_left hy3 (Real.exp_pos _).le
        _ = Real.exp (-(2 * L)) := by rw [← Real.exp_add]; ring_nf
    have h2 : 0 ≤ (N : ℝ) * y := by positivity
    calc 3 * K * N * y = 3 * K * (N * y) := by ring
      _ ≤ 3 * (17 * L) * Real.exp (-(2 * L)) := by
          apply mul_le_mul (by linarith) h1 h2 (by positivity)
      _ = 51 * (L * Real.exp (-(2 * L))) := by ring
      _ ≤ 51 * Real.exp (-L) := by linarith
  -- C term
  have hC : Real.exp (-(δ * N) + 2 * ε * N) ≤ Real.exp (-4) := by
    apply Real.exp_le_exp.2
    have h1 : 8 ≤ δ * N := by rw [div_le_iff₀ hδ] at hNδ; linarith
    nlinarith
  have hsmall : Real.exp (-L) ≤ Real.exp (-7) := Real.exp_le_exp.2 (by linarith)
  have he7 : Real.exp (-7) * 1000 ≤ 1 := by
    have h1 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_one_gt_d9
    have h3 : (1000 : ℝ) ≤ Real.exp 7 := by
      rw [h1]
      have : (2.7 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
      norm_num at this ⊢; linarith
    have h4 : Real.exp (-7) * Real.exp 7 = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-7)]
  have he4 : Real.exp (-4) * 20 ≤ 1 := by
    have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_one_gt_d9
    have h3 : (20 : ℝ) ≤ Real.exp 4 := by
      rw [h1]
      have : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      norm_num at this ⊢; linarith
    have h4 : Real.exp (-4) * Real.exp 4 = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-4)]
  have hnum : K * (2 : ℝ) ^ (-(b * p ^ 2 * t)) + 3 * K * N * y +
      Real.exp (-(δ * N) + 2 * ε * N) < 1 := by
    linarith
  exact core G t a b ε δ (by have := Kf_ge N; omega) hε0 (by linarith) hGt ht0 hT hap hnum hNy

end RPAux

open RPAux in
theorem solution (n : ℕ → ℕ)
    (G : (j : ℕ) → SimpleGraph (Fin (n j))) (t : ℕ → ℝ)
    (hn : Tendsto n atTop atTop)
    (hG : ∀ᶠ j in atTop, Tough (G j) (t j))
    (ht : Tendsto (fun j => t j / (Real.log (n j : ℝ)) ^ 3) atTop atTop) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∃ k : ℕ, 2 ≤ k ∧
      (1 - 1 / 4 : ℝ) ^ (k - 1) * (n j : ℝ) < 2 ∧
      ∃ V : Fin (k + 1) → Finset (Fin (n j)),
        (∀ i i', i ≠ i' → Disjoint (V i) (V i')) ∧
        (1 - δ) * (n j : ℝ) ≤ ((V 0).card : ℝ) ∧
        (∀ i : Fin (k + 1), i ≠ 0 → ToughOn (G j) (V i) 1) ∧
        (∀ i : Fin (k + 1), i ≠ 0 → ∀ I : Finset (Fin (n j)), I ⊆ V 0 →
          (∀ u ∈ I, ∀ v ∈ I, ¬ (G j).Adj u v) →
          2 * I.card ≤ ((V i).filter fun w => ∃ u ∈ I, (G j).Adj u w).card) := by
  intro δ hδ
  obtain ⟨a, b, ha, hb, h12⟩ := robust_toughness_sampling
  set ε : ℝ := min δ 1 / 4 with hεdef
  have hmin0 : 0 < min δ 1 := lt_min hδ one_pos
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 4 := by have := min_le_right δ 1; rw [hεdef]; linarith
  have hεδ : ε ≤ δ / 4 := by have := min_le_left δ 1; rw [hεdef]; linarith
  set M : ℝ := 170 / ε + 2312 / (b * ε ^ 2) + 289 / (a * ε ^ 2) with hM
  have hMpos : 0 < M := by positivity
  let ps : ℕ → ℝ := fun j => ε / Kf (n j)
  have hLt : Tendsto (fun j => Real.log (n j : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have E1 : ∀ᶠ j in atTop, (7 : ℝ) ≤ Real.log (n j : ℝ) := hLt.eventually_ge_atTop 7
  have E2 : ∀ᶠ j in atTop, Real.log (n j : ℝ) ^ 3 ≤ ε / 340 * (n j : ℝ) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.comp hn)
    have h2 := (tendsto_order.1 h).2 (ε / 340) (by positivity)
    filter_upwards [h2, hn.eventually_ge_atTop 1] with j hj hj1
    simp only [Function.comp, one_mul, add_zero] at hj
    have hNpos : (0 : ℝ) < n j := by exact_mod_cast hj1
    rw [div_lt_iff₀ hNpos] at hj; linarith
  have E3 : ∀ᶠ j in atTop, M ≤ t j / Real.log (n j : ℝ) ^ 3 := ht.eventually_ge_atTop M
  have E6 : ∀ᶠ j in atTop, 8 / δ ≤ (n j : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hn).eventually_ge_atTop _
  have hps : ∀ j, ps j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    have hK : (5 : ℝ) ≤ Kf (n j) := by exact_mod_cast Kf_ge (n j)
    refine ⟨by positivity, ?_⟩
    show ε / Kf (n j) ≤ 1
    rw [div_le_one (by linarith)]; linarith
  have hpt : Tendsto (fun j => ps j ^ 2 * t j / Real.log (n j : ℝ)) atTop atTop := by
    have h := Tendsto.const_mul_atTop (show (0 : ℝ) < ε ^ 2 / 289 by positivity) ht
    refine tendsto_atTop_mono' atTop ?_ h
    filter_upwards [E1, E3] with j hL hMj
    set L := Real.log (n j : ℝ)
    have hL0 : 0 < L := by linarith
    have hK := Kf_le (n j) (by linarith)
    have hKpos : (0 : ℝ) < Kf (n j) := by have := Kf_ge (n j); positivity
    have hpl : ε / (17 * L) ≤ ε / Kf (n j) := div_le_div_of_nonneg_left hε0.le hKpos hK
    have ht0 : 0 ≤ t j := by
      rw [le_div_iff₀ (by positivity)] at hMj
      nlinarith [pow_pos hL0 3]
    have hsq : (ε / (17 * L)) ^ 2 ≤ (ε / Kf (n j)) ^ 2 := pow_le_pow_left₀ (by positivity) hpl 2
    calc ε ^ 2 / 289 * (t j / L ^ 3) = (ε / (17 * L)) ^ 2 * t j / L := by field_simp; ring
      _ ≤ (ε / Kf (n j)) ^ 2 * t j / L := by
          apply div_le_div_of_nonneg_right _ hL0.le
          exact mul_le_mul_of_nonneg_right hsq ht0
  have E4 := h12 n G ps t hn hps hG hpt
  filter_upwards [E1, E2, E3, E4, E6, hG] with j h1 h2 h3 h4 h6 hGj
  have htM : M * Real.log (n j : ℝ) ^ 3 ≤ t j := by
    rw [le_div_iff₀ (by positivity)] at h3; linarith
  exact step (G j) (t j) a b ε δ M ha hb hε0 hε1 hεδ hδ le_rfl h1 h2 htM h6 hGj h4
