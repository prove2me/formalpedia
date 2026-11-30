-- Prove2me | solution 1 for CombOpt.ChvatalRank.finite_chvatal_rank
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:00:52.730461+00:00
-- url     : https://prove2.me/submissions/7faf4132-07a7-4e6d-be0d-085da277ea73

import Mathlib
import Definitions.hex_ed.hex_e6.Def_CombOpt_ChvatalRank_IsRationalPolytope
import Definitions.hex_14.hex_54.Def_CombOpt_ChvatalRank_chvatalIter
import Definitions.hex_1f.hex_09.Def_CombOpt_ChvatalRank_integerHull
import Definitions.hex_01.hex_1d.Def_CombOpt_ChvatalRank_IsIntegralVector

open Matrix
namespace CombOpt.ChvatalRank

noncomputable def rmw_val {k : ℕ} (a : Fin k → ℤ) (x : Fin k → ℝ) : ℝ := ∑ j, (a j : ℝ) * x j

def rmw_comb {k : ℕ} (p : ℤ) (a : Fin k → ℤ) (q : ℤ) (c : Fin k → ℤ) : Fin k → ℤ :=
  fun j => p * a j + q * c j

lemma rmw_val_comb {k : ℕ} (p q : ℤ) (a c : Fin k → ℤ) (x : Fin k → ℝ) :
    rmw_val (rmw_comb p a q c) x = p * rmw_val a x + q * rmw_val c x := by
  unfold rmw_val rmw_comb
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma rmw_val_snoc {k : ℕ} (e : Fin (k+1) → ℤ) (μ : Fin k → ℝ) (s : ℝ) :
    rmw_val e (Fin.snoc μ s : Fin (k+1) → ℝ) =
      rmw_val (fun j => e j.castSucc) μ + e (Fin.last k) * s := by
  unfold rmw_val
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

@[simp] lemma rmw_val_zero {k : ℕ} (x : Fin k → ℝ) : rmw_val (0 : Fin k → ℤ) x = 0 := by
  simp [rmw_val]

lemma rmw_val_zero_dim (e : Fin 0 → ℤ) (μ : Fin 0 → ℝ) : rmw_val e μ = 0 := by
  simp [rmw_val]

lemma rmw_between {α β : Type} [Fintype α] [Fintype β] (D : β → ℝ) (U : α → ℝ)
    (h : ∀ i j, D j ≤ U i) : ∃ s, (∀ j, D j ≤ s) ∧ ∀ i, s ≤ U i := by
  by_cases hb : Nonempty β
  · refine ⟨Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hb) D,
      fun j => Finset.le_sup' D (Finset.mem_univ j), fun i => ?_⟩
    exact Finset.sup'_le _ _ (fun j _ => h i j)
  · by_cases ha : Nonempty α
    · exact ⟨Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ha) U, fun j => (hb ⟨j⟩).elim,
        fun i => Finset.inf'_le U (Finset.mem_univ i)⟩
    · exact ⟨0, fun j => (hb ⟨j⟩).elim, fun i => (ha ⟨i⟩).elim⟩

lemma rmw_step {n k : ℕ} {ι : Type} [Fintype ι] (a : ι → Fin n → ℤ) (e : ι → Fin (k+1) → ℤ)
    (b : ι → ℤ) :
    ∃ (κ : Type) (_ : Fintype κ) (a' : κ → Fin n → ℤ) (e' : κ → Fin k → ℤ) (b' : κ → ℤ),
      ∀ x μ, (∃ s : ℝ, ∀ i, rmw_val (a i) x + rmw_val (e i) (Fin.snoc μ s : Fin (k+1) → ℝ) ≤ b i)
        ↔ ∀ i, rmw_val (a' i) x + rmw_val (e' i) μ ≤ b' i := by
  classical
  let c : ι → ℤ := fun i => e i (Fin.last k)
  let g : ι → Fin k → ℤ := fun i j => e i j.castSucc
  refine ⟨{i // c i = 0} ⊕ ({i // 0 < c i} × {j // c j < 0}), inferInstance,
    fun r => Sum.elim (fun i => a i.1) (fun p => rmw_comb (-c p.2.1) (a p.1.1) (c p.1.1) (a p.2.1)) r,
    fun r => Sum.elim (fun i => g i.1) (fun p => rmw_comb (-c p.2.1) (g p.1.1) (c p.1.1) (g p.2.1)) r,
    fun r => Sum.elim (fun i => b i.1) (fun p => (-c p.2.1) * b p.1.1 + c p.1.1 * b p.2.1) r, ?_⟩
  intro x μ
  have key : ∀ i s, rmw_val (a i) x + rmw_val (e i) (Fin.snoc μ s : Fin (k+1) → ℝ) =
      (rmw_val (a i) x + rmw_val (g i) μ) + c i * s := by
    intro i s; rw [rmw_val_snoc]; ring
  simp only [key]
  have pair : ∀ (i j : ι), rmw_val (rmw_comb (-c j) (a i) (c i) (a j)) x +
      rmw_val (rmw_comb (-c j) (g i) (c i) (g j)) μ =
      -(c j : ℝ) * (rmw_val (a i) x + rmw_val (g i) μ) +
        (c i : ℝ) * (rmw_val (a j) x + rmw_val (g j) μ) := by
    intro i j; rw [rmw_val_comb, rmw_val_comb]; push_cast; ring
  constructor
  · rintro ⟨s, hs⟩ r
    rcases r with ⟨i, hi⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    · have h1 := hs i
      simp only [Sum.elim_inl]
      have : (c i : ℝ) = 0 := by exact_mod_cast hi
      rw [this] at h1; linarith
    · simp only [Sum.elim_inr]
      rw [pair]
      have h1 := hs i; have h2 := hs j
      have hi' : (0:ℝ) < c i := by exact_mod_cast hi
      have hj' : (c j : ℝ) < 0 := by exact_mod_cast hj
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ -c j),
        mul_le_mul_of_nonneg_left h2 hi'.le]
  · intro h
    let L : ι → ℝ := fun i => rmw_val (a i) x + rmw_val (g i) μ
    obtain ⟨s, hD, hU⟩ := rmw_between
      (fun j : {j // c j < 0} => (L j.1 - b j.1) / (-(c j.1 : ℝ)))
      (fun i : {i // 0 < c i} => (b i.1 - L i.1) / (c i.1 : ℝ)) (by
        rintro ⟨i, hi⟩ ⟨j, hj⟩
        have hp := h (Sum.inr (⟨i, hi⟩, ⟨j, hj⟩))
        simp only [Sum.elim_inr] at hp
        rw [pair] at hp
        push_cast at hp
        have hi' : (0:ℝ) < c i := by exact_mod_cast hi
        have hj' : (c j : ℝ) < 0 := by exact_mod_cast hj
        show (L j - b j) / (-(c j : ℝ)) ≤ (b i - L i) / (c i : ℝ)
        rw [div_le_div_iff₀ (by linarith) hi']
        simp only [L]
        nlinarith [hp])
    refine ⟨s, fun i => ?_⟩
    show L i + c i * s ≤ b i
    rcases lt_trichotomy (c i) 0 with hneg | hz | hpos
    · have h1 := hD ⟨i, hneg⟩
      have hj' : (c i : ℝ) < 0 := by exact_mod_cast hneg
      simp only at h1
      rw [div_le_iff₀ (by linarith)] at h1
      nlinarith
    · have hp := h (Sum.inl ⟨i, hz⟩)
      simp only [Sum.elim_inl] at hp
      have : (c i : ℝ) = 0 := by exact_mod_cast hz
      rw [this]; simp only [L]; linarith
    · have h1 := hU ⟨i, hpos⟩
      have hi' : (0:ℝ) < c i := by exact_mod_cast hpos
      simp only at h1
      rw [le_div_iff₀ hi'] at h1
      nlinarith

lemma rmw_elim (n : ℕ) : ∀ (k : ℕ) {ι : Type} [Fintype ι] (a : ι → Fin n → ℤ)
    (e : ι → Fin k → ℤ) (b : ι → ℤ),
    ∃ (κ : Type) (_ : Fintype κ) (a' : κ → Fin n → ℤ) (b' : κ → ℤ),
      ∀ x, (∃ μ : Fin k → ℝ, ∀ i, rmw_val (a i) x + rmw_val (e i) μ ≤ b i) ↔
        ∀ i, rmw_val (a' i) x ≤ b' i
  | 0, ι, _, a, e, b => ⟨ι, inferInstance, a, b, fun x =>
      ⟨fun ⟨μ, h⟩ i => by simpa [rmw_val_zero_dim] using h i,
       fun h => ⟨Fin.elim0, fun i => by simpa [rmw_val_zero_dim] using h i⟩⟩⟩
  | k+1, ι, _, a, e, b => by
    obtain ⟨κ, _, a1, e1, b1, h1⟩ := rmw_step a e b
    obtain ⟨κ', _, a2, b2, h2⟩ := rmw_elim n k a1 e1 b1
    refine ⟨κ', inferInstance, a2, b2, fun x => ?_⟩
    rw [← h2]
    constructor
    · rintro ⟨lam, hl⟩
      refine ⟨Fin.init lam, (h1 x _).1 ⟨lam (Fin.last k), ?_⟩⟩
      rw [Fin.snoc_init_self]
      exact hl
    · rintro ⟨μ, hμ⟩
      obtain ⟨s, hs⟩ := (h1 x μ).2 hμ
      exact ⟨Fin.snoc μ s, hs⟩

lemma rmw_hull_char {n k : ℕ} (v : Fin k → Fin n → ℝ) (x : Fin n → ℝ) :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ lam : Fin k → ℝ, (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧ ∀ i, x i = ∑ j, lam j * v j i := by
  classical
  constructor
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s, w, hw0, hw1, hx⟩ := hx
    rw [Finset.affineCombination_eq_linear_combination s v w hw1] at hx
    refine ⟨fun j => if j ∈ s then w j else 0, fun j => ?_, ?_, fun i => ?_⟩
    · by_cases hj : j ∈ s
      · simp [hj, hw0 j hj]
      · simp [hj]
    · rw [← hw1, Finset.sum_ite_mem, Finset.univ_inter]
    · rw [← hx, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨lam, h0, h1, hx⟩
    refine mem_convexHull_of_exists_fintype lam v h0 h1 (fun j => Set.mem_range_self j) ?_
    funext i
    rw [hx i, Finset.sum_apply]
    simp [smul_eq_mul]

theorem convexHull_integral_eq_halfspaces {n : ℕ} (Z : Set (Fin n → ℝ)) (hZ : Z.Finite)
    (hint : ∀ z ∈ Z, IsIntegralVector z) :
    ∃ (m : ℕ) (C : Fin m → Fin n → ℝ) (d : Fin m → ℝ), (∀ j, IsIntegralVector (C j)) ∧
      convexHull ℝ Z = {x | ∀ j, C j ⬝ᵥ x ≤ d j} := by
  classical
  obtain ⟨k, f, hf⟩ := hZ.fin_embedding
  have hmem : ∀ j, f j ∈ Z := fun j => hf ▸ Set.mem_range_self j
  have hzI : ∀ j i, ∃ q : ℤ, f j i = q := fun j i => hint _ (hmem j) i
  let z : Fin k → Fin n → ℤ := fun j i => Classical.choose (hzI j i)
  have hz : ∀ j i, f j i = z j i := fun j i => Classical.choose_spec (hzI j i)
  let sg : Bool → ℤ := fun t => if t then 1 else -1
  let a : Fin k ⊕ (Bool ⊕ (Fin n × Bool)) → Fin n → ℤ := fun r =>
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun p i' => if i' = p.1 then sg p.2 else 0)) r
  let e : Fin k ⊕ (Bool ⊕ (Fin n × Bool)) → Fin k → ℤ := fun r =>
    Sum.elim (fun j j' => if j' = j then -1 else 0)
      (Sum.elim (fun t _ => sg t) (fun p j => -(sg p.2 * z j p.1))) r
  let b : Fin k ⊕ (Bool ⊕ (Fin n × Bool)) → ℤ := fun r =>
    Sum.elim (fun _ => 0) (Sum.elim (fun t => sg t) (fun _ => 0)) r
  obtain ⟨κ, _, a', b', hsys⟩ := rmw_elim n k a e b
  have hchar : ∀ x, x ∈ convexHull ℝ Z ↔ ∀ i, rmw_val (a' i) x ≤ b' i := by
    intro x
    rw [← hsys, ← hf, rmw_hull_char]
    have v0 : ∀ (y : Fin n → ℝ), rmw_val (fun _ => (0:ℤ)) y = 0 := fun y => by simp [rmw_val]
    have v1 : ∀ (j : Fin k) (μ : Fin k → ℝ), rmw_val (fun j' => if j' = j then (-1:ℤ) else 0) μ
        = - μ j := fun j μ => by simp [rmw_val]
    have v2 : ∀ (t : Bool) (μ : Fin k → ℝ), rmw_val (fun _ => sg t) μ = sg t * ∑ j, μ j :=
      fun t μ => by simp [rmw_val, Finset.mul_sum]
    have v3 : ∀ (p : Fin n × Bool) (y : Fin n → ℝ),
        rmw_val (fun i' => if i' = p.1 then sg p.2 else 0) y = sg p.2 * y p.1 :=
      fun p y => by simp [rmw_val]
    have v4 : ∀ (p : Fin n × Bool) (μ : Fin k → ℝ),
        rmw_val (fun j => -(sg p.2 * z j p.1)) μ = -(sg p.2 * ∑ j, μ j * f j p.1) :=
      fun p μ => by
        simp only [rmw_val, hz]; push_cast
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_); ring
    constructor
    · rintro ⟨lam, h0, h1, hx⟩
      refine ⟨lam, fun r => ?_⟩
      rcases r with j | t | p
      · simp only [a, e, b, Sum.elim_inl, v0, rmw_val_zero, v1]; push_cast; linarith [h0 j]
      · simp only [a, e, b, Sum.elim_inr, Sum.elim_inl, v0, rmw_val_zero, v2, h1]; simp
      · simp only [a, e, b, Sum.elim_inr, v3, v4, ← hx]; simp
    · rintro ⟨lam, h⟩
      have hs : ∀ t, (sg t : ℝ) * ∑ j, lam j ≤ sg t := by
        intro t; have := h (Sum.inr (Sum.inl t))
        simpa [a, e, b, v0, rmw_val_zero, v2] using this
      have hc : ∀ (p : Fin n × Bool), (sg p.2 : ℝ) * x p.1 - sg p.2 * ∑ j, lam j * f j p.1 ≤ 0 := by
        intro p; have := h (Sum.inr (Sum.inr p))
        simp only [a, e, b, Sum.elim_inr, v3, v4] at this
        push_cast at this; linarith
      refine ⟨lam, fun j => ?_, ?_, fun i => ?_⟩
      · have := h (Sum.inl j)
        simp only [a, e, b, Sum.elim_inl, v0, rmw_val_zero, v1] at this; push_cast at this; linarith
      · have h1 := hs true; have h2 := hs false
        simp only [sg] at h1 h2; norm_num at h1 h2; linarith
      · have h1 := hc (i, true); have h2 := hc (i, false)
        simp only [sg] at h1 h2; norm_num at h1 h2; linarith
  let eq := Fintype.equivFin κ
  refine ⟨Fintype.card κ, fun r i => (a' (eq.symm r) i : ℝ), fun r => (b' (eq.symm r) : ℝ),
    fun r i => ⟨a' (eq.symm r) i, rfl⟩, ?_⟩
  ext x
  rw [hchar]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h r; exact h (eq.symm r)
  · intro h i
    have := h (eq i)
    simpa [eq, dotProduct, rmw_val] using this

section CRClosure
variable {n : ℕ}

lemma cr_cont_dot (c : Fin n → ℝ) : Continuous (fun x : Fin n → ℝ => c ⬝ᵥ x) :=
  continuous_const.dotProduct continuous_id

lemma cr_cl_subset (S : Set (Fin n → ℝ)) : chvatalClosure S ⊆ S := fun _ hx => hx.1

lemma cr_cl_mono {S T : Set (Fin n → ℝ)} (h : S ⊆ T) : chvatalClosure S ⊆ chvatalClosure T := by
  intro x hx
  refine ⟨h hx.1, fun c t hct => hx.2 c t ?_⟩
  obtain ⟨hc, d, hd, rfl⟩ := hct
  exact ⟨hc, d, fun y hy => hd y (h hy), rfl⟩

lemma cr_iter_succ (S : Set (Fin n → ℝ)) (k : ℕ) :
    chvatalIter S (k + 1) = chvatalClosure (chvatalIter S k) := rfl

lemma cr_iter_add (S : Set (Fin n → ℝ)) (a b : ℕ) :
    chvatalIter (chvatalIter S a) b = chvatalIter S (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [cr_iter_succ, ih]; rfl

lemma cr_iter_antitone (S : Set (Fin n → ℝ)) {a b : ℕ} (h : a ≤ b) :
    chvatalIter S b ⊆ chvatalIter S a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction c with
  | zero => exact le_rfl
  | succ c ih => exact (cr_cl_subset _).trans ih

lemma cr_iter_subset (S : Set (Fin n → ℝ)) (k : ℕ) : chvatalIter S k ⊆ S :=
  cr_iter_antitone S (Nat.zero_le k)

lemma cr_iter_mono {S T : Set (Fin n → ℝ)} (h : S ⊆ T) (k : ℕ) :
    chvatalIter S k ⊆ chvatalIter T k := by
  induction k with
  | zero => exact h
  | succ k ih => exact cr_cl_mono ih

lemma cr_isClosed_cuts (S : Set (Fin n → ℝ)) :
    IsClosed {x : Fin n → ℝ | ∀ (c : Fin n → ℝ) (t : ℝ), IsGomoryChvatalCut S c t → c ⬝ᵥ x ≤ t} := by
  have : {x : Fin n → ℝ | ∀ (c : Fin n → ℝ) (t : ℝ), IsGomoryChvatalCut S c t → c ⬝ᵥ x ≤ t} =
      ⋂ c, ⋂ t, ⋂ (_ : IsGomoryChvatalCut S c t), {x : Fin n → ℝ | c ⬝ᵥ x ≤ t} := by
    ext x; simp
  rw [this]
  exact isClosed_iInter fun c => isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le (cr_cont_dot c) continuous_const

lemma cr_cl_compact {S : Set (Fin n → ℝ)} (hS : IsCompact S) : IsCompact (chvatalClosure S) :=
  hS.inter_right (cr_isClosed_cuts S)

lemma cr_iter_compact {S : Set (Fin n → ℝ)} (hS : IsCompact S) (k : ℕ) :
    IsCompact (chvatalIter S k) := by
  induction k with
  | zero => exact hS
  | succ k ih => exact cr_cl_compact ih

lemma cr_cl_convex {S : Set (Fin n → ℝ)} (hS : Convex ℝ S) : Convex ℝ (chvatalClosure S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hS hx.1 hy.1 ha hb hab, fun c t hct => ?_⟩
  have h1 := hx.2 c t hct
  have h2 := hy.2 c t hct
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  have h4 := mul_le_mul_of_nonneg_left h2 hb
  have h5 : a * t + b * t = t := by rw [← add_mul, hab, one_mul]
  linarith

lemma cr_iter_convex {S : Set (Fin n → ℝ)} (hS : Convex ℝ S) (k : ℕ) :
    Convex ℝ (chvatalIter S k) := by
  induction k with
  | zero => exact hS
  | succ k ih => exact cr_cl_convex ih

lemma cr_int_mem_cl {S : Set (Fin n → ℝ)} {z : Fin n → ℝ} (hz : z ∈ S) (hzi : IsIntegralVector z) :
    z ∈ chvatalClosure S := by
  refine ⟨hz, fun c t hct => ?_⟩
  obtain ⟨hc, d, hd, ht⟩ := hct
  have h1 := hd z hz
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c ⬝ᵥ z = k := by
    choose f hf using hc
    choose g hg using hzi
    refine ⟨∑ i, f i * g i, ?_⟩
    simp [dotProduct, hf, hg]
  rw [ht, hk]
  rw [hk] at h1
  exact_mod_cast Int.le_floor.mpr h1

lemma cr_int_mem_iter {S : Set (Fin n → ℝ)} {z : Fin n → ℝ} (hz : z ∈ S) (hzi : IsIntegralVector z)
    (k : ℕ) : z ∈ chvatalIter S k := by
  induction k with
  | zero => exact hz
  | succ k ih => exact cr_int_mem_cl ih hzi

lemma cr_integerHull_subset {S : Set (Fin n → ℝ)} (hS : Convex ℝ S) (k : ℕ) :
    integerHull S ⊆ chvatalIter S k :=
  convexHull_min (fun _ hz => cr_int_mem_iter hz.1 hz.2 k) (cr_iter_convex hS k)

lemma cr_rotation {S : Set (Fin n → ℝ)} (hS : IsCompact S) {w : Fin n → ℝ}
    (hw : IsIntegralVector w) {l : ℤ} (hSl : ∀ x ∈ S, w ⬝ᵥ x ≤ l) :
    chvatalClosure S ∩ {x | w ⬝ᵥ x = l} ⊆ chvatalClosure (S ∩ {x | w ⬝ᵥ x = l}) := by
  rintro x ⟨hxS, hxl⟩
  refine ⟨⟨hxS.1, hxl⟩, ?_⟩
  rintro c t ⟨hc, d, hd, rfl⟩
  set d'' : ℝ := (d + ⌊d⌋ + 1) / 2 with hd''
  have hfl1 := Int.floor_le d
  have hfl2 := Int.lt_floor_add_one d
  have hfl : ⌊d''⌋ = ⌊d⌋ := by
    rw [Int.floor_eq_iff]; constructor <;> linarith
  have hdd : d < d'' := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ, ∀ y ∈ S, c ⬝ᵥ y + lam * (w ⬝ᵥ y) ≤ d'' + lam * l := by
    set K := S ∩ {y | d'' ≤ c ⬝ᵥ y} with hKdef
    have hK : IsCompact K := hS.inter_right (isClosed_le continuous_const (cr_cont_dot c))
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨0, fun y hy => ?_⟩
      have hyK : y ∉ K := by rw [hKe]; exact fun h => h
      have : ¬ d'' ≤ c ⬝ᵥ y := fun h => hyK ⟨hy, h⟩
      push_cast; linarith
    · obtain ⟨y0, hy0K, hy0min⟩ := hK.exists_isMinOn hKne
        (f := fun y => (l : ℝ) - w ⬝ᵥ y) (continuous_const.sub (cr_cont_dot w)).continuousOn
      obtain ⟨y1, hy1K, hy1max⟩ := hK.exists_isMaxOn hKne (cr_cont_dot c).continuousOn
      have hμ : 0 < (l : ℝ) - w ⬝ᵥ y0 := by
        have h1 := hSl y0 hy0K.1
        rcases lt_or_eq_of_le h1 with h | h
        · linarith
        · exfalso
          have h3 := hd y0 ⟨hy0K.1, h⟩
          have h4 := hy0K.2
          simp only [Set.mem_ofPred_eq] at h4
          linarith
      obtain ⟨lam, hlam⟩ := exists_nat_ge ((c ⬝ᵥ y1 - d'') / ((l : ℝ) - w ⬝ᵥ y0))
      refine ⟨lam, fun y hy => ?_⟩
      by_cases hyK : d'' ≤ c ⬝ᵥ y
      · have h1 : (l : ℝ) - w ⬝ᵥ y0 ≤ l - w ⬝ᵥ y := hy0min ⟨hy, hyK⟩
        have h2 : c ⬝ᵥ y ≤ c ⬝ᵥ y1 := hy1max ⟨hy, hyK⟩
        have h3 : c ⬝ᵥ y1 - d'' ≤ lam * ((l : ℝ) - w ⬝ᵥ y0) := by rwa [div_le_iff₀ hμ] at hlam
        have h4 : (lam : ℝ) * ((l : ℝ) - w ⬝ᵥ y0) ≤ lam * (l - w ⬝ᵥ y) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        nlinarith
      · push Not at hyK
        have h5 := hSl y hy
        have : (0 : ℝ) ≤ lam * (l - w ⬝ᵥ y) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        nlinarith
  have hcast : (lam : ℝ) * (l : ℝ) = ((lam * l : ℤ) : ℝ) := by push_cast; ring
  have hcut : IsGomoryChvatalCut S (c + (lam : ℝ) • w) ((⌊d''⌋ + lam * l : ℤ) : ℝ) := by
    refine ⟨?_, d'' + lam * l, fun y hy => ?_, ?_⟩
    · intro i
      obtain ⟨a, ha⟩ := hc i
      obtain ⟨b, hb⟩ := hw i
      exact ⟨a + lam * b, by simp [ha, hb]⟩
    · rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; exact hlam y hy
    · rw [hcast, Int.floor_add_intCast]
  have := hxS.2 _ _ hcut
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at this
  simp only [Set.mem_ofPred_eq] at hxl
  rw [hxl, hfl] at this
  push_cast at this
  linarith

lemma cr_rotation_iter {S : Set (Fin n → ℝ)} (hS : IsCompact S) {w : Fin n → ℝ}
    (hw : IsIntegralVector w) {l : ℤ} (hSl : ∀ x ∈ S, w ⬝ᵥ x ≤ l) (a : ℕ) :
    chvatalIter S a ∩ {x | w ⬝ᵥ x = l} ⊆ chvatalIter (S ∩ {x | w ⬝ᵥ x = l}) a := by
  induction a with
  | zero => exact le_rfl
  | succ a ih =>
    rintro x ⟨hx, hxl⟩
    have hSal : ∀ y ∈ chvatalIter S a, w ⬝ᵥ y ≤ l := fun y hy => hSl y (cr_iter_subset S a hy)
    have h1 := cr_rotation (cr_iter_compact hS a) hw hSal ⟨hx, hxl⟩
    have h2 : chvatalIter S a ∩ {x | w ⬝ᵥ x = l} ⊆ chvatalIter (S ∩ {x | w ⬝ᵥ x = l}) a := ih
    exact cr_cl_mono h2 h1

lemma cr_descent_step {S : Set (Fin n → ℝ)} (hS : IsCompact S) {w : Fin n → ℝ}
    (hw : IsIntegralVector w) {l : ℤ} (hSl : ∀ x ∈ S, w ⬝ᵥ x ≤ l) {a : ℕ}
    (ha : chvatalIter (S ∩ {x | w ⬝ᵥ x = l}) a = ∅) :
    ∀ x ∈ chvatalIter S (a + 1), w ⬝ᵥ x ≤ (l : ℝ) - 1 := by
  have hT : ∀ x ∈ chvatalIter S a, w ⬝ᵥ x < l := by
    intro x hx
    rcases lt_or_eq_of_le (hSl x (cr_iter_subset S a hx)) with h | h
    · exact h
    · have := cr_rotation_iter hS hw hSl a ⟨hx, h⟩
      rw [ha] at this
      exact this.elim
  obtain ⟨d, hdl, hd⟩ : ∃ d : ℝ, d < l ∧ ∀ x ∈ chvatalIter S a, w ⬝ᵥ x ≤ d := by
    rcases (chvatalIter S a).eq_empty_or_nonempty with he | hne
    · exact ⟨l - 1, by linarith, by simp [he]⟩
    · obtain ⟨y, hy, hymax⟩ := (cr_iter_compact hS a).exists_isMaxOn hne (cr_cont_dot w).continuousOn
      exact ⟨w ⬝ᵥ y, hT y hy, fun x hx => hymax hx⟩
  intro x hx
  have hx' : x ∈ chvatalClosure (chvatalIter S a) := hx
  have h1 := hx'.2 w (⌊d⌋ : ℤ) ⟨hw, d, hd, rfl⟩
  have h2 : ⌊d⌋ < l := Int.floor_lt.mpr hdl
  have h3 : ⌊d⌋ ≤ l - 1 := by omega
  have h4 : ((⌊d⌋ : ℤ) : ℝ) ≤ ((l - 1 : ℤ) : ℝ) := by exact_mod_cast h3
  push_cast at h4
  linarith

lemma cr_descent {S : Set (Fin n → ℝ)} (hS : IsCompact S) {w : Fin n → ℝ}
    (hw : IsIntegralVector w) {l0 l1 : ℤ} (hS0 : ∀ x ∈ S, w ⬝ᵥ x ≤ l0)
    (H : ∀ (T : Set (Fin n → ℝ)) (l : ℤ), l1 < l → T ⊆ S → IsCompact T →
      (∀ x ∈ T, w ⬝ᵥ x = l) → ∃ a, chvatalIter T a = ∅) :
    ∃ k, ∀ x ∈ chvatalIter S k, w ⬝ᵥ x ≤ l1 := by
  have key : ∀ m : ℕ, ∃ k, ∀ x ∈ chvatalIter S k, w ⬝ᵥ x ≤ ((max (l0 - m) l1 : ℤ) : ℝ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, fun x hx => (hS0 x hx).trans ?_⟩
      exact_mod_cast (show l0 ≤ max (l0 - ((0 : ℕ) : ℤ)) l1 by simp)
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      by_cases hle : l0 - m ≤ l1
      · refine ⟨k, fun x hx => (hk x hx).trans ?_⟩
        exact_mod_cast (show max (l0 - (m : ℤ)) l1 ≤ max (l0 - ((m + 1 : ℕ) : ℤ)) l1 by
          rw [max_eq_right hle]; exact le_max_right _ _)
      · push Not at hle
        set l : ℤ := l0 - m with hl
        have hmax1 : max (l0 - (m : ℤ)) l1 = l := max_eq_left hle.le
        have hmax2 : max (l0 - ((m + 1 : ℕ) : ℤ)) l1 = l - 1 := by
          push_cast; rw [max_eq_left (by omega)]; ring
        set Sk := chvatalIter S k with hSk
        have hSkc : IsCompact Sk := cr_iter_compact hS k
        have hSkl : ∀ x ∈ Sk, w ⬝ᵥ x ≤ l := fun x hx => by
          have := hk x hx; rwa [hmax1] at this
        obtain ⟨a, ha⟩ := H (Sk ∩ {x | w ⬝ᵥ x = l}) l hle
          (fun x hx => cr_iter_subset S k hx.1)
          (hSkc.inter_right (isClosed_eq (cr_cont_dot w) continuous_const))
          (fun x hx => hx.2)
        have hstep := cr_descent_step hSkc hw hSkl ha
        refine ⟨k + (a + 1), fun x hx => ?_⟩
        rw [← cr_iter_add] at hx
        have := hstep x hx
        rw [hmax2]; push_cast; linarith
  obtain ⟨k, hk⟩ := key (l0 - l1).toNat
  refine ⟨k, fun x hx => (hk x hx).trans ?_⟩
  have : max (l0 - (((l0 - l1).toNat : ℕ) : ℤ)) l1 = l1 := by
    apply max_eq_right; omega
  rw [this]

noncomputable def crCoords (S : Set (Fin n → ℝ)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i => ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i)

lemma cr_mem_crCoords {S : Set (Fin n → ℝ)} {i : Fin n} :
    i ∈ crCoords S ↔ ∃ x ∈ S, ∃ y ∈ S, x i ≠ y i := by
  classical
  unfold crCoords
  simp

lemma cr_single_dot (i : Fin n) (x : Fin n → ℝ) : (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ x = x i := by
  simp [single_dotProduct]

lemma cr_single_integral (i : Fin n) : IsIntegralVector (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
  intro j
  by_cases h : j = i
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [h]⟩

lemma cr_lemmaE : ∀ (N : ℕ) (S : Set (Fin n → ℝ)), (crCoords S).card ≤ N → IsCompact S →
    (∀ x ∈ S, ¬ IsIntegralVector x) → ∃ a, chvatalIter S a = ∅ := by
  intro N
  induction N with
  | zero =>
    intro S hN hS hno
    rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
    · exact ⟨0, he⟩
    · have hcard : crCoords S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hN)
      have hsub : ∀ x ∈ S, x = v := by
        intro x hx
        funext i
        by_contra hne
        have : i ∈ crCoords S := cr_mem_crCoords.mpr ⟨x, hx, v, hv, hne⟩
        rw [hcard] at this
        exact absurd this (Finset.notMem_empty i)
      have hv' := hno v hv
      simp only [IsIntegralVector, not_forall] at hv'
      obtain ⟨i, hi⟩ := hv'
      refine ⟨1, ?_⟩
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx' : x ∈ chvatalClosure S := hx
      have hxv := hsub x hx'.1
      subst hxv
      have h1 := hx'.2 (Pi.single i 1) (⌊x i⌋ : ℤ)
        ⟨cr_single_integral i, x i, fun y hy => by rw [hsub y hy, cr_single_dot], rfl⟩
      rw [cr_single_dot] at h1
      exact hi ⟨⌊x i⌋, le_antisymm h1 (Int.floor_le _)⟩
  | succ N ih =>
    intro S hN hS hno
    by_cases h0 : (crCoords S).card ≤ N
    · exact ih S h0 hS hno
    · have hpos : 0 < (crCoords S).card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      rcases S.eq_empty_or_nonempty with he | hne
      · exact ⟨0, he⟩
      have hcont : Continuous (fun x : Fin n → ℝ => x i) := continuous_apply i
      obtain ⟨xu, hxu, hmax⟩ := hS.exists_isMaxOn hne hcont.continuousOn
      obtain ⟨xl, hxl, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
      obtain ⟨k, hk⟩ := cr_descent hS (cr_single_integral i) (l0 := ⌈xu i⌉) (l1 := ⌈xl i⌉ - 1)
        (fun x hx => by
          rw [cr_single_dot]; exact (show x i ≤ xu i from hmax hx).trans (Int.le_ceil _))
        (by
          intro T l _ hTS hT hTl
          apply ih T _ hT (fun x hx => hno x (hTS hx))
          have hsub : crCoords T ⊆ (crCoords S).erase i := by
            intro j hj
            obtain ⟨x, hx, y, hy, hxy⟩ := cr_mem_crCoords.mp hj
            refine Finset.mem_erase.mpr ⟨?_, cr_mem_crCoords.mpr ⟨x, hTS hx, y, hTS hy, hxy⟩⟩
            rintro rfl
            have h1 := hTl x hx
            have h2 := hTl y hy
            rw [cr_single_dot] at h1 h2
            exact hxy (h1.trans h2.symm)
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hi] at this
          omega)
      refine ⟨k, ?_⟩
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have h1 := hk x hx
      have h2 : xl i ≤ x i := hmin (cr_iter_subset S k hx)
      rw [cr_single_dot] at h1
      have h3 := Int.ceil_lt_add_one (xl i)
      push_cast at h1
      linarith

lemma cr_lemmaW {S : Set (Fin n → ℝ)} (hS : IsCompact S) {w : Fin n → ℝ} (hw : IsIntegralVector w)
    {t : ℝ} (hval : ∀ z ∈ S, IsIntegralVector z → w ⬝ᵥ z ≤ t) :
    ∃ k, ∀ x ∈ chvatalIter S k, w ⬝ᵥ x ≤ t := by
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun x hx => ?_⟩
    have : x ∈ S := hx
    rw [he] at this; exact this.elim
  obtain ⟨xu, hxu, hmax⟩ := hS.exists_isMaxOn hne (cr_cont_dot w).continuousOn
  obtain ⟨k, hk⟩ := cr_descent hS hw (l0 := ⌈w ⬝ᵥ xu⌉) (l1 := ⌊t⌋)
    (fun x hx => (show w ⬝ᵥ x ≤ w ⬝ᵥ xu from hmax hx).trans (Int.le_ceil _))
    (by
      intro T l hl hTS hT hTl
      apply cr_lemmaE _ T le_rfl hT
      intro x hx hxi
      have h1 := hval x (hTS hx) hxi
      rw [hTl x hx] at h1
      have h2 : t < l := Int.floor_lt.mp hl
      linarith)
  exact ⟨k, fun x hx => (hk x hx).trans (Int.floor_le t)⟩

end CRClosure

theorem cr_finite_chvatal_rank {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsRationalPolytope P) :
    ∃ k : ℕ, chvatalIter P k = integerHull P := by
  obtain ⟨_, ⟨m, A, b, rfl⟩, lo, up, hlu⟩ := hP
  have hconv : Convex ℝ (RobustToDynamics.polyhedron A b) := by
    intro x hx y hy a c ha hc hac
    show A *ᵥ (a • x + c • y) ≤ b
    have hx' : A *ᵥ x ≤ b := hx
    have hy' : A *ᵥ y ≤ b := hy
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    intro i
    have h1 := hx' i
    have h2 := hy' i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_left h1 ha
    have h4 := mul_le_mul_of_nonneg_left h2 hc
    have h5 : a * b i + c * b i = b i := by rw [← add_mul, hac, one_mul]
    linarith
  have hclosed : IsClosed (RobustToDynamics.polyhedron A b) :=
    isClosed_le (continuous_const.matrix_mulVec continuous_id) continuous_const
  have hcomp : IsCompact (RobustToDynamics.polyhedron A b) :=
    (isCompact_Icc (a := lo) (b := up)).of_isClosed_subset hclosed (fun x hx => hlu x hx)
  set Z := {x | x ∈ RobustToDynamics.polyhedron A b ∧ IsIntegralVector x} with hZdef
  have hZfin : Z.Finite := by
    have hfin : (Set.pi Set.univ (fun i => Set.Icc ⌈lo i⌉ ⌊up i⌋)).Finite :=
      Set.Finite.pi (fun i => Set.finite_Icc _ _)
    refine (hfin.image (fun (f : Fin n → ℤ) (i : Fin n) => (f i : ℝ))).subset ?_
    rintro x ⟨hx, hxi⟩
    choose g hg using hxi
    refine ⟨g, fun i _ => ?_, funext fun i => (hg i).symm⟩
    have h1 := (hlu x hx).1 i
    have h2 := (hlu x hx).2 i
    rw [hg i] at h1 h2
    exact ⟨Int.ceil_le.mpr h1, Int.le_floor.mpr h2⟩
  obtain ⟨M, C, d, hC, hZeq⟩ := convexHull_integral_eq_halfspaces Z hZfin (fun z hz => hz.2)
  have hk : ∀ j, ∃ k, ∀ x ∈ chvatalIter (RobustToDynamics.polyhedron A b) k, C j ⬝ᵥ x ≤ d j :=
    fun j => cr_lemmaW hcomp (hC j) (fun z hz hzi => by
      have : z ∈ convexHull ℝ Z := subset_convexHull ℝ Z ⟨hz, hzi⟩
      rw [hZeq] at this
      exact this j)
  choose k hk using hk
  refine ⟨Finset.univ.sup k, ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    show x ∈ convexHull ℝ Z
    rw [hZeq]
    intro j
    exact hk j x (cr_iter_antitone _ (Finset.le_sup (Finset.mem_univ j)) hx)
  · exact cr_integerHull_subset hconv _

end CombOpt.ChvatalRank

open CombOpt.ChvatalRank in
theorem solution {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsRationalPolytope P) :
    ∃ k : ℕ, chvatalIter P k = integerHull P :=
  cr_finite_chvatal_rank hP
