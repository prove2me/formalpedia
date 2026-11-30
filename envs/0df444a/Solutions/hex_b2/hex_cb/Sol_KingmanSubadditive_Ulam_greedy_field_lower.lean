-- Prove2me | solution 1 for KingmanSubadditive.Ulam.greedy_field_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:10:06.944406+00:00
-- url     : https://prove2.me/submissions/6bcf5b5e-afda-42bc-ab38-b524a8ad67ad

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField
import Theorems.hex_db.hex_a2.Thm_KingmanSubadditive_Ulam_fieldExp_indep

open KingmanSubadditive.Ulam

namespace GFL

/-! ### Arithmetic of the scan index -/

/-- number of relative positions with coordinate sum `< t` -/
def T (t : ℕ) : ℕ := (t - 1) * (t - 2) / 2

lemma T_succ (t : ℕ) : T (t + 1) = T t + (t - 1) := by
  unfold T
  rcases t with _ | _ | s
  · simp
  · simp
  · have h1 : s + 1 + 1 + 1 - 1 = s + 2 := by omega
    have h2 : s + 1 + 1 + 1 - 2 = s + 1 := by omega
    have h3 : s + 1 + 1 - 1 = s + 1 := by omega
    have h4 : s + 1 + 1 - 2 = s := by omega
    rw [h1, h2, h3, h4]
    have : (s + 2) * (s + 1) = (s + 1) * s + (s + 1) * 2 := by ring
    rw [this, Nat.add_mul_div_right _ _ (by norm_num)]

lemma T_mono {a b : ℕ} (h : a ≤ b) : T a ≤ T b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [T_succ]; omega

lemma scanIndex_eq (d : ℕ × ℕ) : scanIndex d = T (d.1 + d.2) + (d.1 - 1) := rfl

lemma scan_lt_of_sum_lt {d d' : ℕ × ℕ} (h1 : 1 ≤ d.1) (h2 : 1 ≤ d.2)
    (hs : d.1 + d.2 < d'.1 + d'.2) : scanIndex d < scanIndex d' := by
  rw [scanIndex_eq, scanIndex_eq]
  have := T_succ (d.1 + d.2)
  have := T_mono (show d.1 + d.2 + 1 ≤ d'.1 + d'.2 by omega)
  omega

lemma mem_stepSet {B : ℕ} {d : ℕ × ℕ} :
    d ∈ stepSet B ↔ 1 ≤ d.1 ∧ 1 ≤ d.2 ∧ d.1 + d.2 ≤ B := by
  unfold stepSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

lemma scan_inj {B : ℕ} {d d' : ℕ × ℕ} (hd : d ∈ stepSet B) (hd' : d' ∈ stepSet B)
    (h : scanIndex d = scanIndex d') : d = d' := by
  rw [mem_stepSet] at hd hd'
  have hs : d.1 + d.2 = d'.1 + d'.2 := by
    rcases lt_trichotomy (d.1 + d.2) (d'.1 + d'.2) with h' | h' | h'
    · have := scan_lt_of_sum_lt hd.1 hd.2.1 h'; omega
    · exact h'
    · have := scan_lt_of_sum_lt hd'.1 hd'.2.1 h'; omega
  rw [scanIndex_eq, scanIndex_eq, hs] at h
  ext <;> omega

lemma scan_le_of_mem {B : ℕ} {d : ℕ × ℕ} (hd : d ∈ stepSet B) :
    scanIndex d < T (d.1 + d.2 + 1) := by
  rw [mem_stepSet] at hd
  rw [scanIndex_eq, T_succ]; omega

/-- the scanned set before `d` has exactly `scanIndex d` elements -/
lemma card_scanned {B : ℕ} {d : ℕ × ℕ} (hd : d ∈ stepSet B) :
    ((stepSet B).filter (fun d' => scanIndex d' < scanIndex d)).card = scanIndex d := by
  have himg : ((stepSet B).filter (fun d' => scanIndex d' < scanIndex d)).image scanIndex
      = Finset.range (scanIndex d) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨d', ⟨_, h⟩, rfl⟩; exact h
    · intro hn
      have hex : ∃ t, n < T (t + 1) := ⟨n + 2, by
        rw [T_succ]
        have := T_succ (n + 1); have := T_succ n; omega⟩
      let t0 := Nat.find hex
      have ht0 : n < T (t0 + 1) := Nat.find_spec hex
      have hT0 : T t0 ≤ n := by
        rcases Nat.eq_zero_or_pos t0 with h0 | h0
        · rw [h0]; simp [T]
        · have := Nat.find_min hex (show t0 - 1 < t0 by omega)
          rw [show t0 - 1 + 1 = t0 by omega] at this; omega
      have hst := T_succ t0
      have ht2 : 2 ≤ t0 := by
        by_contra hc
        interval_cases h : t0 <;> simp [T] at ht0
      have hle : t0 ≤ d.1 + d.2 := by
        by_contra hc
        have := T_mono (show d.1 + d.2 + 1 ≤ t0 by omega)
        have := scan_le_of_mem hd
        omega
      rw [mem_stepSet] at hd
      refine ⟨(n - T t0 + 1, t0 - (n - T t0 + 1)), ⟨?_, ?_⟩, ?_⟩
      · rw [mem_stepSet]; simp only; omega
      · rw [scanIndex_eq]; simp only
        rw [show n - T t0 + 1 + (t0 - (n - T t0 + 1)) = t0 by omega]; omega
      · rw [scanIndex_eq]; simp only
        rw [show n - T t0 + 1 + (t0 - (n - T t0 + 1)) = t0 by omega]; omega
  have hinj : Set.InjOn scanIndex
      (((stepSet B).filter (fun d' => scanIndex d' < scanIndex d) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    exact scan_inj ha.1 hb.1 hab
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

/-! ### The field -/

variable {W : ℕ}

noncomputable def ind (P : Prop) : ℝ := by classical exact if P then 1 else 0

lemma ind_pos {P : Prop} (h : P) : ind P = 1 := by unfold ind; simp [h]
lemma ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by unfold ind; simp [h]
lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by
  by_cases h : P
  · rw [ind_pos h]; norm_num
  · rw [ind_neg h]
lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind_pos, ind_neg, hP, hQ]

lemma fieldExp_prod (p : ℝ) (g : Fin W × Fin W → Bool → ℝ) :
    fieldExp W p (fun ω => ∏ c, g c (ω c)) = ∏ c, (p * g c true + (1 - p) * g c false) := by
  have : ∀ c : Fin W × Fin W, p * g c true + (1 - p) * g c false
      = ∑ b : Bool, (if b then p else 1 - p) * g c b := by
    intro c; simp
  simp_rw [this]
  rw [Fintype.prod_sum]
  unfold fieldExp fieldWeight
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma fieldExp_one (p : ℝ) : fieldExp W p (fun _ => 1) = 1 := by
  have := fieldExp_prod (W := W) p (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one] at this
  rw [this]; simp

lemma fieldExp_sum {ι : Type*} (p : ℝ) (s : Finset ι) (f : ι → GridConfig W → ℝ) :
    fieldExp W p (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, fieldExp W p (f i) := by
  unfold fieldExp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma fieldExp_const_mul (p a : ℝ) (f : GridConfig W → ℝ) :
    fieldExp W p (fun ω => a * f ω) = a * fieldExp W p f := by
  unfold fieldExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω _ => ?_); ring

lemma fieldWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : GridConfig W) :
    0 ≤ fieldWeight p ω := by
  unfold fieldWeight
  apply Finset.prod_nonneg
  intro c _
  split_ifs <;> linarith

lemma fieldExp_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f g : GridConfig W → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : fieldExp W p f ≤ fieldExp W p g := by
  unfold fieldExp
  exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (fieldWeight_nonneg hp0 hp1 ω))

/-! ### Grid cells in ℕ coordinates, the greedy step -/

def val (c : Fin W × Fin W) : ℕ × ℕ := ((c.1 : ℕ), (c.2 : ℕ))

lemma val_inj : Function.Injective (val (W := W)) := by
  intro a b h
  simp only [val, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

lemma exists_val {x : ℕ × ℕ} (h1 : x.1 < W) (h2 : x.2 < W) : ∃ c : Fin W × Fin W, val c = x :=
  ⟨(⟨x.1, h1⟩, ⟨x.2, h2⟩), rfl⟩

def occ (ω : GridConfig W) (x : ℕ × ℕ) : Prop := ∃ c, val c = x ∧ ω c = true

def StepIs (B : ℕ) (ω : GridConfig W) (z d : ℕ × ℕ) : Prop :=
  d ∈ stepSet B ∧ occ ω (z + d) ∧ ∀ d' ∈ stepSet B, scanIndex d' < scanIndex d → ¬ occ ω (z + d')

def Ev (B L : ℕ) (ω : GridConfig W) : ℕ × ℕ → ℕ → Prop
  | _, 0 => True
  | z, k + 1 => ∃ d ∈ stepSet B, StepIs B ω z d ∧ ((z + d).1 ≤ L ∧ (z + d).2 ≤ L) ∧ Ev B L ω (z + d) k

lemma step_unique {B : ℕ} {ω : GridConfig W} {z d d' : ℕ × ℕ} (h : StepIs B ω z d)
    (h' : StepIs B ω z d') : d = d' := by
  by_contra hne
  have hne' : scanIndex d ≠ scanIndex d' := fun e => hne (scan_inj h.1 h'.1 e)
  rcases lt_or_gt_of_ne hne' with hl | hl
  · exact h'.2.2 d h.1 hl h.2.1
  · exact h.2.2 d' h'.1 hl h'.2.1

/-- cardinality of the cells with values in a set of grid points -/
lemma card_cells (I : Finset (ℕ × ℕ)) (hI : ∀ x ∈ I, x.1 < W ∧ x.2 < W) :
    ((Finset.univ : Finset (Fin W × Fin W)).filter (fun c => val c ∈ I)).card = I.card := by
  have : ((Finset.univ : Finset (Fin W × Fin W)).filter (fun c => val c ∈ I)).image val = I := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact hc
    · intro hx
      obtain ⟨c, hc⟩ := exists_val (hI x hx).1 (hI x hx).2
      exact ⟨c, hc ▸ hx, hc⟩
  calc _ = (((Finset.univ : Finset (Fin W × Fin W)).filter (fun c => val c ∈ I)).image val).card :=
        (Finset.card_image_of_injective _ val_inj).symm
    _ = I.card := by rw [this]

lemma step_prob (B : ℕ) (p : ℝ) (z d : ℕ × ℕ) (hd : d ∈ stepSet B)
    (hz1 : z.1 + B ≤ W) (hz2 : z.2 + B ≤ W) :
    fieldExp W p (fun ω => ind (StepIs B ω z d)) = stepKernel p d := by
  classical
  have hgrid : ∀ d' ∈ stepSet B, (z + d').1 < W ∧ (z + d').2 < W := by
    intro d' hd'
    rw [mem_stepSet] at hd'
    simp only [Prod.fst_add, Prod.snd_add]; omega
  set S := (stepSet B).filter (fun d' => scanIndex d' < scanIndex d) with hS
  set I := S.image (fun d' => z + d') with hI
  have hIgrid : ∀ x ∈ I, x.1 < W ∧ x.2 < W := by
    intro x hx
    rw [hI, Finset.mem_image] at hx
    obtain ⟨d', hd', rfl⟩ := hx
    exact hgrid d' (Finset.mem_filter.1 hd').1
  have hzdI : z + d ∉ I := by
    rw [hI, Finset.mem_image]
    rintro ⟨d', hd', he⟩
    have : d' = d := add_left_cancel he
    rw [this] at hd'
    exact lt_irrefl _ (Finset.mem_filter.1 hd').2
  let g : Fin W × Fin W → Bool → ℝ := fun c b =>
    if val c = z + d then (if b then 1 else 0) else if val c ∈ I then (if b then 0 else 1) else 1
  have hpt : ∀ ω : GridConfig W, ind (StepIs B ω z d) = ∏ c, g c (ω c) := by
    intro ω
    by_cases h : StepIs B ω z d
    · rw [ind_pos h]
      symm
      apply Finset.prod_eq_one
      intro c _
      simp only [g]
      by_cases h1 : val c = z + d
      · obtain ⟨c', hc', hω⟩ := h.2.1
        have : c' = c := val_inj (hc'.trans h1.symm)
        subst this
        simp [h1, hω]
      · by_cases h3 : val c ∈ I
        · have hω : ω c = false := by
            by_contra hh
            rw [hI, Finset.mem_image] at h3
            obtain ⟨d', hd', he⟩ := h3
            rw [Finset.mem_filter] at hd'
            exact h.2.2 d' hd'.1 hd'.2 ⟨c, he.symm, by simpa using hh⟩
          simp [h1, h3, hω]
        · simp [h1, h3]
    · rw [ind_neg h]
      symm
      unfold StepIs at h
      push Not at h
      by_cases hocc : occ ω (z + d)
      · obtain ⟨d', hd', hlt, ⟨c, hc, hω⟩⟩ := h hd hocc
        apply Finset.prod_eq_zero (Finset.mem_univ c)
        have hne : val c ≠ z + d := by
          rw [hc]; intro he
          have : d' = d := add_left_cancel he
          rw [this] at hlt; exact lt_irrefl _ hlt
        have hmem : val c ∈ I := by
          rw [hI, Finset.mem_image]
          exact ⟨d', Finset.mem_filter.2 ⟨hd', hlt⟩, hc.symm⟩
        simp only [g, hne, hmem, hω, if_false, if_true]
      · obtain ⟨c, hc⟩ := exists_val (hgrid d hd).1 (hgrid d hd).2
        apply Finset.prod_eq_zero (Finset.mem_univ c)
        have hω : ω c = false := by
          by_contra hh
          exact hocc ⟨c, hc, by simpa using hh⟩
        simp only [g, hc, hω, if_true]
        rfl
  simp_rw [hpt]
  rw [fieldExp_prod]
  have hfac : ∀ c : Fin W × Fin W, p * g c true + (1 - p) * g c false
      = if val c = z + d then p else if val c ∈ I then 1 - p else 1 := by
    intro c
    simp only [g]
    by_cases h1 : val c = z + d <;> by_cases h2 : val c ∈ I <;> simp [h1, h2]
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.prod_const_one,
    mul_one, Finset.filter_filter]
  have hc1 : ((Finset.univ : Finset (Fin W × Fin W)).filter (fun c => val c = z + d)).card = 1 := by
    have := card_cells (W := W) {z + d} (by
      intro x hx; rw [Finset.mem_singleton] at hx; rw [hx]; exact hgrid d hd)
    simpa using this
  have hc2 : ((Finset.univ : Finset (Fin W × Fin W)).filter
      (fun c => ¬ val c = z + d ∧ val c ∈ I)).card = S.card := by
    have h1 : ((Finset.univ : Finset (Fin W × Fin W)).filter (fun c => ¬ val c = z + d ∧ val c ∈ I))
        = (Finset.univ : Finset (Fin W × Fin W)).filter (fun c => val c ∈ I) := by
      apply Finset.filter_congr
      intro c _
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨fun he => hzdI (he ▸ h), h⟩
    rw [h1, card_cells I hIgrid, hI, Finset.card_image_of_injective _ (add_right_injective z)]
  rw [hc1, hc2, hS, card_scanned hd, pow_one]
  rfl

/-! ### Dependence on regions -/

lemma occ_congr {ω ω' : GridConfig W} {x : ℕ × ℕ}
    (h : ∀ c : Fin W × Fin W, val c = x → ω c = ω' c) : occ ω x ↔ occ ω' x := by
  constructor
  · rintro ⟨c, hc, hω⟩; exact ⟨c, hc, (h c hc) ▸ hω⟩
  · rintro ⟨c, hc, hω⟩; exact ⟨c, hc, (h c hc).symm ▸ hω⟩

lemma stepIs_congr {B : ℕ} {ω ω' : GridConfig W} {z d : ℕ × ℕ}
    (h : ∀ c : Fin W × Fin W, (∃ d' ∈ stepSet B, scanIndex d' ≤ scanIndex d ∧ val c = z + d') →
      ω c = ω' c) (hd : d ∈ stepSet B) :
    StepIs B ω z d ↔ StepIs B ω' z d := by
  unfold StepIs
  have h0 : occ ω (z + d) ↔ occ ω' (z + d) :=
    occ_congr (fun c hc => h c ⟨d, hd, le_rfl, hc⟩)
  have h1 : ∀ d' ∈ stepSet B, scanIndex d' < scanIndex d → (occ ω (z + d') ↔ occ ω' (z + d')) :=
    fun d' hd' hlt => occ_congr (fun c hc => h c ⟨d', hd', hlt.le, hc⟩)
  constructor
  · rintro ⟨hm, ho, hr⟩
    exact ⟨hm, h0.1 ho, fun d' hd' hlt ho' => hr d' hd' hlt ((h1 d' hd' hlt).2 ho')⟩
  · rintro ⟨hm, ho, hr⟩
    exact ⟨hm, h0.2 ho, fun d' hd' hlt ho' => hr d' hd' hlt ((h1 d' hd' hlt).1 ho')⟩

lemma ev_congr (B L : ℕ) : ∀ (k : ℕ) (z : ℕ × ℕ) (ω ω' : GridConfig W),
    (∀ c : Fin W × Fin W, z.1 < (val c).1 ∧ z.2 < (val c).2 → ω c = ω' c) →
    (Ev B L ω z k ↔ Ev B L ω' z k) := by
  intro k
  induction k with
  | zero => intro z ω ω' _; simp [Ev]
  | succ k ih =>
    intro z ω ω' h
    simp only [Ev]
    apply exists_congr; intro d
    apply and_congr_right; intro hd
    have hd' := mem_stepSet.1 hd
    have hs : StepIs B ω z d ↔ StepIs B ω' z d := by
      apply stepIs_congr _ hd
      rintro c ⟨d', hd'', _, hc⟩
      apply h
      rw [hc, mem_stepSet] at *
      simp only [Prod.fst_add, Prod.snd_add]; omega
    have he : Ev B L ω (z + d) k ↔ Ev B L ω' (z + d) k := by
      apply ih
      intro c hc
      apply h
      simp only [Prod.fst_add, Prod.snd_add] at hc
      omega
    rw [hs, he]

/-! ### One-step recursion -/

lemma ind_exists_unique {ι : Type*} (s : Finset ι) (P : ι → Prop)
    (hu : ∀ i j, P i → P j → i = j) :
    ind (∃ i ∈ s, P i) = ∑ i ∈ s, ind (P i) := by
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨i0, hi0, hP⟩ := h
    rw [ind_pos ⟨i0, hi0, hP⟩, Finset.sum_eq_single i0]
    · exact (ind_pos hP).symm
    · intro j _ hj
      exact ind_neg (fun hPj => hj (hu j i0 hPj hP))
    · intro h'; exact absurd hi0 h'
  · rw [ind_neg h]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    exact ind_neg (fun hP => h ⟨i, hi, hP⟩)

lemma boxIndicator_eq (L : ℕ) (y : ℕ × ℕ) : boxIndicator L y = ind (y.1 ≤ L ∧ y.2 ≤ L) := by
  unfold boxIndicator
  by_cases h : y.1 ≤ L ∧ y.2 ≤ L
  · rw [if_pos h, ind_pos h]
  · rw [if_neg h, ind_neg h]

lemma ev_rec (B L : ℕ) (p : ℝ) (k : ℕ) (z : ℕ × ℕ) (hz1 : z.1 + B ≤ W) (hz2 : z.2 + B ≤ W) :
    fieldExp W p (fun ω => ind (Ev B L ω z (k + 1))) =
      ∑ d ∈ stepSet B, stepKernel p d * (boxIndicator L (z + d) *
        fieldExp W p (fun ω => ind (Ev B L ω (z + d) k))) := by
  have hpt : ∀ ω : GridConfig W, ind (Ev B L ω z (k + 1)) =
      ∑ d ∈ stepSet B, boxIndicator L (z + d) *
        (ind (StepIs B ω z d) * ind (Ev B L ω (z + d) k)) := by
    intro ω
    simp only [Ev]
    rw [ind_exists_unique]
    · refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [ind_and, ind_and, boxIndicator_eq]; ring
    · intro i j hi hj; exact step_unique hi.1 hj.1
  simp_rw [hpt]
  rw [fieldExp_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  rw [fieldExp_const_mul]
  have hd' := mem_stepSet.1 hd
  rw [fieldExp_indep W p
      ((Finset.univ : Finset (Fin W × Fin W)).filter
        (fun c => ∃ d' ∈ stepSet B, scanIndex d' ≤ scanIndex d ∧ val c = z + d'))
      ((Finset.univ : Finset (Fin W × Fin W)).filter
        (fun c => (z + d).1 < (val c).1 ∧ (z + d).2 < (val c).2))
      ?_ (fun ω => ind (StepIs B ω z d)) (fun ω => ind (Ev B L ω (z + d) k)) ?_ ?_]
  · rw [step_prob B p z d hd hz1 hz2]; ring
  · rw [Finset.disjoint_filter]
    rintro c _ ⟨d', hd'', hle, hc⟩ ⟨h1, h2⟩
    rw [hc] at h1 h2
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    have := scan_lt_of_sum_lt (d := d) (d' := d') hd'.1 hd'.2.1 (by omega)
    omega
  · intro ω ω' h
    have : StepIs B ω z d ↔ StepIs B ω' z d :=
      stepIs_congr (fun c hc => h c (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)) hd
    simp only [this]
  · intro ω ω' h
    have : Ev B L ω (z + d) k ↔ Ev B L ω' (z + d) k :=
      ev_congr B L k (z + d) ω ω' (fun c hc => h c (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩))
    simp only [this]

/-! ### Identification with the kernel operator -/

lemma kernelOp_apply (D : Finset (ℕ × ℕ)) (ρ : ℕ × ℕ → ℝ) (h : ℕ × ℕ → ℝ) (z : ℕ × ℕ) :
    kernelOp D ρ h z = ∑ d ∈ D, ρ d * h (z + d) := rfl

lemma iterate_box_zero (D : Finset (ℕ × ℕ)) (ρ : ℕ × ℕ → ℝ) (L : ℕ) :
    ∀ (k : ℕ) (y : ℕ × ℕ), ¬ (y.1 ≤ L ∧ y.2 ≤ L) → (kernelOp D ρ)^[k] (boxIndicator L) y = 0 := by
  intro k
  induction k with
  | zero => intro y hy; simp [boxIndicator, hy]
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply', kernelOp_apply]
    apply Finset.sum_eq_zero
    intro d _
    rw [ih (y + d) (by simp only [Prod.fst_add, Prod.snd_add]; omega), mul_zero]

lemma ev_prob (B L : ℕ) (p : ℝ) (hLB : L + B ≤ W) :
    ∀ (k : ℕ) (z : ℕ × ℕ), z.1 ≤ L → z.2 ≤ L →
      fieldExp W p (fun ω => ind (Ev B L ω z k)) =
        (kernelOp (stepSet B) (stepKernel p))^[k] (boxIndicator L) z := by
  intro k
  induction k with
  | zero =>
    intro z h1 h2
    simp only [Ev, ind_pos trivial, fieldExp_one, Function.iterate_zero, id_eq, boxIndicator,
      h1, h2, and_self, if_true]
  | succ k ih =>
    intro z h1 h2
    rw [ev_rec B L p k z (by omega) (by omega), Function.iterate_succ_apply', kernelOp_apply]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    by_cases hb : (z + d).1 ≤ L ∧ (z + d).2 ≤ L
    · rw [ih (z + d) hb.1 hb.2, boxIndicator_eq, ind_pos hb, one_mul]
    · rw [iterate_box_zero _ _ L k (z + d) hb, boxIndicator_eq, ind_neg hb]; ring

/-! ### The greedy path is a chain -/

lemma ev_chain (B L : ℕ) (ω : GridConfig W) : ∀ (k : ℕ) (z : ℕ × ℕ), Ev B L ω z k →
    ∃ T : Finset (Fin W × Fin W), T.card = k ∧ (∀ c ∈ T, ω c = true) ∧ IsCellChain T ∧
      ∀ c ∈ T, z.1 < (c.1 : ℕ) ∧ z.2 < (c.2 : ℕ) := by
  intro k
  induction k with
  | zero =>
    intro z _
    exact ⟨∅, by simp, by simp, by simp [IsCellChain], by simp⟩
  | succ k ih =>
    intro z hz
    obtain ⟨d, hd, hstep, _, hev⟩ := hz
    have hd' := mem_stepSet.1 hd
    obtain ⟨c0, hc0, hω0⟩ := hstep.2.1
    obtain ⟨T', hcard, hocc, hch, hne⟩ := ih (z + d) hev
    have hc01 : (c0.1 : ℕ) = z.1 + d.1 := by
      have := congrArg Prod.fst hc0; simpa [val] using this
    have hc02 : (c0.2 : ℕ) = z.2 + d.2 := by
      have := congrArg Prod.snd hc0; simpa [val] using this
    have hnot : c0 ∉ T' := by
      intro hm
      have := (hne c0 hm).1
      simp only [Prod.fst_add] at this
      omega
    refine ⟨insert c0 T', by rw [Finset.card_insert_of_notMem hnot, hcard], ?_, ?_, ?_⟩
    · intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact hω0
      · exact hocc c hc
    · intro a ha b hb hab
      have key : ∀ c ∈ T', c0.1 < c.1 ∧ c0.2 < c.2 := by
        intro c hc
        have := hne c hc
        simp only [Prod.fst_add, Prod.snd_add] at this
        constructor
        · rw [Fin.lt_def]; omega
        · rw [Fin.lt_def]; omega
      rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact Or.inl (key b hb')
      · rw [hb']; exact Or.inr (key a ha')
      · exact hch a ha' b hb' hab
    · intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · omega
      · have := hne c hc
        simp only [Prod.fst_add, Prod.snd_add] at this
        omega

lemma ev_le_lis (B L : ℕ) (ω : GridConfig W) (k : ℕ) (h : Ev B L ω (0, 0) k) :
    k ≤ fieldLIS ω := by
  obtain ⟨T, hcard, hocc, hch, _⟩ := ev_chain B L ω k (0, 0) h
  rw [← hcard]
  unfold fieldLIS
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hocc, hch⟩)

lemma sum_ind_le (B L K0 : ℕ) (ω : GridConfig W) :
    ∑ k ∈ Finset.Icc 1 K0, ind (Ev B L ω (0, 0) k) ≤ (fieldLIS ω : ℝ) := by
  classical
  have h1 : ∀ k ∈ Finset.Icc 1 K0, ind (Ev B L ω (0, 0) k) ≤ ind (k ∈ Finset.Icc 1 (fieldLIS ω)) := by
    intro k hk
    by_cases h : Ev B L ω (0, 0) k
    · rw [ind_pos h, ind_pos]
      rw [Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1, ev_le_lis B L ω k h⟩
    · rw [ind_neg h]; exact ind_nonneg _
  refine (Finset.sum_le_sum h1).trans ?_
  have h2 : ∀ k ∈ Finset.Icc 1 K0, ind (k ∈ Finset.Icc 1 (fieldLIS ω)) =
      if k ∈ Finset.Icc 1 (fieldLIS ω) then (1 : ℝ) else 0 := by
    intro k _
    by_cases h : k ∈ Finset.Icc 1 (fieldLIS ω)
    · rw [ind_pos h, if_pos h]
    · rw [ind_neg h, if_neg h]
  rw [Finset.sum_congr rfl h2, Finset.sum_boole]
  have : ((Finset.Icc 1 K0).filter (fun k => k ∈ Finset.Icc 1 (fieldLIS ω))).card ≤ fieldLIS ω := by
    calc _ ≤ (Finset.Icc 1 (fieldLIS ω)).card := by
          apply Finset.card_le_card
          intro k hk; exact (Finset.mem_filter.1 hk).2
      _ = fieldLIS ω := by simp
  exact_mod_cast this

end GFL

open GFL in
theorem solution (W B L K0 : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hLB : L + B ≤ W) :
    ∑ k ∈ Finset.Icc 1 K0, (kernelOp (stepSet B) (stepKernel p))^[k] (boxIndicator L) (0, 0) ≤
      fieldExp W p (fun ω => (fieldLIS ω : ℝ)) := by
  have h : ∀ k ∈ Finset.Icc 1 K0,
      (kernelOp (stepSet B) (stepKernel p))^[k] (boxIndicator L) (0, 0) =
        fieldExp W p (fun ω => ind (Ev B L ω (0, 0) k)) := by
    intro k _
    exact (ev_prob B L p hLB k (0, 0) (Nat.zero_le _) (Nat.zero_le _)).symm
  rw [Finset.sum_congr rfl h, ← fieldExp_sum]
  exact fieldExp_mono hp0 hp1 (fun ω => sum_ind_le B L K0 ω)
