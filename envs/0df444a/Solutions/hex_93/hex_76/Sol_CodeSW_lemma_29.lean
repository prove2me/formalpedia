-- Prove2me | solution 1 for CodeSW.lemma_29
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:03:40.565278+00:00
-- url     : https://prove2.me/submissions/fdd29862-d480-4790-bddc-7cb22d2a0fb2

import Definitions.hex_81.hex_bb.Def_CodeSW_fk
import Definitions.hex_f0.hex_7b.Def_CodeSW_metropolis

section
open Matrix

namespace CodeSW.Dev.L29

open CodeSW

lemma mem_kerA_iff {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (A : Finset (Fin c))
    (x : Fin n → ZMod 2) : x ∈ kerA h A ↔ A ⊆ satChecks h x := by
  unfold kerA satChecks
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx e he
    have := congrFun hx ⟨e, he⟩
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix] using this
  · intro hx
    funext e
    have := hx e.2
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix] using this

open Classical in
lemma card_kerA {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (A : Finset (Fin c)) :
    (Finset.univ.filter fun x => x ∈ kerA h A).card = 2 ^ kDim h A := by
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := kerA h A)
  rw [ZMod.card, Fintype.card_subtype] at h1
  exact h1

lemma kDim_dich {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (B : Finset (Fin c))
    (e : Fin c) :
    kDim h (insert e B) = kDim h B ∨ kDim h B = kDim h (insert e B) + 1 := by
  set K := kerA h B with hK
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj e) ∘ₗ (h.mulVecLin)
  have hL : kerA h (insert e B) = (LinearMap.ker (φ.domRestrict K)).map K.subtype := by
    ext x
    rw [mem_kerA_iff, Submodule.mem_map]
    constructor
    · intro hx
      have hxB : x ∈ K := (mem_kerA_iff h B x).2 (fun a ha => hx (Finset.mem_insert_of_mem ha))
      refine ⟨⟨x, hxB⟩, ?_, rfl⟩
      have := hx (Finset.mem_insert_self e B)
      simp only [satChecks, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simpa [φ] using this
    · rintro ⟨⟨y, hy⟩, hy2, rfl⟩
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · have : φ y = 0 := by simpa using hy2
        simp only [satChecks, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [φ] using this
      · exact ((mem_kerA_iff h B y).1 hy) ha
  have hdim : kDim h (insert e B) = Module.finrank (ZMod 2) (LinearMap.ker (φ.domRestrict K)) := by
    unfold kDim
    rw [hL]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective K.subtype K.subtype_injective _)).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict K)
  have hle : Module.finrank (ZMod 2) (LinearMap.range (φ.domRestrict K)) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range (φ.domRestrict K))
    simpa using this
  have hKd : Module.finrank (ZMod 2) K = kDim h B := rfl
  omega


open Classical in
def g {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (l : List (Fin c))
    (x : Fin n → ZMod 2) (B A : Finset (Fin c)) (e : Fin c) : ℝ :=
  if e ∈ l ∧ e ∈ satChecks h x then (if e ∈ A then p else 1 - p)
  else (if (e ∈ A ↔ e ∈ B) then 1 else 0)

def G {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (l : List (Fin c))
    (x : Fin n → ZMod 2) (B A : Finset (Fin c)) : ℝ :=
  ∏ e, g h p l x B A e

open Classical in
lemma G_nil {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ)
    (x : Fin n → ZMod 2) (B A : Finset (Fin c)) :
    G h p [] x B A = if B = A then 1 else 0 := by
  unfold G g
  by_cases hAB : B = A
  · subst hAB; simp
  · rw [if_neg hAB]
    obtain ⟨e, he⟩ : ∃ e, ¬ (e ∈ A ↔ e ∈ B) := by
      by_contra hcon
      push Not at hcon
      exact hAB (Finset.ext fun e => (hcon e).symm)
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp [he]

open Classical in
lemma G_cons_notsat {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (e : Fin c)
    (l : List (Fin c)) (x : Fin n → ZMod 2) (B A : Finset (Fin c))
    (hx : e ∉ satChecks h x) :
    G h p (e :: l) x B A = G h p l x B A := by
  unfold G
  refine Finset.prod_congr rfl fun e' _ => ?_
  unfold g
  by_cases he : e' = e
  · subst he; simp [hx]
  · simp [he]

open Classical in
lemma G_cons_sat {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (e : Fin c)
    (l : List (Fin c)) (x : Fin n → ZMod 2) (B A : Finset (Fin c))
    (hx : e ∈ satChecks h x) (hl : e ∉ l) :
    G h p (e :: l) x B A = p * G h p l x (insert e B) A + (1 - p) * G h p l x (B.erase e) A := by
  set R : ℝ := ∏ e' ∈ Finset.univ.erase e, g h p l x B A e' with hR
  have key : ∀ B' : Finset (Fin c), (∀ e' ≠ e, (e' ∈ B' ↔ e' ∈ B)) →
      G h p l x B' A = (if e ∈ A ↔ e ∈ B' then 1 else 0) * R := by
    intro B' hB'
    unfold G
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
    congr 1
    · simp [g, hl]
    · refine Finset.prod_congr rfl fun e' he' => ?_
      have hne : e' ≠ e := Finset.ne_of_mem_erase he'
      simp only [g]
      simp [hB' e' hne]
  have h1 := key (insert e B) (fun e' hne => by simp [hne])
  have h2 := key (B.erase e) (fun e' hne => by simp [hne])
  have h0 : G h p (e :: l) x B A = (if e ∈ A then p else 1 - p) * R := by
    unfold G
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e)]
    congr 1
    · simp [g, hx]
    · refine Finset.prod_congr rfl fun e' he' => ?_
      have hne : e' ≠ e := Finset.ne_of_mem_erase he'
      simp [g, hne]
  rw [h0, h1, h2]
  by_cases heA : e ∈ A <;> simp [heA]

open Classical in
lemma prod_entry {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) :
    ∀ (l : List (Fin c)), l.Nodup → ∀ (x y : Fin n → ZMod 2) (B A : Finset (Fin c)),
    ((l.map (resample h p)).prod) (x, B) (y, A) = if x = y then G h p l x B A else 0 := by
  intro l
  induction l with
  | nil =>
    intro _ x y B A
    simp only [List.map_nil, List.prod_nil, G_nil]
    rw [Matrix.one_apply]
    by_cases hxy : x = y <;> by_cases hBA : B = A <;> simp [hxy, hBA]
  | cons e l ih =>
    intro hnd x y B A
    have hel : e ∉ l := (List.nodup_cons.1 hnd).1
    have hl : l.Nodup := (List.nodup_cons.1 hnd).2
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hxy : x = y
    · subst hxy
      simp only [ih hl, if_true]
      have hT : ∀ (w1 : Fin n → ZMod 2) (w2 : Finset (Fin c)),
          resample h p e (x, B) (w1, w2) * (if w1 = x then G h p l w1 w2 A else 0) =
          if w1 = x then resample h p e (x, B) (x, w2) * G h p l x w2 A else 0 := by
        intro w1 w2
        by_cases hw : w1 = x
        · subst hw; simp
        · simp [hw]
      simp only [hT]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hsat : e ∈ satChecks h x
      · rw [G_cons_sat h p e l x B A hsat hel]
        have hne : insert e B ≠ B.erase e := by
          intro hh
          have : e ∈ insert e B := Finset.mem_insert_self e B
          rw [hh] at this
          simp at this
        have : ∀ w2 : Finset (Fin c), resample h p e (x, B) (x, w2) * G h p l x w2 A =
            (if w2 = insert e B then p * G h p l x (insert e B) A else 0) +
            (if w2 = B.erase e then (1 - p) * G h p l x (B.erase e) A else 0) := by
          intro w2
          simp only [resample, if_true, hsat]
          by_cases h1 : w2 = insert e B
          · subst h1; simp [hne]
          · by_cases h2 : w2 = B.erase e
            · subst h2; simp [hne.symm]
            · simp [h1, h2]
        simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · rw [G_cons_notsat h p e l x B A hsat]
        have : ∀ w2 : Finset (Fin c), resample h p e (x, B) (x, w2) * G h p l x w2 A =
            if w2 = B then G h p l x B A else 0 := by
          intro w2
          simp only [resample, if_true, hsat]
          by_cases h1 : w2 = B
          · subst h1; simp
          · simp [h1]
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · rw [if_neg hxy]
      refine Finset.sum_eq_zero fun w1 _ => Finset.sum_eq_zero fun w2 _ => ?_
      rw [ih hl]
      by_cases hw : w1 = y
      · subst hw; simp [resample, hxy]
      · simp [hw]


open Classical in
lemma entry {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2))
    (T : Matrix ((Fin n → ZMod 2) × Finset (Fin c)) ((Fin n → ZMod 2) × Finset (Fin c)) ℝ)
    (hd : ∀ (u v : Fin n → ZMod 2) (a b : Finset (Fin c)), u ≠ v → T (u, a) (v, b) = 0)
    :
    liftM h * T * liftMStar = Matrix.of fun r s =>
      ∑ x : Fin n → ZMod 2, ((2 : ℝ) ^ kDim h r)⁻¹ * (if x ∈ kerA h r then 1 else 0) *
        T (x, r) (x, s) := by
  refine Matrix.ext fun r s => ?_
  rw [Matrix.of_apply]
  show (∑ v : (Fin n → ZMod 2) × Finset (Fin c),
    (∑ u : (Fin n → ZMod 2) × Finset (Fin c), liftM h r u * T u v) * liftMStar v s) = _
  rw [Fintype.sum_prod_type]
  have h1 : ∀ (v1 : Fin n → ZMod 2) (v2 : Finset (Fin c)),
      (∑ u : (Fin n → ZMod 2) × Finset (Fin c), liftM h r u * T u (v1, v2)) *
        (liftMStar : Matrix _ _ ℝ) (v1, v2) s =
      if v2 = s then (∑ u : (Fin n → ZMod 2) × Finset (Fin c), liftM h r u * T u (v1, s))
        else 0 := by
    intro v1 v2
    by_cases hv : v2 = s
    · subst hv; simp [liftMStar]
    · simp [liftMStar, hv]
  simp only [h1]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Fintype.sum_prod_type]
  have h2 : ∀ (v1 u1 : Fin n → ZMod 2) (u2 : Finset (Fin c)),
      liftM h r (u1, u2) * T (u1, u2) (v1, s) =
      if u2 = r then ((2 : ℝ) ^ kDim h r)⁻¹ * (if u1 ∈ kerA h r then 1 else 0) *
        T (u1, r) (v1, s) else 0 := by
    intro v1 u1 u2
    by_cases hu : u2 = r
    · subst hu; simp [liftM]
    · simp [liftM, hu]
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u1 _ => ?_
  rw [Finset.sum_eq_single u1]
  · intro v1 _ hv
    rw [hd u1 v1 r s (Ne.symm hv)]; simp
  · intro hu; exact absurd (Finset.mem_univ _) hu


open Classical in
lemma Gfull {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ)
    (x : Fin n → ZMod 2) (r s : Finset (Fin c)) (hr : r ⊆ satChecks h x) :
    G h p (List.finRange c) x r s =
      if s ⊆ satChecks h x then p ^ s.card * (1 - p) ^ ((satChecks h x).card - s.card) else 0 := by
  unfold G g
  simp only [List.mem_finRange, true_and]
  by_cases hs : s ⊆ satChecks h x
  · rw [if_pos hs]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e => e ∈ satChecks h x)]
    have h1 : ∏ e ∈ Finset.univ.filter (fun e => ¬ e ∈ satChecks h x),
        (if e ∈ satChecks h x then (if e ∈ s then p else 1 - p)
          else if (e ∈ s ↔ e ∈ r) then (1:ℝ) else 0) = 1 := by
      refine Finset.prod_eq_one fun e he => ?_
      have he' : e ∉ satChecks h x := (Finset.mem_filter.1 he).2
      have h2 : e ∉ s := fun hh => he' (hs hh)
      have h3 : e ∉ r := fun hh => he' (hr hh)
      simp [he', h2, h3]
    rw [h1, mul_one]
    have h4 : Finset.univ.filter (fun e => e ∈ satChecks h x) = satChecks h x := by
      ext e; simp
    rw [h4]
    rw [Finset.prod_congr rfl (g := fun e => if e ∈ s then p else 1 - p)
      (fun e he => by simp [he])]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hs]
    · rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hs,
        Finset.card_sdiff_of_subset hs]
  · rw [if_neg hs]
    obtain ⟨e, he1, he2⟩ : ∃ e ∈ s, e ∉ satChecks h x := by
      by_contra hcon
      push Not at hcon
      exact hs hcon
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    have : e ∉ r := fun hh => he2 (hr hh)
    simp [he1, he2, this]

lemma part1 {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) :
    swRC h p = liftM h * ((List.finRange c).map (resample h p)).prod * liftMStar := by
  have hd : ∀ (u v : Fin n → ZMod 2) (a b : Finset (Fin c)), u ≠ v →
      ((List.finRange c).map (resample h p)).prod (u, a) (v, b) = 0 := by
    intro u v a b huv
    rw [prod_entry h p _ (List.nodup_finRange c)]
    simp [huv]
  refine Eq.trans ?_ (entry h _ hd).symm
  refine Matrix.ext fun r s => ?_
  rw [Matrix.of_apply]
  unfold swRC
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [prod_entry h p _ (List.nodup_finRange c)]
  simp only [if_true]
  by_cases hr : x ∈ kerA h r
  · have hr' := (mem_kerA_iff h r x).1 hr
    rw [Gfull h p x r s hr']
    by_cases hs : s ⊆ satChecks h x
    · have hs' : x ∈ kerA h s := (mem_kerA_iff h s x).2 hs
      simp [hs, hs', hr, mul_comm]
    · have hs' : x ∉ kerA h s := fun hh => hs ((mem_kerA_iff h s x).1 hh)
      simp [hs, hs']
  · simp [hr]


open Classical in
lemma single_entry {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (e : Fin c)
    (r s : Finset (Fin c)) :
    (∑ x : Fin n → ZMod 2, ((2 : ℝ) ^ kDim h r)⁻¹ * (if x ∈ kerA h r then 1 else 0) *
        resample h p e (x, r) (x, s)) =
      if kDim h r = kDim h (insert e r) then
        p * (if s = insert e r then 1 else 0) + (1 - p) * (if s = r.erase e then 1 else 0)
      else
        (p / 2) * (if s = insert e r then 1 else 0) + (1 - p / 2) * (if s = r then 1 else 0) := by
  set K : ℝ := (2 : ℝ) ^ kDim h r with hK
  set Q : ℝ := (if s = insert e r then p else if s = r.erase e then 1 - p else 0) with hQ
  set R : ℝ := (if s = r then 1 else 0) with hR
  have hpt : ∀ x : Fin n → ZMod 2, K⁻¹ * (if x ∈ kerA h r then 1 else 0) *
        resample h p e (x, r) (x, s) =
      K⁻¹ * Q * (if x ∈ kerA h (insert e r) then 1 else 0) +
      K⁻¹ * R * ((if x ∈ kerA h r then 1 else 0) - (if x ∈ kerA h (insert e r) then 1 else 0)) := by
    intro x
    have hki : x ∈ kerA h (insert e r) ↔ x ∈ kerA h r ∧ e ∈ satChecks h x := by
      simp only [mem_kerA_iff, Finset.insert_subset_iff]
      tauto
    by_cases hx : x ∈ kerA h r <;> by_cases he : e ∈ satChecks h x
    · have : x ∈ kerA h (insert e r) := hki.2 ⟨hx, he⟩
      simp [resample, hx, he, this, hQ]
    · have : x ∉ kerA h (insert e r) := fun hh => he (hki.1 hh).2
      simp [resample, hx, he, this, hR]
    · have : x ∉ kerA h (insert e r) := fun hh => hx (hki.1 hh).1
      simp [resample, hx, he, this]
    · have : x ∉ kerA h (insert e r) := fun hh => hx (hki.1 hh).1
      simp [resample, hx, he, this]
  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_boole]
  rw [card_kerA, card_kerA]
  have hne : insert e r ≠ r.erase e := by
    intro hh
    have : e ∈ insert e r := Finset.mem_insert_self e r
    rw [hh] at this
    simp at this
  rcases kDim_dich h r e with hd | hd
  · rw [if_pos hd.symm]
    have hK2 : ((2 : ℝ) ^ kDim h (insert e r)) = K := by rw [hd]
    push_cast
    rw [hK2, ← hK]
    have hK0 : K ≠ 0 := by positivity
    by_cases h1 : s = insert e r
    · have : s ≠ r.erase e := fun hh => hne (h1.symm.trans hh)
      simp [hQ, h1, this, hne]
      field_simp
    · by_cases h2 : s = r.erase e
      · simp [hQ, h1, h2, hne.symm]
        field_simp
      · simp [hQ, h1, h2]
  · have her : e ∉ r := by
      intro he
      rw [Finset.insert_eq_of_mem he] at hd
      omega
    have hne2 : insert e r ≠ r := by
      intro hh
      apply her
      rw [← hh]; exact Finset.mem_insert_self e r
    rw [if_neg (by omega)]
    rw [Finset.erase_eq_of_notMem her] at hQ
    have hK2 : K = 2 * ((2 : ℝ) ^ kDim h (insert e r)) := by
      rw [hK, hd, pow_succ]; ring
    push_cast
    by_cases h1 : s = insert e r
    · have : s ≠ r := fun hh => hne2 (h1.symm.trans hh)
      simp [hQ, hR, h1, this, hne2]
      rw [hK2]; field_simp
    · by_cases h2 : s = r
      · simp [hQ, hR, h1, h2, hne2.symm]
        rw [hK2, hd, pow_succ]; field_simp; ring
      · simp [hQ, hR, h1, h2]


open Classical in
lemma part2 {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) :
    singleCheck h p = (1 / 2 : ℝ) • (1 : Matrix (Finset (Fin c)) (Finset (Fin c)) ℝ) +
      (1 / (2 * (c : ℝ))) • (liftM h * (∑ e : Fin c, resample h p e) * liftMStar) := by
  have hd : ∀ (u v : Fin n → ZMod 2) (a b : Finset (Fin c)), u ≠ v →
      (∑ e : Fin c, resample h p e) (u, a) (v, b) = 0 := by
    intro u v a b huv
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [resample, huv]
  rw [entry h _ hd]
  refine Matrix.ext fun r s => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul]
  have : ∀ x : Fin n → ZMod 2, ((2 : ℝ) ^ kDim h r)⁻¹ * (if x ∈ kerA h r then 1 else 0) *
      (∑ e : Fin c, resample h p e) (x, r) (x, s) =
      ∑ e : Fin c, ((2 : ℝ) ^ kDim h r)⁻¹ * (if x ∈ kerA h r then 1 else 0) *
        resample h p e (x, r) (x, s) := by
    intro x
    rw [Matrix.sum_apply, Finset.mul_sum]
  simp only [this]
  rw [Finset.sum_comm]
  simp only [single_entry]
  unfold singleCheck
  by_cases hrs : s = r
  · simp [hrs]
  · have : ¬ r = s := fun hh => hrs hh.symm
    simp [hrs, this]

end CodeSW.Dev.L29

namespace CodeSW

theorem chk_lemma_29 {c n : ℕ} (h : Matrix (Fin c) (Fin n) (ZMod 2)) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) :
    swRC h p = liftM h * ((List.finRange c).map (resample h p)).prod * liftMStar ∧
    singleCheck h p = (1 / 2 : ℝ) • (1 : Matrix (Finset (Fin c)) (Finset (Fin c)) ℝ) +
      (1 / (2 * (c : ℝ))) • (liftM h * (∑ e : Fin c, resample h p e) * liftMStar) :=
  ⟨Dev.L29.part1 h p, Dev.L29.part2 h p⟩

end CodeSW
end

theorem solution : type_of% @CodeSW.chk_lemma_29 := @CodeSW.chk_lemma_29
