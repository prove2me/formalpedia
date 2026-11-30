-- Prove2me | solution 1 for DetPermanentApprox.Main.claim_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:14:27.30067+00:00
-- url     : https://prove2.me/submissions/fa534e83-6e35-42aa-9f5b-ade72c2a205b

import Mathlib
import Definitions.hex_08.hex_b2.Def_DetPermanentApprox_Main_Matchings

open scoped BigOperators

namespace HL
open Classical
open DetPermanentApprox.Main EdmondsMatching65.Polyhedron

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

lemma mem_ends (e : Support A) (v : Vertex n) :
    v ∈ (supportGraph A).ends e ↔ v = Sum.inl e.val.1 ∨ v = Sum.inr e.val.2 := by
  simp [supportGraph]

/-- matchings inside the vertex set `X` -/
def Inside (X : Finset (Vertex n)) (M : Finset (Support A)) : Prop :=
  ∀ e ∈ M, ∀ v ∈ (supportGraph A).ends e, v ∈ X

noncomputable def g (X : Finset (Vertex n)) (M : Finset (Support A)) : ℝ :=
  if IsMatching (supportGraph A) M ∧ Inside A X M then ∏ e ∈ M, A e.val.1 e.val.2 else 0

/-- partition function of the subgraph induced by `X` -/
noncomputable def Zs (X : Finset (Vertex n)) : ℝ := ∑ M : Finset (Support A), g A X M

/-- `X` minus both ends of `e` -/
def XmE (X : Finset (Vertex n)) (e : Support A) : Finset (Vertex n) :=
  (X.erase (Sum.inl e.val.1)).erase (Sum.inr e.val.2)

lemma mem_XmE (X : Finset (Vertex n)) (e : Support A) (v : Vertex n) :
    v ∈ XmE A X e ↔ v ≠ Sum.inr e.val.2 ∧ v ≠ Sum.inl e.val.1 ∧ v ∈ X := by
  simp [XmE, Finset.mem_erase]

lemma g_nonneg (hA : ∀ i j, 0 ≤ A i j) (X : Finset (Vertex n)) (M : Finset (Support A)) :
    0 ≤ g A X M := by
  unfold g
  split_ifs
  · exact Finset.prod_nonneg fun e _ => hA _ _
  · exact le_refl _

lemma Zs_nonneg (hA : ∀ i j, 0 ≤ A i j) (X : Finset (Vertex n)) : 0 ≤ Zs A X :=
  Finset.sum_nonneg fun M _ => g_nonneg A hA X M

lemma insert_iff (X : Finset (Vertex n)) (e : Support A) (t : Finset (Support A))
    (he : e ∉ t) :
    (IsMatching (supportGraph A) (insert e t) ∧ Inside A X (insert e t)) ↔
      ((∀ v ∈ (supportGraph A).ends e, v ∈ X) ∧ IsMatching (supportGraph A) t ∧
        Inside A (XmE A X e) t) := by
  constructor
  · rintro ⟨hM, hI⟩
    refine ⟨hI e (Finset.mem_insert_self _ _), ?_, ?_⟩
    · intro x hx y hy hxy v hv
      exact hM x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy v hv
    · intro f hf v hv
      have hfe : f ≠ e := fun h => he (h ▸ hf)
      have hvX := hI f (Finset.mem_insert_of_mem hf) v hv
      rw [mem_XmE]
      refine ⟨?_, ?_, hvX⟩
      · rintro rfl
        exact hM e (Finset.mem_insert_self _ _) f (Finset.mem_insert_of_mem hf) hfe.symm _
          ((mem_ends A e _).2 (Or.inr rfl)) hv
      · rintro rfl
        exact hM e (Finset.mem_insert_self _ _) f (Finset.mem_insert_of_mem hf) hfe.symm _
          ((mem_ends A e _).2 (Or.inl rfl)) hv
  · rintro ⟨hE, hM, hI⟩
    have key : ∀ f ∈ t, ∀ v ∈ (supportGraph A).ends f, v ∉ (supportGraph A).ends e := by
      intro f hf v hv hve
      have := (mem_XmE A X e v).1 (hI f hf v hv)
      rcases (mem_ends A e v).1 hve with h | h
      · exact this.2.1 h
      · exact this.1 h
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy v hv
      rcases Finset.mem_insert.1 hx with hx' | hx'
      · rcases Finset.mem_insert.1 hy with hy' | hy'
        · exact absurd (hx'.trans hy'.symm) hxy
        · subst hx'
          exact fun h => key y hy' v h hv
      · rcases Finset.mem_insert.1 hy with hy' | hy'
        · subst hy'
          exact key x hx' v hv
        · exact hM x hx' y hy' hxy v hv
    · intro f hf v hv
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact hE v hv
      · exact ((mem_XmE A X e v).1 (hI f hf v hv)).2.2

lemma split_term (X : Finset (Vertex n)) (a : Vertex n) (M : Finset (Support A)) :
    g A X M = (if ∀ e ∈ M, a ∉ (supportGraph A).ends e then g A X M else 0) +
      ∑ e, (if e ∈ M ∧ a ∈ (supportGraph A).ends e then g A X M else 0) := by
  by_cases h0 : g A X M = 0
  · simp [h0]
  by_cases hc : ∀ e ∈ M, a ∉ (supportGraph A).ends e
  · rw [if_pos hc]
    have : ∀ e, (if e ∈ M ∧ a ∈ (supportGraph A).ends e then g A X M else 0) = 0 := by
      intro e
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hc e h1 h2
    simp [this]
  · rw [if_neg hc, zero_add]
    push Not at hc
    obtain ⟨e0, he0, ha0⟩ := hc
    have hM : IsMatching (supportGraph A) M := by
      unfold g at h0
      split_ifs at h0 with hh
      · exact hh.1
      · exact absurd rfl h0
    rw [Finset.sum_eq_single e0]
    · rw [if_pos ⟨he0, ha0⟩]
    · intro e _ hne
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hM e0 he0 e h1 (Ne.symm hne) a ha0 h2
    · intro h; exact absurd (Finset.mem_univ e0) h

lemma first_part (X : Finset (Vertex n)) (a : Vertex n) (M : Finset (Support A)) :
    (if ∀ e ∈ M, a ∉ (supportGraph A).ends e then g A X M else 0) = g A (X.erase a) M := by
  unfold g Inside
  by_cases hc : ∀ e ∈ M, a ∉ (supportGraph A).ends e
  · rw [if_pos hc]
    congr 1
    apply propext
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun e he v hv => Finset.mem_erase.2 ⟨?_, h2 e he v hv⟩⟩
      rintro rfl; exact hc e he hv
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun e he v hv => (Finset.mem_erase.1 (h2 e he v hv)).2⟩
  · rw [if_neg hc, if_neg]
    rintro ⟨_, h2⟩
    apply hc
    intro e he hv
    exact (Finset.mem_erase.1 (h2 e he a hv)).1 rfl

lemma third (X : Finset (Vertex n)) (e : Support A) :
    ∑ M : Finset (Support A), (if e ∈ M then g A X M else 0) =
      if (∀ v ∈ (supportGraph A).ends e, v ∈ X) then A e.val.1 e.val.2 * Zs A (XmE A X e)
      else 0 := by
  set s : Finset (Support A) := Finset.univ.erase e with hs
  have hu : (Finset.univ : Finset (Finset (Support A))) = (insert e s).powerset := by
    rw [hs, Finset.insert_erase (Finset.mem_univ e), Finset.powerset_univ]
  have hes : e ∉ s := by simp [hs]
  rw [hu, Finset.sum_powerset_insert hes]
  have h1 : ∑ t ∈ s.powerset, (if e ∈ t then g A X t else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [if_neg]
    intro h
    exact hes (Finset.mem_powerset.1 ht h)
  rw [h1, zero_add]
  have h2 : ∀ t ∈ s.powerset, (if e ∈ insert e t then g A X (insert e t) else 0) =
      (if (∀ v ∈ (supportGraph A).ends e, v ∈ X) then A e.val.1 e.val.2 * g A (XmE A X e) t
        else 0) := by
    intro t ht
    have het : e ∉ t := fun h => hes (Finset.mem_powerset.1 ht h)
    rw [if_pos (Finset.mem_insert_self _ _)]
    unfold g
    by_cases hE : ∀ v ∈ (supportGraph A).ends e, v ∈ X
    · rw [if_pos hE]
      by_cases hm : IsMatching (supportGraph A) t ∧ Inside A (XmE A X e) t
      · rw [if_pos ((insert_iff A X e t het).2 ⟨hE, hm⟩), if_pos hm, Finset.prod_insert het]
      · rw [if_neg hm, if_neg, mul_zero]
        intro h
        exact hm ((insert_iff A X e t het).1 h).2
    · rw [if_neg hE, if_neg]
      intro h
      exact hE ((insert_iff A X e t het).1 h).1
  rw [Finset.sum_congr rfl h2]
  by_cases hE : ∀ v ∈ (supportGraph A).ends e, v ∈ X
  · simp only [if_pos hE]
    rw [← Finset.mul_sum]
    congr 1
    unfold Zs
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    have het : e ∈ t := by
      by_contra h
      apply ht
      rw [Finset.mem_powerset]
      intro x hx
      rw [hs, Finset.mem_erase]
      exact ⟨fun h' => h (h' ▸ hx), Finset.mem_univ _⟩
    unfold g
    rw [if_neg]
    rintro ⟨_, hI⟩
    have := (mem_XmE A X e _).1 (hI e het _ ((mem_ends A e _).2 (Or.inl rfl)))
    exact this.2.1 rfl
  · simp only [if_neg hE, Finset.sum_const_zero]

/-- vertex recurrence -/
lemma rec (X : Finset (Vertex n)) (a : Vertex n) :
    Zs A X = Zs A (X.erase a) + ∑ e : Support A,
      (if a ∈ (supportGraph A).ends e ∧ (∀ v ∈ (supportGraph A).ends e, v ∈ X) then
        A e.val.1 e.val.2 * Zs A (XmE A X e) else 0) := by
  unfold Zs
  conv_lhs => rw [Finset.sum_congr rfl (fun M _ => split_term A X a M)]
  rw [Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl (fun M _ => first_part A X a M)
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases ha : a ∈ (supportGraph A).ends e
    · have : ∀ M : Finset (Support A), (if e ∈ M ∧ a ∈ (supportGraph A).ends e then g A X M
          else 0) = if e ∈ M then g A X M else 0 := by
        intro M; simp [ha]
      rw [Finset.sum_congr rfl (fun M _ => this M), third]
      simp only [ha, true_and]
      rfl
    · simp [ha]

noncomputable def D (X : Finset (Vertex n)) (a b : Vertex n) : ℝ :=
  Zs A X * Zs A ((X.erase a).erase b) - Zs A (X.erase a) * Zs A (X.erase b)

noncomputable def T (a : Vertex n) (Y : Finset (Vertex n)) (e : Support A) : ℝ :=
  if a ∈ (supportGraph A).ends e ∧ (∀ v ∈ (supportGraph A).ends e, v ∈ Y) then
    A e.val.1 e.val.2 * Zs A (XmE A Y e) else 0

lemma D_eq (X : Finset (Vertex n)) (a b : Vertex n) :
    D A X a b = ∑ e : Support A,
      (T A a X e * Zs A ((X.erase a).erase b) - Zs A (X.erase a) * T A a (X.erase b) e) := by
  unfold D
  have h1 := rec A X a
  have h2 := rec A (X.erase b) a
  rw [Finset.erase_right_comm] at h2
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  unfold T
  rw [h1, h2]
  ring

lemma card_erase_lt' (X : Finset (Vertex n)) (a : Vertex n) (ha : a ∈ X) :
    (X.erase a).card < X.card := Finset.card_erase_lt_of_mem ha

theorem key (hA : ∀ i j, 0 ≤ A i j) : ∀ (k : ℕ) (X : Finset (Vertex n)), X.card = k →
    ∀ a b : Vertex n, a ≠ b →
      (a.isLeft ≠ b.isLeft → 0 ≤ D A X a b) ∧ (a.isLeft = b.isLeft → D A X a b ≤ 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro X hX a b hab
  rw [D_eq]
  -- termwise analysis
  have term : ∀ e : Support A,
      (a.isLeft ≠ b.isLeft →
        0 ≤ T A a X e * Zs A ((X.erase a).erase b) - Zs A (X.erase a) * T A a (X.erase b) e) ∧
      (a.isLeft = b.isLeft →
        T A a X e * Zs A ((X.erase a).erase b) - Zs A (X.erase a) * T A a (X.erase b) e ≤ 0) := by
    intro e
    have hw : 0 ≤ A e.val.1 e.val.2 := hA _ _
    by_cases hae : a ∈ (supportGraph A).ends e
    swap
    · simp [T, hae]
    by_cases hEX : ∀ v ∈ (supportGraph A).ends e, v ∈ X
    swap
    · have h2 : ¬ ∀ v ∈ (supportGraph A).ends e, v ∈ X.erase b := by
        intro h; exact hEX fun v hv => (Finset.mem_erase.1 (h v hv)).2
      unfold T
      rw [if_neg (fun h => hEX h.2), if_neg (fun h => h2 h.2)]
      simp
    have haX : a ∈ X := hEX a hae
    have hcard : (X.erase a).card < k := hX ▸ Finset.card_erase_lt_of_mem haX
    -- the other endpoint c
    obtain ⟨c, hcside, hXmE, hXmEb, hcends, hcX⟩ : ∃ c : Vertex n, c.isLeft ≠ a.isLeft ∧
        XmE A X e = (X.erase a).erase c ∧
        XmE A (X.erase b) e = ((X.erase a).erase c).erase b ∧
        (∀ v, v ∈ (supportGraph A).ends e ↔ v = a ∨ v = c) ∧ c ∈ X := by
      rcases (mem_ends A e a).1 hae with rfl | rfl
      · refine ⟨Sum.inr e.val.2, by simp, ?_, ?_, ?_, hEX _ ((mem_ends A e _).2 (Or.inr rfl))⟩
        · rfl
        · ext v; simp [XmE, Finset.mem_erase]; tauto
        · intro v; exact mem_ends A e v
      · refine ⟨Sum.inl e.val.1, by simp, ?_, ?_, ?_, hEX _ ((mem_ends A e _).2 (Or.inl rfl))⟩
        · ext v; simp [XmE, Finset.mem_erase]; tauto
        · ext v; simp [XmE, Finset.mem_erase]; tauto
        · intro v; rw [mem_ends]; tauto
    have hTX : T A a X e = A e.val.1 e.val.2 * Zs A ((X.erase a).erase c) := by
      unfold T; rw [if_pos ⟨hae, hEX⟩, hXmE]
    by_cases hcb : c = b
    · subst hcb
      have hTb : T A a (X.erase c) e = 0 := by
        unfold T; rw [if_neg]
        rintro ⟨_, h⟩
        have := h c ((hcends c).2 (Or.inr rfl))
        simp at this
      rw [hTX, hTb]
      constructor
      · intro _
        have := Zs_nonneg A hA ((X.erase a).erase c)
        nlinarith [mul_nonneg hw (mul_nonneg this this)]
      · intro hs
        exfalso
        exact hcside hs.symm
    · have hTb : T A a (X.erase b) e = A e.val.1 e.val.2 * Zs A (((X.erase a).erase c).erase b) := by
        unfold T
        rw [if_pos, hXmEb]
        refine ⟨hae, fun v hv => ?_⟩
        rcases (hcends v).1 hv with rfl | rfl
        · exact Finset.mem_erase.2 ⟨fun h => hab h, haX⟩
        · exact Finset.mem_erase.2 ⟨hcb, hcX⟩
      have hDY := ih _ hcard (X.erase a) rfl c b hcb
      have hexpr : T A a X e * Zs A ((X.erase a).erase b) - Zs A (X.erase a) * T A a (X.erase b) e
          = - (A e.val.1 e.val.2 * D A (X.erase a) c b) := by
        rw [hTX, hTb]; unfold D; ring
      rw [hexpr]
      constructor
      · intro hs
        have : c.isLeft = b.isLeft := by
          cases ha' : a.isLeft <;> cases hb' : b.isLeft <;> cases hc' : c.isLeft <;> simp_all
        have := hDY.2 this
        nlinarith [mul_nonneg hw (neg_nonneg.2 this)]
      · intro hs
        have : c.isLeft ≠ b.isLeft := by rw [← hs]; exact hcside
        have := hDY.1 this
        nlinarith [mul_nonneg hw this]
  constructor
  · intro hs
    exact Finset.sum_nonneg fun e _ => (term e).1 hs
  · intro hs
    exact Finset.sum_nonpos fun e _ => (term e).2 hs

noncomputable def fIn (X : Finset (Vertex n)) (M : Finset (Support A)) : ℝ :=
  if Inside A X M then ∏ e ∈ M, A e.val.1 e.val.2 else 0

lemma restrictedZ_eq (X : Finset (Vertex n)) :
    restrictedZ (supportGraph A) X (supportWeights A) = Zs A X := by
  have h1 : restrictedZ (supportGraph A) X (supportWeights A) =
      ∑ M : Matching (supportGraph A), fIn A X M.val := by
    unfold restrictedZ
    apply Finset.sum_congr rfl
    intro M _
    unfold fIn matchingWeight Inside
    by_cases h : ∀ e ∈ M.val, ∀ v ∈ (supportGraph A).ends e, v ∈ X
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]
  rw [h1, ← Finset.sum_subtype (Finset.univ.filter fun M => IsMatching (supportGraph A) M)
    (p := fun M => IsMatching (supportGraph A) M) (by simp) (fIn A X), Finset.sum_filter]
  unfold Zs g
  apply Finset.sum_congr rfl
  intro M _
  unfold fIn
  by_cases h2 : IsMatching (supportGraph A) M <;> simp [h2]

lemma Z_eq : Z (supportGraph A) (supportWeights A) = Zs A Finset.univ := by
  unfold Z MaxEntOCRS.partitionFn MaxEntOCRS.mdWeight Zs g Inside
  apply Finset.sum_congr rfl
  intro M _
  simp only [Finset.mem_univ, implies_true, and_true]
  rfl

end HL

open DetPermanentApprox.Main in
theorem solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (u v : Fin n) :
    let G := supportGraph A
    let w := supportWeights A
    Z G w * restrictedZ G ((Finset.univ.erase (Sum.inl u)).erase (Sum.inr v)) w ≥
      restrictedZ G (Finset.univ.erase (Sum.inl u)) w *
        restrictedZ G (Finset.univ.erase (Sum.inr v)) w := by
  intro G w
  simp only [G, w, HL.restrictedZ_eq, HL.Z_eq]
  have := (HL.key A hA _ Finset.univ rfl (Sum.inl u) (Sum.inr v) (by simp)).1 (by simp)
  unfold HL.D at this
  linarith
