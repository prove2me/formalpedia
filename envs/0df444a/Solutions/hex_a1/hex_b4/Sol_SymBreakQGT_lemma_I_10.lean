-- Prove2me | solution 1 for SymBreakQGT.lemma_I_10
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T17:56:03.493484+00:00
-- url     : https://prove2.me/submissions/98251405-56cb-467c-bc12-e5e2a3e60675

import Mathlib
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

set_option autoImplicit false

open OneHalfDeFinetti SymBreakQGT

namespace SchurBound
variable {D n : ℕ} {lam : Fin D → ℕ}

lemma row_le (hlam : lam ∈ Par n D) (T : cells lam → Fin D) (ht : T ∈ ssyt D lam)
    (a : cells lam) : a.val.1 ≤ T a := by
  have hrows := (Finset.mem_filter.mp hlam).2.1
  have hcol := (Finset.mem_filter.mp ht).2.2
  suffices h : ∀ k : ℕ, ∀ c : cells lam, c.val.1.val = k → k ≤ (T c).val from h _ a rfl
  intro k
  induction k with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ k ih =>
    intro c hc
    let i : Fin D := ⟨k, by omega⟩
    have hi : i < c.val.1 := by
      change k < c.val.1.val
      rw [hc]
      exact Nat.lt_succ_self _
    have hm := Finset.mem_filter.mp c.property
    have hb : (i, c.val.2) ∈ cells lam := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, ?_⟩, ?_⟩
      · exact (Finset.mem_product.mp hm.1).2
      · exact hm.2.trans_le (hrows i c.val.1 hi.le)
    let b : cells lam := ⟨(i, c.val.2), hb⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih b rfl) (hcol b c rfl hi))

lemma weight (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i)
    (hlam : lam ∈ Par n D) (hR : RowsBeyondRankVanish μ lam)
    (T : cells lam → Fin D) (ht : T ∈ ssyt D lam) :
    (∏ a : cells lam, μ (T a)) ≤
      ∏ i ∈ Finset.univ.filter (fun i : Fin D => (i : ℕ) < rankOf μ), μ i ^ lam i := by
  calc
    _ ≤ ∏ a : cells lam, μ a.val.1 :=
      Finset.prod_le_prod (fun _ _ => hμ0 _) (fun a _ => hμ (row_le hlam T ht a))
    _ = ∏ a ∈ cells lam, μ a.1 :=
      Finset.prod_attach (cells lam) (fun a => μ a.1)
    _ = ∏ i, μ i ^ lam i := by
      rw [cells, Finset.prod_filter, Finset.prod_product]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hle : lam i ≤ ∑ j, lam j :=
        Finset.single_le_sum (f := lam) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have he : (Finset.range (∑ j, lam j)).filter (fun j => j < lam i) =
          Finset.range (lam i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        exact and_iff_right_of_imp fun h => h.trans_le hle
      rw [← Finset.prod_filter (fun j => j < lam i) (fun _ => μ i), he,
        Finset.prod_const, Finset.card_range]
    _ = _ := by
      symm
      refine Finset.prod_filter_of_ne fun i _ hi => ?_
      exact lt_of_not_ge fun h => hi (by rw [hR i h, pow_zero])

/-- Thresholds j for row i only need to be stored for i < j < R. -/
abbrev Cuts (R : ℕ) := Σ j : Fin R, Fin j.val

lemma cuts_card (R : ℕ) : Fintype.card (Cuts R) = R * (R - 1) / 2 := by
  simp only [Cuts, Fintype.card_sigma, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range id R).trans (Finset.sum_range_id R)

def prefixCells (T : cells lam → Fin D) (i j : ℕ) : Finset (cells lam) :=
  Finset.univ.filter fun a => a.val.1.val = i ∧ (T a).val < j

lemma prefix_size (hlam : lam ∈ Par n D) (T : cells lam → Fin D) (i j : ℕ) :
    (prefixCells T i j).card ≤ n := by
  have hn := (Finset.mem_filter.mp hlam).2.2
  rw [← Finset.card_range n]
  refine Finset.card_le_card_of_injOn (fun a : cells lam => a.val.2) ?_ ?_
  · intro a _
    have ha := (Finset.mem_product.mp (Finset.mem_filter.mp a.prop).1).2
    rwa [hn] at ha
  · intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2.1
    have hb' := (Finset.mem_filter.mp hb).2.1
    exact Subtype.ext (Prod.ext (Fin.ext (ha'.trans hb'.symm)) he)

def profile (hlam : lam ∈ Par n D) (R : ℕ) (T : cells lam → Fin D) : Cuts R → Fin (n+1) :=
  fun p => ⟨(prefixCells T p.2.val p.1.val).card, Nat.lt_succ_of_le (prefix_size hlam T _ _)⟩

/-- If two tableaux differ at a cell, a threshold at the larger entry
separates their row profiles. -/
lemma separate (hlam : lam ∈ Par n D) {R : ℕ} (T S : cells lam → Fin D)
    (ht : T ∈ ssyt D lam) (hs : S ∈ ssyt D lam) (a : cells lam)
    (hrow : a.val.1 ≤ T a) (hR : (S a).val < R) (h : T a < S a) :
    profile hlam R T ≠ profile hlam R S := by
  let p : Cuts R := ⟨⟨(S a).val, hR⟩, ⟨a.val.1.val, lt_of_le_of_lt hrow h⟩⟩
  have sub : prefixCells S a.val.1.val (S a).val ⊂ prefixCells T a.val.1.val (S a).val := by
    constructor
    · intro b hb
      obtain ⟨hrow', hlt⟩ := (Finset.mem_filter.mp hb).2
      have hr : b.val.1 = a.val.1 := Fin.ext hrow'
      have hc : b.val.2 < a.val.2 := by
        rcases lt_trichotomy b.val.2 a.val.2 with hba | he | hab
        · exact hba
        · have hba : b = a := Subtype.ext (Prod.ext hr he)
          exact False.elim ((ne_of_lt (show S b < S a from hlt)) (congrArg S hba))
        · exact False.elim (not_le_of_gt (show S b < S a from hlt)
            ((Finset.mem_filter.mp hs).2.1 a b hr.symm hab))
      have hh := ((Finset.mem_filter.mp ht).2.1 b a hr hc).trans_lt h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hrow', hh⟩
    · intro he
      have hmem : a ∈ prefixCells T a.val.1.val (S a).val :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl, h⟩
      exact lt_irrefl _ (Finset.mem_filter.mp (he hmem)).2.2
  intro eq
  exact (Finset.card_lt_card sub).ne (congrArg Fin.val (congrFun eq.symm p))

lemma below_rank {μ : Fin D → ℝ} (hμ : Antitone μ) (i : Fin D) (hi : 0 < μ i) :
    i.val < rankOf μ := by
  have hin : Finset.Iic i ⊆ Finset.univ.filter (fun j => 0 < μ j) := fun j hj =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi.trans_le (hμ (Finset.mem_Iic.mp hj))⟩
  have hc := Finset.card_le_card hin
  rw [Fin.card_Iic] at hc
  exact hc

lemma count (μ : Fin D → ℝ) (hμ : Antitone μ) (hlam : lam ∈ Par n D) :
    ((ssyt D lam).filter (fun T => ∀ a, 0 < μ (T a))).card ≤
      (n + 1) ^ (rankOf μ * (rankOf μ - 1) / 2) := by
  let s := (ssyt D lam).filter (fun T => ∀ a, 0 < μ (T a))
  have hinj : Function.Injective (fun T : s => profile hlam (rankOf μ) T.val) := by
    intro T S h
    obtain ⟨ht, ht'⟩ := Finset.mem_filter.mp T.prop
    obtain ⟨hs, hs'⟩ := Finset.mem_filter.mp S.prop
    apply Subtype.ext
    funext a
    rcases lt_trichotomy (T.val a) (S.val a) with hlt|he|hgt
    · exact False.elim (separate hlam T.val S.val ht hs a (row_le hlam _ ht a)
        (below_rank hμ _ (hs' a)) hlt h)
    · exact he
    · exact False.elim (separate hlam S.val T.val hs ht a (row_le hlam _ hs a)
        (below_rank hμ _ (ht' a)) hgt h.symm)
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, cuts_card] at hc
  exact hc
end SchurBound

open SchurBound
theorem solution {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) (n : ℕ) (lam : Fin D → ℕ)
    (hlam : lam ∈ OneHalfDeFinetti.Par n D)
    (hR : RowsBeyondRankVanish μ lam) :
    OneHalfDeFinetti.schur D lam μ ≤ ((n : ℝ) + 1) ^ (rankOf μ * (rankOf μ - 1) / 2) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin D => (i : ℕ) < rankOf μ), μ i ^ lam i := by
  -- The estimate also holds for unnormalized nonnegative decreasing spectra.
  have _ := hμ1
  let s := (ssyt D lam).filter (fun T => ∀ a, 0 < μ (T a))
  let W := ∏ i ∈ Finset.univ.filter (fun i : Fin D => i.val < rankOf μ), μ i ^ lam i
  have hW : 0 ≤ W := Finset.prod_nonneg fun i _ => pow_nonneg (hμ0 i) _
  calc
    _ = ∑ T ∈ s, ∏ a : cells lam, μ (T a) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro T ht hn
      have h : ¬ ∀ a, 0 < μ (T a) := fun ha => hn (Finset.mem_filter.mpr ⟨ht,ha⟩)
      obtain ⟨a,ha⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ a) (le_antisymm (not_lt.mp ha) (hμ0 _))
    _ ≤ ∑ _T ∈ s, W := Finset.sum_le_sum fun T ht =>
      weight μ hμ hμ0 hlam hR T (Finset.mem_filter.mp ht).1
    _ = s.card * W := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hW
      exact_mod_cast count μ hμ hlam
