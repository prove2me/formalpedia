-- Prove2me | solution 1 for LimitsLifting.Approximation.claim_4_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T00:41:01.011804+00:00
-- url     : https://prove2.me/submissions/2a193ff9-5edb-4b0c-8965-b87264b904b3

import Mathlib
import Definitions.hex_4d.hex_a6.Def_MultiplierAssoc206_Resolution_CNF
import Definitions.hex_db.hex_bd.Def_LimitsLifting_Approximation_ApproxModel
import Definitions.hex_f4.hex_95.Def_LimitsLifting_Approximation_CanonicalCover
import Definitions.hex_63.hex_48.Def_LimitsLifting_Approximation_RectangleScheme

open MultiplierAssoc206.Resolution LimitsLifting.Approximation

namespace LL48

lemma var_in_clause {n : ℕ} {F : CNF (Fin n)} (hF : StandingCNF F) (i : Fin n) :
    ∃ C ∈ F, ∃ b, (i, b) ∈ C := by
  have h := hF.2.1 i
  unfold cnfVars at h
  simp only [Finset.mem_biUnion, Finset.mem_image] at h
  obtain ⟨C, hC, ⟨j, b⟩, hl, rfl⟩ := h
  exact ⟨C, hC, b, hl⟩

lemma sign_unique {n : ℕ} {F : CNF (Fin n)} (hF : StandingCNF F) {C : Clause (Fin n)}
    (hC : C ∈ F) {j : Fin n} {b b' : Bool} (h : (j, b) ∈ C) (h' : (j, b') ∈ C) : b = b' := by
  by_contra hne
  apply hF.2.2 C hC
  refine ⟨j, ?_, ?_⟩
  · cases b <;> cases b' <;> simp_all
  · cases b <;> cases b' <;> simp_all

/-- A block is good if it is non-constant. -/
def Good {n m : ℕ} (y : BobIn n m) : Prop := ∀ j (d : Bool), ∃ a, y j a = d

open Classical in
lemma encB_ne {n m : ℕ} {F : CNF (Fin n)} (hF : StandingCNF F) {C : Clause (Fin n)}
    (hC : C ∈ F) (i : Fin n) (a : Fin m) (b : Bool) (hib : (i, b) ∈ C)
    (z w : BobIn n m) (hz : Good z) (hzi : z i a = !b) (hwi : w i a = b) :
    encB F z ≠ encB F w := by
  intro heq
  have hiv : i ∈ clauseVars C := Finset.mem_image.mpr ⟨(i, b), hib, rfl⟩
  -- the sign of each variable of `C`
  have hsgn : ∀ j : {j : Fin n // j ∈ clauseVars C}, ∃ s, (j.1, s) ∈ C := by
    intro j
    obtain ⟨⟨j', s⟩, hl, he⟩ := Finset.mem_image.mp j.2
    exact ⟨s, by simp only at he; rw [← he]; exact hl⟩
  let sg : {j : Fin n // j ∈ clauseVars C} → Bool := fun j => Classical.choose (hsgn j)
  have hsg : ∀ j, (j.1, sg j) ∈ C := fun j => Classical.choose_spec (hsgn j)
  let α : {j : Fin n // j ∈ clauseVars C} → Fin m := fun j =>
    if j.1 = i then a else Classical.choose (hz j.1 (!sg j))
  let c : Coord m F := ⟨⟨C, hC⟩, α⟩
  have hfz : ¬ ClauseSat (gadgetOnClause C α z) C := by
    rintro ⟨⟨j, s⟩, hl, hs⟩
    have hjv : j ∈ clauseVars C := Finset.mem_image.mpr ⟨(j, s), hl, rfl⟩
    unfold LitSat gadgetOnClause at hs
    simp only [dif_pos hjv] at hs
    by_cases hji : j = i
    · subst hji
      have : s = b := sign_unique hF hC hl hib
      simp only [α, if_pos rfl] at hs
      rw [hzi, this] at hs
      cases b <;> simp at hs
    · have hs' : sg ⟨j, hjv⟩ = s := sign_unique hF hC (hsg ⟨j, hjv⟩) hl
      simp only [α, if_neg hji] at hs
      rw [Classical.choose_spec (hz j (!sg ⟨j, hjv⟩)), hs'] at hs
      cases s <;> simp at hs
  have hfw : ClauseSat (gadgetOnClause C α w) C := by
    refine ⟨(i, b), hib, ?_⟩
    unfold LitSat gadgetOnClause
    simp only [dif_pos hiv, α, if_pos rfl]
    exact hwi
  have h1 := congrFun heq c
  simp only [encB, canonRect, Finset.mem_filter, Finset.mem_univ, true_and, c] at h1
  simp [hfz, hfw] at h1

lemma encB_injOn {n m : ℕ} {F : CNF (Fin n)} (hF : StandingCNF F) (y y' : BobIn n m)
    (hy : Good y) (hy' : Good y') (h : encB F y = encB F y') : y = y' := by
  by_contra hne
  have : ∃ i a, y i a ≠ y' i a := by
    by_contra h2
    push Not at h2
    exact hne (funext fun i => funext fun a => h2 i a)
  obtain ⟨i, a, hia⟩ := this
  obtain ⟨C, hC, b, hib⟩ := var_in_clause hF i
  by_cases hb : y' i a = b
  · have hyi : y i a = !b := by rw [← hb]; cases h1 : y i a <;> cases h2 : y' i a <;> simp_all
    exact encB_ne hF hC i a b hib y y' hy hyi hb h
  · have hyi : y i a = b := by cases h1 : y i a <;> cases h2 : y' i a <;> cases b <;> simp_all
    have hy'i : y' i a = !b := by cases h2 : y' i a <;> cases b <;> simp_all
    exact encB_ne hF hC i a b hib y' y hy' hy'i hyi h.symm

lemma encA_inj {n m : ℕ} {F : CNF (Fin n)} (hF : StandingCNF F) :
    Function.Injective (encA (m := m) F) := by
  intro x x' h
  by_contra hne
  have : ∃ i, x i ≠ x' i := by
    by_contra h2; push Not at h2; exact hne (funext h2)
  obtain ⟨i, hi⟩ := this
  obtain ⟨C, hC, b, hib⟩ := var_in_clause hF i
  have hiv : i ∈ clauseVars C := Finset.mem_image.mpr ⟨(i, b), hib, rfl⟩
  let c : Coord m F := ⟨⟨C, hC⟩, fun j => x j.1⟩
  have h1 := congrFun h c
  simp [encA, canonRect, c] at h1
  exact hi (h1 i hiv).symm


open Classical in
lemma card_S (m : ℕ) (hm : 1 ≤ m) :
    (Finset.univ.filter (fun f : Fin m → Bool => ∀ d : Bool, ∃ a, f a = d)).card = 2 ^ m - 2 := by
  have hS : (Finset.univ.filter (fun f : Fin m → Bool => ∀ d : Bool, ∃ a, f a = d)) =
      Finset.univ \ {fun _ => true, fun _ => false} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rintro (rfl | rfl)
      · obtain ⟨a, ha⟩ := h false; simp at ha
      · obtain ⟨a, ha⟩ := h true; simp at ha
    · intro h d
      by_contra hd
      push Not at hd
      apply h
      cases d
      · left; funext a; simpa using hd a
      · right; funext a; simpa using hd a
  have hne : (fun _ : Fin m => true) ≠ (fun _ => false) := by
    intro h; have := congrFun h ⟨0, by omega⟩; simp at this
  rw [hS, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_pair hne]
  simp [Fintype.card_bool, Fintype.card_fin]

end LL48

open Classical in
theorem solution {n m : ℕ} (hm : 1 ≤ m) (F : CNF (Fin n)) (hF : StandingCNF F) :
    Function.Injective (encA (m := m) F) ∧
      (1 - 2 * (n : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) * (2 : ℝ) ^ (m * n) ≤
        ((Finset.univ.image (encB (m := m) F)).card : ℝ) := by
  refine ⟨LL48.encA_inj hF, ?_⟩
  let S := Finset.univ.filter (fun f : Fin m → Bool => ∀ d : Bool, ∃ a, f a = d)
  let G : Finset (BobIn n m) := Fintype.piFinset (fun _ => S)
  have hG : ∀ y ∈ G, LL48.Good y := by
    intro y hy j d
    have := Fintype.mem_piFinset.mp hy j
    simp only [S, Finset.mem_filter] at this
    exact this.2 d
  have hcardG : G.card = (2 ^ m - 2) ^ n := by
    simp only [G, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [LL48.card_S m hm]
  have hsub : G.image (encB (m := m) F) ⊆ Finset.univ.image (encB (m := m) F) :=
    Finset.image_subset_image (Finset.subset_univ _)
  have hinj : Set.InjOn (encB (m := m) F) G := fun y hy y' hy' h =>
    LL48.encB_injOn hF y y' (hG y hy) (hG y' hy') h
  have h1 : G.card ≤ (Finset.univ.image (encB (m := m) F)).card := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
  have h2m : (2 : ℕ) ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  have hr : (2 : ℝ) ^ (-(m : ℝ)) = 1 / 2 ^ m := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hcast : (((2 ^ m - 2 : ℕ)) : ℝ) = 2 ^ m - 2 := by
    rw [Nat.cast_sub h2m]; push_cast; ring
  calc (1 - 2 * (n : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) * (2 : ℝ) ^ (m * n)
      = (1 + n * (-2 / 2 ^ m)) * ((2 : ℝ) ^ m) ^ n := by
        rw [hr, ← pow_mul]; ring
    _ ≤ (1 + (-2 / 2 ^ m)) ^ n * ((2 : ℝ) ^ m) ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply one_add_mul_le_pow
        have : (2 : ℝ) ≤ 2 ^ m := by exact_mod_cast h2m
        rw [neg_div, neg_le_neg_iff, div_le_iff₀ hP]
        nlinarith
    _ = ((2 : ℝ) ^ m - 2) ^ n := by
        rw [← mul_pow]; congr 1; field_simp; ring
    _ = (G.card : ℝ) := by rw [hcardG]; push_cast [hcast]; rfl
    _ ≤ _ := by exact_mod_cast h1
