-- Prove2me | solution 1 for RamseyLB.clique_mono_superpoly
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-06T17:15:11.96589+00:00
-- url     : https://prove2.me/submissions/8c83d6a0-df7a-4ed9-a612-ab0b75fd7853

import Mathlib
import Definitions.hex_76.hex_73.Def_CircuitLowerBoundStatement
import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs
import Definitions.hex_c3.hex_f6.Def_AppliedComb_Ramsey_ramseyNumber
import Definitions.hex_45.hex_3c.Def_MinKCutII_Main_Sunflower
import Definitions.hex_24.hex_08.Def_ramsey_lb_core

set_option autoImplicit false

namespace RamseyLBSuperpolyProof

open RamseyLB NaturalProofs
open scoped Classical

/-! ## Part 1: Elementary `ℕ` inequalities -/

private theorem pow_sub_pow_mul_le (a b d : ℕ) (hba : b ≤ a) :
    (a ^ d - b ^ d) * a ≤ d * (a - b) * a ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hbd : b ^ d ≤ a ^ d := Nat.pow_le_pow_left hba d
    have h1 : a ^ (d + 1) - b ^ (d + 1) = (a ^ d - b ^ d) * a + (a - b) * b ^ d := by
      have hmul : b ^ (d + 1) ≤ a ^ (d + 1) := Nat.pow_le_pow_left hba (d + 1)
      zify [hmul, hbd, hba]
      ring
    rw [h1, add_mul]
    have hstep1 : (a ^ d - b ^ d) * a * a ≤ d * (a - b) * a ^ (d + 1) := by
      calc (a ^ d - b ^ d) * a * a
          ≤ (d * (a - b) * a ^ d) * a := Nat.mul_le_mul_right a ih
        _ = d * (a - b) * a ^ (d + 1) := by ring
    have hstep2 : (a - b) * b ^ d * a ≤ (a - b) * a ^ (d + 1) := by
      calc (a - b) * b ^ d * a
          ≤ (a - b) * a ^ d * a := Nat.mul_le_mul_right a (Nat.mul_le_mul_left (a - b) hbd)
        _ = (a - b) * a ^ (d + 1) := by ring
    calc (a ^ d - b ^ d) * a * a + (a - b) * b ^ d * a
        ≤ d * (a - b) * a ^ (d + 1) + (a - b) * a ^ (d + 1) := Nat.add_le_add hstep1 hstep2
      _ = (d + 1) * (a - b) * a ^ (d + 1) := by ring

private theorem pow_le_descFactorial (m d : ℕ) : (m - d) ^ d ≤ m.descFactorial d := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ, pow_succ]
    have h1 : (m - (d + 1)) ^ d ≤ m.descFactorial d :=
      le_trans (Nat.pow_le_pow_left (by omega) d) (ih m)
    have h2 : m - (d + 1) ≤ m - d := by omega
    rw [mul_comm]; exact Nat.mul_le_mul h2 h1

private theorem choose_sub_mul_pow_le (n k w : ℕ) (hwk : w ≤ k) (hkn : k ≤ n) :
    (n - w).choose (k - w) * n ^ w ≤ n.choose k * k ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hwk' : w ≤ k := by omega
    have ih' := ih hwk'
    have hstep : (n - w) * (n - (w + 1)).choose (k - (w + 1)) =
        (k - w) * (n - w).choose (k - w) := by
      have h1 : n - w = (n - (w + 1)) + 1 := by omega
      have h2 : k - w = (k - (w + 1)) + 1 := by omega
      rw [h1, h2]
      have hch := Nat.add_one_mul_choose_eq (n - (w + 1)) (k - (w + 1))
      linarith
    have hrat : (k - w) * n ≤ (n - w) * k := by
      zify [hwk', show w ≤ n by omega]
      nlinarith
    have hpos : 0 < n - w := by omega
    have hmul : (n - w) * ((n - (w + 1)).choose (k - (w + 1)) * n ^ (w + 1)) ≤
        (n - w) * (n.choose k * k ^ (w + 1)) := by
      calc (n - w) * ((n - (w + 1)).choose (k - (w + 1)) * n ^ (w + 1))
          = ((n - w) * (n - (w + 1)).choose (k - (w + 1))) * n ^ (w + 1) := by ring
        _ = (k - w) * (n - w).choose (k - w) * (n ^ w * n) := by rw [hstep, pow_succ]
        _ = ((k - w) * n) * ((n - w).choose (k - w) * n ^ w) := by ring
        _ ≤ ((n - w) * k) * (n.choose k * k ^ w) := Nat.mul_le_mul hrat ih'
        _ = (n - w) * (n.choose k * k ^ (w + 1)) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul hpos

/-! ## Part 2: Self-contained Erdős–Rado Sunflower Lemma over `Fin n` -/

private def IsSF {α : Type*} [DecidableEq α] (G : Finset (Finset α)) (C : Finset α) : Prop :=
  ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = C

private theorem exists_maximal_disjoint {α : Type*} [DecidableEq α] (F : Finset (Finset α)) :
    ∃ M ⊆ F, (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
      ∀ A ∈ F, A ∉ M → ∃ B ∈ M, ¬ Disjoint A B := by
  classical
  let P : Finset (Finset α) → Prop := fun M => M ⊆ F ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B
  have hne : (F.powerset.filter P).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      Finset.empty_subset _, by simp⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image (F.powerset.filter P) Finset.card hne
  have hMP := (Finset.mem_filter.mp hMmem).2
  refine ⟨M, hMP.1, hMP.2, ?_⟩
  intro A hAF hAM
  by_contra hdisj
  push Not at hdisj
  have hM' : insert A M ∈ F.powerset.filter P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hAF hMP.1),
      Finset.insert_subset hAF hMP.1, ?_⟩
    intro X hX Y hY hXY
    rcases Finset.mem_insert.mp hX with rfl | hXM <;> rcases Finset.mem_insert.mp hY with rfl | hYM
    · exact (hXY rfl).elim
    · exact hdisj Y hYM
    · exact (hdisj X hXM).symm
    · exact hMP.2 X hXM Y hYM hXY
  have hle := hMmax (insert A M) hM'
  rw [Finset.card_insert_of_notMem hAM] at hle
  omega

private theorem exists_sunflower {α : Type*} [DecidableEq α] :
    ∀ (d p : ℕ) (F : Finset (Finset α)),
      1 ≤ p → (∀ A ∈ F, A.card ≤ d) → (p - 1) ^ d * d.factorial < F.card →
      ∃ G ⊆ F, G.card = p ∧ ∃ C, IsSF G C := by
  intro d
  induction d with
  | zero =>
    intro p F _ hcard hgt
    have hle : F.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro A hA B hB
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard A hA)),
          Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard B hB))]
    simp at hgt
    omega
  | succ d ih =>
    intro p F hp hcard hgt
    classical
    obtain ⟨M, hMF, hMdisj, hMmax⟩ := exists_maximal_disjoint F
    by_cases hMp : p ≤ M.card
    · obtain ⟨G, hGM, hGp⟩ := Finset.exists_subset_card_eq hMp
      refine ⟨G, hGM.trans hMF, hGp, ∅, ?_⟩
      intro A hA B hB hAB
      exact Finset.disjoint_iff_inter_eq_empty.mp (hMdisj A (hGM hA) B (hGM hB) hAB)
    · have hMlt : M.card ≤ p - 1 := by omega
      let U : Finset α := M.biUnion id
      have hU_nonempty : ∀ A ∈ F, A.Nonempty → ∃ x ∈ U, x ∈ A := by
        intro A hAF hAne
        by_cases hAM : A ∈ M
        · obtain ⟨x, hxA⟩ := hAne
          exact ⟨x, Finset.mem_biUnion.mpr ⟨A, hAM, hxA⟩, hxA⟩
        · obtain ⟨B, hBM, hnd⟩ := hMmax A hAF hAM
          obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.mp hnd
          exact ⟨x, Finset.mem_biUnion.mpr ⟨B, hBM, hxB⟩, hxA⟩
      -- Count sets via U; handle possible ∅ ∈ F
      let Fpos := F.erase ∅
      have hFsub : Fpos ⊆ U.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
        intro A hA
        have hAF := Finset.mem_of_mem_erase hA
        have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hA)
        obtain ⟨x, hxU, hxA⟩ := hU_nonempty A hAF hAne
        exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hAF, hxA⟩⟩
      have hUcard : U.card ≤ (if ∅ ∈ F then p - 2 else p - 1) * (d + 1) := by
        have hUeq : U = (M.erase ∅).biUnion id := by
          ext x
          simp only [U, Finset.mem_biUnion, id_eq]
          constructor
          · rintro ⟨A, hAM, hxA⟩
            exact ⟨A, Finset.mem_erase.mpr ⟨by rintro rfl; simp at hxA, hAM⟩, hxA⟩
          · rintro ⟨A, hAM, hxA⟩
            exact ⟨A, Finset.mem_of_mem_erase hAM, hxA⟩
        rw [hUeq]
        calc ((M.erase ∅).biUnion id).card
            ≤ ∑ A ∈ M.erase ∅, A.card := Finset.card_biUnion_le
          _ ≤ ∑ _A ∈ M.erase ∅, (d + 1) :=
              Finset.sum_le_sum fun A hA => hcard A (hMF (Finset.mem_of_mem_erase hA))
          _ = (M.erase ∅).card * (d + 1) := by simp
          _ ≤ (if ∅ ∈ F then p - 2 else p - 1) * (d + 1) := by
              apply Nat.mul_le_mul_right
              split_ifs with h0
              · have h0M : ∅ ∈ M := by
                  by_contra h0nM
                  obtain ⟨B, _, hnd⟩ := hMmax ∅ h0 h0nM
                  exact hnd (Finset.disjoint_empty_left B)
                rw [Finset.card_erase_of_mem h0M]
                omega
              · exact le_trans (Finset.card_erase_le) hMlt
      have hbound : ∃ x ∈ U, (p - 1) ^ d * d.factorial < (F.filter (fun A => x ∈ A)).card := by
        by_contra hall
        push Not at hall
        have hsum_le : Fpos.card ≤ U.card * ((p - 1) ^ d * d.factorial) := by
          calc Fpos.card
              ≤ (U.biUnion (fun x => F.filter (fun A => x ∈ A))).card := Finset.card_le_card hFsub
            _ ≤ ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card := Finset.card_biUnion_le
            _ ≤ ∑ _x ∈ U, ((p - 1) ^ d * d.factorial) := Finset.sum_le_sum hall
            _ = U.card * ((p - 1) ^ d * d.factorial) := by simp
        have hfac : (p - 1) ^ (d + 1) * (d + 1).factorial =
            ((p - 1) * (d + 1)) * ((p - 1) ^ d * d.factorial) := by
          rw [pow_succ, Nat.factorial_succ]; ring
        by_cases h0 : ∅ ∈ F
        · simp only [h0, ↓reduceIte] at hUcard
          have hFcard : F.card = Fpos.card + 1 := (Finset.card_erase_add_one h0).symm
          by_cases hp1 : p = 1
          · subst hp1
            have : (1 - 1) ^ (d + 1) * (d + 1).factorial = 0 := by simp
            -- Actually for p=1, M.card < 1 so M = ∅, impossible since ∅ ∈ F → ∅ ∈ M!
            have h0M : ∅ ∈ M := by
              by_contra h0nM
              obtain ⟨B, _, hnd⟩ := hMmax ∅ h0 h0nM
              exact hnd (Finset.disjoint_empty_left B)
            have : 1 ≤ M.card := Finset.one_le_card.mpr ⟨∅, h0M⟩
            omega
          · have hstep : (p - 2) * (d + 1) * ((p - 1) ^ d * d.factorial) + 1 ≤
                (p - 1) * (d + 1) * ((p - 1) ^ d * d.factorial) := by
              have hpos : 1 ≤ (d + 1) * ((p - 1) ^ d * d.factorial) := by
                have h1 : 1 ≤ (p - 1) ^ d := Nat.one_le_pow d (p - 1) (by omega)
                have h2 : 1 ≤ d.factorial := Nat.factorial_pos d
                have h12 : 0 < (p - 1) ^ d * d.factorial := Nat.mul_pos h1 h2
                nlinarith
              have hsub : (p - 1) * (d + 1) = (p - 2) * (d + 1) + (d + 1) := by
                have : p - 1 = (p - 2) + 1 := by omega
                rw [this]; ring
              rw [hsub, add_mul]
              omega
            have h1 : Fpos.card ≤ (p - 2) * (d + 1) * ((p - 1) ^ d * d.factorial) :=
              le_trans hsum_le (Nat.mul_le_mul_right _ hUcard)
            omega
        · simp only [h0, ↓reduceIte] at hUcard
          have hFcard : Fpos.card = F.card := by simp [Fpos, Finset.erase_eq_of_notMem h0]
          have h1 : F.card ≤ (p - 1) * (d + 1) * ((p - 1) ^ d * d.factorial) := by
            rw [← hFcard]
            exact le_trans hsum_le (Nat.mul_le_mul_right _ hUcard)
          omega
      obtain ⟨x, _, hxgt⟩ := hbound
      let Fx := (F.filter (fun A => x ∈ A)).image (fun A => A.erase x)
      have hFx_card : Fx.card = (F.filter (fun A => x ∈ A)).card := by
        apply Finset.card_image_of_injOn
        intro A hA B hB heq
        have hxA := (Finset.mem_filter.mp hA).2
        have hxB := (Finset.mem_filter.mp hB).2
        dsimp only at heq
        rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, heq]
      have hFx_le : ∀ B ∈ Fx, B.card ≤ d := by
        intro B hB
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
        have hAF := (Finset.mem_filter.mp hA).1
        have hxA := (Finset.mem_filter.mp hA).2
        have hle := hcard A hAF
        rw [Finset.card_erase_of_mem hxA]
        omega
      obtain ⟨Gx, hGxFx, hGxCard, Cx, hGxSF⟩ := ih p Fx hp hFx_le (by omega)
      let G := Gx.image (fun B => insert x B)
      have hnotx : ∀ B ∈ Gx, x ∉ B := by
        intro B hB
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (hGxFx hB)
        exact Finset.notMem_erase x A
      have hGF : G ⊆ F := by
        intro A hA
        obtain ⟨B, hBGx, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨A', hA', hA'eq⟩ := Finset.mem_image.mp (hGxFx hBGx)
        have hAF := (Finset.mem_filter.mp hA').1
        have hxA' := (Finset.mem_filter.mp hA').2
        rw [← hA'eq, Finset.insert_erase hxA']
        exact hAF
      have hGcard : G.card = p := by
        rw [← hGxCard]
        apply Finset.card_image_of_injOn
        intro B₁ hB₁ B₂ hB₂ heq
        have h1 := hnotx B₁ hB₁
        have h2 := hnotx B₂ hB₂
        have := congrArg (fun S => S.erase x) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      refine ⟨G, hGF, hGcard, insert x Cx, ?_⟩
      intro A hA B hB hAB
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
      have hne : A' ≠ B' := fun h => hAB (by rw [h])
      have hinter := hGxSF A' hA' B' hB' hne
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hyx | hyA', hyx' | hyB'⟩
        · exact Or.inl hyx
        · exact Or.inl hyx
        · exact Or.inl hyx'
        · exact Or.inr (hinter ▸ Finset.mem_inter.mpr ⟨hyA', hyB'⟩)
      · rintro (hyx | hyC)
        · exact ⟨Or.inl hyx, Or.inl hyx⟩
        · rw [← hinter] at hyC
          exact ⟨Or.inr (Finset.mem_inter.mp hyC).1, Or.inr (Finset.mem_inter.mp hyC).2⟩

/-! ## Part 3: Test graphs and clique-indicator families -/

private def posGraph {n : ℕ} (S : Finset (Fin n)) : Graph n :=
  fun p => decide (p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2)

private def negGraph {n q : ℕ} (χ : Fin n → Fin q) : Graph n :=
  fun p => decide (χ p.1 ≠ χ p.2)

private theorem cliqueFun_posGraph {k n : ℕ} {S : Finset (Fin n)} (hS : S.card = k) :
    CliqueFun k n (posGraph S) = true := by
  unfold CliqueFun posGraph
  rw [decide_eq_true_eq]
  exact ⟨S, hS, fun i hi j hj hij => by simp [hi, hj, hij]⟩

private theorem cliqueFun_negGraph {k n : ℕ} (hk : 1 ≤ k) (χ : Fin n → Fin (k - 1)) :
    CliqueFun k n (negGraph χ) = false := by
  unfold CliqueFun negGraph
  rw [decide_eq_false_iff_not]
  rintro ⟨S, hScard, hclique⟩
  have hinj : Set.InjOn χ S := by
    intro i hi j hj heq
    by_contra hij
    have h := hclique i hi j hj hij
    simp [heq] at h
  have hle := Finset.card_le_card_of_injOn χ (fun _ _ => Finset.mem_univ _) hinj
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

private def indSet {n : ℕ} (A : Finset (Fin n)) (x : Graph n) : Bool :=
  decide (∀ i ∈ A, ∀ j ∈ A, i ≠ j → x (i, j) = true)

private def evalF {n : ℕ} (F : Finset (Finset (Fin n))) (x : Graph n) : Bool :=
  decide (∃ A ∈ F, indSet A x = true)

private theorem indSet_anti {n : ℕ} {C A : Finset (Fin n)} (hCA : C ⊆ A) (x : Graph n)
    (h : indSet A x = true) : indSet C x = true := by
  unfold indSet at h ⊢
  rw [decide_eq_true_eq] at h ⊢
  intro i hi j hj hij
  exact h i (hCA hi) j (hCA hj) hij

private theorem indSet_posGraph_of_subset {n : ℕ} {A S : Finset (Fin n)} (hAS : A ⊆ S) :
    indSet A (posGraph S) = true := by
  unfold indSet posGraph
  rw [decide_eq_true_eq]
  intro i hi j hj hij
  simp [hAS hi, hAS hj, hij]

private theorem subset_of_indSet_posGraph {n : ℕ} {A S : Finset (Fin n)}
    (h2 : 2 ≤ A.card) (h : indSet A (posGraph S) = true) : A ⊆ S := by
  unfold indSet posGraph at h
  rw [decide_eq_true_eq] at h
  intro i hi
  obtain ⟨j, hj, hij⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) i
  have hpair := h i hi j hj (Ne.symm hij)
  simp only [decide_eq_true_eq] at hpair
  exact hpair.1

private theorem indSet_negGraph_iff {n q : ℕ} (A : Finset (Fin n)) (χ : Fin n → Fin q) :
    indSet A (negGraph χ) = true ↔ Set.InjOn χ A := by
  unfold indSet negGraph
  rw [decide_eq_true_eq]
  constructor
  · intro h i hi j hj heq
    by_contra hij
    have := h i hi j hj hij
    simp [heq] at this
  · intro h i hi j hj hij
    simp only [decide_eq_true_eq]
    intro heq
    exact hij (h hi hj heq)

/-! ## Part 4: Normalized families (no size-1 sets: every `A ∈ F` has `A = ∅ ∨ 2 ≤ A.card`) -/

private def normSet {n : ℕ} (A : Finset (Fin n)) : Finset (Fin n) :=
  if A.card ≤ 1 then ∅ else A

private theorem indSet_normSet {n : ℕ} (A : Finset (Fin n)) (x : Graph n) :
    indSet (normSet A) x = indSet A x := by
  unfold normSet
  split_ifs with h1
  · unfold indSet
    have hA : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → x (i, j) = true := by
      intro i hi j hj hij
      exact (hij (Finset.card_le_one.mp h1 i hi j hj)).elim
    simp; exact hA
  · rfl

private theorem card_normSet_le {n : ℕ} (A : Finset (Fin n)) : (normSet A).card ≤ A.card := by
  unfold normSet; split_ifs <;> simp

private theorem normSet_zero_or_two {n : ℕ} (A : Finset (Fin n)) :
    normSet A = ∅ ∨ 2 ≤ (normSet A).card := by
  unfold normSet
  split_ifs with h1
  · exact Or.inl rfl
  · exact Or.inr (by omega)

private theorem indSet_posGraph_iff_subset {n : ℕ} {A S : Finset (Fin n)}
    (hnorm : A = ∅ ∨ 2 ≤ A.card) :
    indSet A (posGraph S) = true ↔ A ⊆ S := by
  constructor
  · intro h
    rcases hnorm with rfl | h2
    · exact Finset.empty_subset _
    · exact subset_of_indSet_posGraph h2 h
  · exact indSet_posGraph_of_subset

private theorem indSet_union_posGraph {n : ℕ} {A B S : Finset (Fin n)}
    (hA : A = ∅ ∨ 2 ≤ A.card) (hB : B = ∅ ∨ 2 ≤ B.card)
    (hiA : indSet A (posGraph S) = true) (hiB : indSet B (posGraph S) = true) :
    indSet (A ∪ B) (posGraph S) = true := by
  apply indSet_posGraph_of_subset
  exact Finset.union_subset ((indSet_posGraph_iff_subset hA).mp hiA)
    ((indSet_posGraph_iff_subset hB).mp hiB)

/-! ## Part 5: Counting lemmas on `posGraph` and `negGraph` -/

private theorem card_ksubsets_superset {n k w : ℕ} (W : Finset (Fin n))
    (hWw : W.card = w) (hwk : w ≤ k) :
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k ∧ W ⊆ S)).card =
      (n - w).choose (k - w) := by
  classical
  have hbij : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k ∧ W ⊆ S)).card =
      ((Finset.univ \ W).powersetCard (k - w)).card := by
    refine Finset.card_bij (fun S _ => S \ W) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) Finset.Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hS.2, hS.1, hWw]
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hdisj : Disjoint T W := by
        rw [Finset.disjoint_left]
        intro x hxT hxW
        exact (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxW
      refine ⟨T ∪ W, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hT.2, hWw]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ W),
      Finset.card_univ, Fintype.card_fin, hWw]

private theorem card_ksubsets_superset_le {n k m : ℕ} (W : Finset (Fin n))
    (hmW : m ≤ W.card) (hmk : m ≤ k) (hkn : k ≤ n) :
    (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k ∧ W ⊆ S)).card * n ^ m ≤
      n.choose k * k ^ m := by
  obtain ⟨W', hW'W, hW'card⟩ := Finset.exists_subset_card_eq hmW
  have hsub : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k ∧ W ⊆ S)).card ≤
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k ∧ W' ⊆ S)).card := by
    apply Finset.card_le_card
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨hS.1, hW'W.trans hS.2⟩
  rw [card_ksubsets_superset W' hW'card hmk] at hsub
  exact le_trans (Nat.mul_le_mul_right _ hsub) (choose_sub_mul_pow_le n k m hmk hkn)

/-- Single-petal counting lemma: if `P` is disjoint from `C`, `C.card + P.card ≤ ℓ ≤ q`,
and `Q` depends only on coordinates outside `P`, then at most an `ℓ² / q` fraction of
colorings satisfying `Q ∧ InjOn C` fail `InjOn (C ∪ P)`. -/
private theorem single_petal_neg_bound {n q ℓ : ℕ}
    (C P : Finset (Fin n)) (hdisj : Disjoint C P) (hCP : C.card + P.card ≤ ℓ) (hℓq : ℓ ≤ q)
    (Q : (Fin n → Fin q) → Prop) [DecidablePred Q]
    (hQ : ∀ χ₁ χ₂ : Fin n → Fin q, (∀ v, v ∉ P → χ₁ v = χ₂ v) → (Q χ₁ ↔ Q χ₂)) :
    (Finset.univ.filter (fun χ : Fin n → Fin q =>
      Q χ ∧ Set.InjOn χ C ∧ ¬ Set.InjOn χ (C ∪ P))).card * q ≤
    ℓ ^ 2 * (Finset.univ.filter (fun χ : Fin n → Fin q => Q χ ∧ Set.InjOn χ C)).card := by
  classical
  let R := {v : Fin n // v ∉ P}
  let res : (Fin n → Fin q) → (R → Fin q) := fun χ v => χ v.1
  let e : (Fin n → Fin q) ≃ (R → Fin q) × (P → Fin q) :=
    { toFun := fun χ => (fun v => χ v.1, fun v => χ v.1)
      invFun := fun fg v => if hv : v ∈ P then fg.2 ⟨v, hv⟩ else fg.1 ⟨v, hv⟩
      left_inv := fun χ => by funext v; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨f, g⟩ => by
        ext v
        · simp [v.2]
        · simp [v.2] }
  -- Helper: check Q and InjOn C depend only on f : R → Fin q
  let extend (f : R → Fin q) (g : P → Fin q) : Fin n → Fin q := e.symm (f, g)
  have hext_out : ∀ f g v (hv : v ∉ P), extend f g v = f ⟨v, hv⟩ := by
    intro f g v hv; simp [extend, e, hv]
  have hext_in : ∀ f g v (hv : v ∈ P), extend f g v = g ⟨v, hv⟩ := by
    intro f g v hv; simp [extend, e, hv]
  let goodF : Finset (R → Fin q) :=
    Finset.univ.filter (fun f =>
      ∃ g0 : P → Fin q, Q (extend f g0) ∧ Set.InjOn (extend f g0) C)
  have hQ_f : ∀ f g₁ g₂, (Q (extend f g₁) ↔ Q (extend f g₂)) := by
    intro f g₁ g₂
    exact hQ _ _ (fun v hv => by rw [hext_out f g₁ v hv, hext_out f g₂ v hv])
  have hC_f : ∀ f g₁ g₂, (Set.InjOn (extend f g₁) C ↔ Set.InjOn (extend f g₂) C) := by
    intro f g₁ g₂
    have heq : ∀ v ∈ C, extend f g₁ v = extend f g₂ v := fun v hv => by
      have hvP : v ∉ P := Finset.disjoint_left.mp hdisj hv
      rw [hext_out f g₁ v hvP, hext_out f g₂ v hvP]
    constructor <;> intro hinj x hx y hy hxy
    · exact hinj hx hy (by rwa [heq x hx, heq y hy])
    · exact hinj hx hy (by rwa [← heq x hx, ← heq y hy])
  -- Count LHS and RHS by summing over fibers f ∈ goodF
  have hrhs_card : (Finset.univ.filter (fun χ : Fin n → Fin q => Q χ ∧ Set.InjOn χ C)).card =
      goodF.card * q ^ P.card := by
    have hbij : (Finset.univ.filter (fun χ : Fin n → Fin q => Q χ ∧ Set.InjOn χ C)).card =
        (goodF ×ˢ (Finset.univ : Finset (P → Fin q))).card := by
      refine Finset.card_bij (fun χ _ => e χ) ?_ ?_ ?_
      · intro χ hχ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e χ).2, ?_⟩,
          Finset.mem_univ _⟩
        change Q (e.symm (e χ)) ∧ Set.InjOn (e.symm (e χ)) C
        simpa using hχ
      · intro χ₁ _ χ₂ _ heq; exact e.injective heq
      · rintro ⟨f, g⟩ hfg
        have hf := (Finset.mem_filter.mp (Finset.mem_product.mp hfg).1).2
        obtain ⟨g0, hQ0, hC0⟩ := hf
        refine ⟨extend f g, ?_, e.apply_symm_apply (f, g)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hQ_f f g0 g).mp hQ0, (hC_f f g0 g).mp hC0⟩
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  -- Count bad extensions g for each fixed f ∈ goodF
  have hlhs_card : (Finset.univ.filter (fun χ : Fin n → Fin q =>
        Q χ ∧ Set.InjOn χ C ∧ ¬ Set.InjOn χ (C ∪ P))).card =
      ∑ f ∈ goodF, (Finset.univ.filter (fun g : P → Fin q => ¬ Set.InjOn (extend f g) (C ∪ P))).card := by
    have hbij : (Finset.univ.filter (fun χ : Fin n → Fin q =>
          Q χ ∧ Set.InjOn χ C ∧ ¬ Set.InjOn χ (C ∪ P))).card =
        (goodF.sigma (fun f => Finset.univ.filter (fun g : P → Fin q =>
          ¬ Set.InjOn (extend f g) (C ∪ P)))).card := by
      refine Finset.card_bij (fun χ _ => ⟨(e χ).1, (e χ).2⟩) ?_ ?_ ?_
      · intro χ hχ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e χ).2, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        · change Q (e.symm (e χ)) ∧ Set.InjOn (e.symm (e χ)) C; simpa using ⟨hχ.1, hχ.2.1⟩
        · change ¬ Set.InjOn (e.symm (e χ)) (C ∪ P); simpa using hχ.2.2
      · intro χ₁ _ χ₂ _ heq
        apply e.injective
        exact Prod.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.mk.inj heq).2)
      · rintro ⟨f, g⟩ hfg
        rw [Finset.mem_sigma] at hfg
        obtain ⟨g0, hQ0, hC0⟩ := (Finset.mem_filter.mp hfg.1).2
        have hnot := (Finset.mem_filter.mp hfg.2).2
        refine ⟨extend f g, ?_, by simp [extend]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(hQ_f f g0 g).mp hQ0, (hC_f f g0 g).mp hC0, hnot⟩
    rw [hbij, Finset.card_sigma]
  rw [hlhs_card, hrhs_card, Finset.sum_mul]
  calc ∑ f ∈ goodF, (Finset.univ.filter (fun g : P → Fin q =>
          ¬ Set.InjOn (extend f g) (C ∪ P))).card * q
      ≤ ∑ _f ∈ goodF, (ℓ ^ 2 * q ^ P.card) := by
        refine Finset.sum_le_sum fun f hf => ?_
        obtain ⟨g0, _, hC0⟩ := (Finset.mem_filter.mp hf).2
        -- Image of C under f
        let imC : Finset (Fin q) := C.image (extend f g0)
        have himC_card : imC.card = C.card := Finset.card_image_of_injOn hC0
        let avail : Finset (Fin q) := Finset.univ \ imC
        have havail_card : avail.card = q - C.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, himC_card]
        -- Any embedding P ↪ avail yields a good extension g!
        have hgood_ge : (q - C.card).descFactorial P.card ≤
            (Finset.univ.filter (fun g : P → Fin q => Set.InjOn (extend f g) (C ∪ P))).card := by
          have hcard_emb : Fintype.card (P ↪ avail) = (q - C.card).descFactorial P.card := by
            rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, havail_card]
          rw [← hcard_emb, ← Finset.card_univ]
          refine Finset.card_le_card_of_injOn (fun (φ : P ↪ avail) (v : P) => (φ v).1) ?_ ?_
          · intro φ _
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            intro x hx y hy hxy
            have hC_ext : ∀ v ∈ C, extend f (fun u => (φ u).1) v = extend f g0 v := fun v hv => by
              have hvP : v ∉ P := Finset.disjoint_left.mp hdisj hv
              rw [hext_out f _ v hvP, hext_out f g0 v hvP]
            simp only [Set.mem_union, Finset.mem_coe] at hx hy
            rcases hx with hxC | hxP <;> rcases hy with hyC | hyP
            · rw [hC_ext x hxC, hC_ext y hyC] at hxy
              exact hC0 hxC hyC hxy
            · rw [hC_ext x hxC, hext_in f _ y hyP] at hxy
              have hmem : (φ ⟨y, hyP⟩).1 ∈ imC := hxy ▸ Finset.mem_image_of_mem _ hxC
              exact ((Finset.mem_sdiff.mp (φ ⟨y, hyP⟩).2).2 hmem).elim
            · rw [hext_in f _ x hxP, hC_ext y hyC] at hxy
              have hmem : (φ ⟨x, hxP⟩).1 ∈ imC := hxy.symm ▸ Finset.mem_image_of_mem _ hyC
              exact ((Finset.mem_sdiff.mp (φ ⟨x, hxP⟩).2).2 hmem).elim
            · rw [hext_in f _ x hxP, hext_in f _ y hyP] at hxy
              have := φ.injective (Subtype.ext hxy)
              exact congrArg Subtype.val this
          · intro φ₁ _ φ₂ _ heq
            apply Function.Embedding.ext
            intro v
            exact Subtype.ext (congrFun heq v)
        have htot : (Finset.univ.filter (fun g : P → Fin q => ¬ Set.InjOn (extend f g) (C ∪ P))).card +
            (Finset.univ.filter (fun g : P → Fin q => Set.InjOn (extend f g) (C ∪ P))).card = q ^ P.card := by
          rw [add_comm, Finset.card_filter_add_card_filter_not]
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        have hbad_le : (Finset.univ.filter (fun g : P → Fin q => ¬ Set.InjOn (extend f g) (C ∪ P))).card ≤
            q ^ P.card - (q - ℓ) ^ P.card := by
          have h1 : (q - ℓ) ^ P.card ≤ (q - C.card).descFactorial P.card := by
            calc (q - ℓ) ^ P.card
                ≤ (q - C.card - P.card) ^ P.card := Nat.pow_le_pow_left (by omega) _
              _ ≤ (q - C.card).descFactorial P.card := pow_le_descFactorial _ _
          omega
        calc (Finset.univ.filter (fun g : P → Fin q => ¬ Set.InjOn (extend f g) (C ∪ P))).card * q
            ≤ (q ^ P.card - (q - ℓ) ^ P.card) * q := Nat.mul_le_mul_right q hbad_le
          _ ≤ P.card * (q - (q - ℓ)) * q ^ P.card := pow_sub_pow_mul_le q (q - ℓ) P.card (by omega)
          _ ≤ ℓ ^ 2 * q ^ P.card := by
              apply Nat.mul_le_mul_right
              have hP : P.card ≤ ℓ := by omega
              have hq : q - (q - ℓ) = ℓ := by omega
              rw [hq, sq]
              exact Nat.mul_le_mul_right ℓ hP
    _ = goodF.card * (ℓ ^ 2 * q ^ P.card) := by simp
    _ = ℓ ^ 2 * (goodF.card * q ^ P.card) := by ring

/-- Negative error of a single sunflower plucking step: `Bad(G).card * q ^ G.card ≤ (ℓ ^ 2) ^ G.card * q ^ n`. -/
private theorem sunflower_pluck_neg_bound {n q ℓ : ℕ} (hℓq : ℓ ≤ q)
    (C : Finset (Fin n)) (G : Finset (Finset (Fin n)))
    (hGsize : ∀ A ∈ G, A.card ≤ ℓ)
    (hGC : ∀ A ∈ G, C ⊆ A)
    (hGdisj : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint (A \ C) (B \ C)) :
    (Finset.univ.filter (fun χ : Fin n → Fin q =>
      Set.InjOn χ C ∧ ∀ A ∈ G, ¬ Set.InjOn χ A)).card * q ^ G.card ≤
    (ℓ ^ 2) ^ G.card * q ^ n := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero, mul_one, one_mul, Finset.notMem_empty,
      false_implies, implies_true, and_true]
    calc (Finset.univ.filter (fun χ : Fin n → Fin q => Set.InjOn χ C)).card
        ≤ (Finset.univ : Finset (Fin n → Fin q)).card := Finset.card_filter_le _ _
      _ = q ^ n := by simp
  | @insert A G' hAG' ih =>
    have hG'size : ∀ B ∈ G', B.card ≤ ℓ := fun B hB => hGsize B (Finset.mem_insert_of_mem hB)
    have hG'C : ∀ B ∈ G', C ⊆ B := fun B hB => hGC B (Finset.mem_insert_of_mem hB)
    have hG'disj : ∀ B₁ ∈ G', ∀ B₂ ∈ G', B₁ ≠ B₂ → Disjoint (B₁ \ C) (B₂ \ C) :=
      fun B₁ h1 B₂ h2 hne => hGdisj B₁ (Finset.mem_insert_of_mem h1) B₂ (Finset.mem_insert_of_mem h2) hne
    have ih' := ih hG'size hG'C hG'disj
    let P := A \ C
    have hAC : C ⊆ A := hGC A (Finset.mem_insert_self A G')
    have hCP_eq : C ∪ P = A := Finset.union_sdiff_of_subset hAC
    have hdisjCP : Disjoint C P := Finset.disjoint_sdiff
    have hCP_le : C.card + P.card ≤ ℓ := by
      rw [← Finset.card_union_of_disjoint hdisjCP, hCP_eq]
      exact hGsize A (Finset.mem_insert_self A G')
    let Q : (Fin n → Fin q) → Prop := fun χ => ∀ B ∈ G', ¬ Set.InjOn χ B
    have hQind : ∀ χ₁ χ₂ : Fin n → Fin q, (∀ v, v ∉ P → χ₁ v = χ₂ v) → (Q χ₁ ↔ Q χ₂) := by
      intro χ₁ χ₂ hagree
      have hB_eq : ∀ B ∈ G', ∀ v ∈ B, χ₁ v = χ₂ v := by
        intro B hB v hv
        apply hagree v
        intro hvP
        have hvC : v ∉ C := (Finset.mem_sdiff.mp hvP).2
        have hvB : v ∈ B \ C := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
        have hne : A ≠ B := fun h => hAG' (h ▸ hB)
        exact Finset.disjoint_left.mp (hGdisj A (Finset.mem_insert_self A G') B (Finset.mem_insert_of_mem hB) hne) hvP hvB
      constructor <;> intro h B hB hinj
      · exact h B hB (fun x hx y hy hxy => hinj hx hy (by rwa [← hB_eq B hB x hx, ← hB_eq B hB y hy]))
      · exact h B hB (fun x hx y hy hxy => hinj hx hy (by rwa [hB_eq B hB x hx, hB_eq B hB y hy]))
    have hstep := single_petal_neg_bound C P hdisjCP hCP_le hℓq Q hQind
    have hfilt_eq : Finset.univ.filter (fun χ : Fin n → Fin q =>
        Set.InjOn χ C ∧ ∀ B ∈ insert A G', ¬ Set.InjOn χ B) =
      Finset.univ.filter (fun χ : Fin n → Fin q =>
        Q χ ∧ Set.InjOn χ C ∧ ¬ Set.InjOn χ (C ∪ P)) := by
      ext χ
      have hCP_coe : (↑C ∪ ↑P : Set (Fin n)) = ↑A := by rw [← Finset.coe_union, hCP_eq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        forall_eq_or_imp, Q, hCP_coe]
      exact ⟨fun ⟨hC, hA, hG'⟩ => ⟨hG', hC, hA⟩, fun ⟨hG', hC, hA⟩ => ⟨hC, hA, hG'⟩⟩
    have hfilt_prev : Finset.univ.filter (fun χ : Fin n → Fin q => Q χ ∧ Set.InjOn χ C) =
      Finset.univ.filter (fun χ : Fin n → Fin q => Set.InjOn χ C ∧ ∀ B ∈ G', ¬ Set.InjOn χ B) := by
      ext χ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q]; tauto
    rw [hfilt_eq, Finset.card_insert_of_notMem hAG', pow_succ, pow_succ]
    rw [hfilt_prev] at hstep
    calc (Finset.univ.filter (fun χ : Fin n → Fin q => Q χ ∧ Set.InjOn χ C ∧ ¬ Set.InjOn χ (C ∪ P))).card *
            (q ^ G'.card * q)
        = ((Finset.univ.filter (fun χ : Fin n → Fin q => Q χ ∧ Set.InjOn χ C ∧ ¬ Set.InjOn χ (C ∪ P))).card * q) *
            q ^ G'.card := by ring
      _ ≤ (ℓ ^ 2 * (Finset.univ.filter (fun χ : Fin n → Fin q => Set.InjOn χ C ∧ ∀ B ∈ G', ¬ Set.InjOn χ B)).card) *
            q ^ G'.card := Nat.mul_le_mul_right _ hstep
      _ = ℓ ^ 2 * ((Finset.univ.filter (fun χ : Fin n → Fin q => Set.InjOn χ C ∧ ∀ B ∈ G', ¬ Set.InjOn χ B)).card *
            q ^ G'.card) := by ring
      _ ≤ ℓ ^ 2 * ((ℓ ^ 2) ^ G'.card * q ^ n) := Nat.mul_le_mul_left _ ih'
      _ = (ℓ ^ 2) ^ G'.card * ℓ ^ 2 * q ^ n := by ring

/-- Acceptance lower bound on `negGraph`: any single set `A` of size `≤ ℓ` is accepted by
at least half of all `(k-1)`-colorings when `2 * ℓ ^ 2 ≤ k - 1`. -/
private theorem single_set_neg_accept {n q ℓ : ℕ} (A : Finset (Fin n))
    (hA : A.card ≤ ℓ) (h2 : 2 * ℓ ^ 2 ≤ q) (hq : 0 < q) :
    q ^ n ≤ 2 * (Finset.univ.filter (fun χ : Fin n → Fin q => Set.InjOn χ A)).card := by
  classical
  have hℓq : ℓ ≤ q := by nlinarith
  have h1 := single_petal_neg_bound (n := n) (q := q) (ℓ := ℓ) ∅ A (Finset.disjoint_empty_left A)
    (by simpa using hA) hℓq (fun _ => True) (fun _ _ _ => Iff.rfl)
  have hbad : (Finset.univ.filter (fun χ : Fin n → Fin q => ¬ Set.InjOn χ A)).card * q ≤
      ℓ ^ 2 * q ^ n := by
    have hL : (Finset.univ.filter (fun χ : Fin n → Fin q =>
        True ∧ Set.InjOn χ (∅ : Finset (Fin n)) ∧ ¬ Set.InjOn χ (↑(∅ : Finset (Fin n)) ∪ ↑A))).card =
        (Finset.univ.filter (fun χ : Fin n → Fin q => ¬ Set.InjOn χ A)).card := by
      congr 1; ext χ; simp [Set.injOn_empty]
    have hR : (Finset.univ.filter (fun χ : Fin n → Fin q =>
        True ∧ Set.InjOn χ (∅ : Finset (Fin n)))).card = q ^ n := by
      have : Finset.univ.filter (fun χ : Fin n → Fin q => True ∧ Set.InjOn χ (∅ : Finset (Fin n))) =
          Finset.univ := by ext χ; simp [Set.injOn_empty]
      rw [this]; simp
    rw [hL, hR] at h1
    exact h1
  have h2bad : 2 * (Finset.univ.filter (fun χ : Fin n → Fin q => ¬ Set.InjOn χ A)).card ≤ q ^ n := by
    have hmul : (2 * (Finset.univ.filter (fun χ : Fin n → Fin q => ¬ Set.InjOn χ A)).card) * q ≤
        q ^ n * q := by
      calc (2 * (Finset.univ.filter (fun χ : Fin n → Fin q => ¬ Set.InjOn χ A)).card) * q
          = 2 * ((Finset.univ.filter (fun χ : Fin n → Fin q => ¬ Set.InjOn χ A)).card * q) := by ring
        _ ≤ 2 * (ℓ ^ 2 * q ^ n) := Nat.mul_le_mul_left 2 hbad
        _ = (2 * ℓ ^ 2) * q ^ n := by ring
        _ ≤ q * q ^ n := Nat.mul_le_mul_right _ h2
        _ = q ^ n * q := by ring
    exact Nat.le_of_mul_le_mul_right hmul hq
  have htot : (Finset.univ.filter (fun χ : Fin n → Fin q => Set.InjOn χ A)).card +
      (Finset.univ.filter (fun χ : Fin n → Fin q => ¬ Set.InjOn χ A)).card = q ^ n := by
    rw [Finset.card_filter_add_card_filter_not]; simp
  omega

/-! ## Part 6: Existential Plucking & Gate-by-Gate Circuit Approximation -/

private def GoodFam {n : ℕ} (ℓ p : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, A.card ≤ ℓ) ∧
  (∀ A ∈ F, A = ∅ ∨ 2 ≤ A.card) ∧
  (¬ ∃ G ⊆ F, G.card = p ∧ ∃ C, IsSF G C)

private theorem goodFam_card_le {n ℓ p : ℕ} {F : Finset (Finset (Fin n))}
    (hp : 1 ≤ p) (hF : GoodFam ℓ p F) : F.card ≤ (p - 1) ^ ℓ * ℓ.factorial := by
  by_contra hgt
  push Not at hgt
  exact hF.2.2 (exists_sunflower ℓ p F hp hF.1 hgt)

private theorem exists_pluck {n q ℓ p : ℕ} (hp : 2 ≤ p) (hℓq : ℓ ≤ q) :
    ∀ (m : ℕ) (F : Finset (Finset (Fin n))),
      F.card ≤ m →
      (∀ A ∈ F, A.card ≤ ℓ) →
      (∀ A ∈ F, A = ∅ ∨ 2 ≤ A.card) →
      ∃ F' : Finset (Finset (Fin n)),
        GoodFam ℓ p F' ∧
        (∀ x : Graph n, evalF F x = true → evalF F' x = true) ∧
        (Finset.univ.filter (fun χ : Fin n → Fin q =>
          evalF F' (negGraph χ) = true ∧ evalF F (negGraph χ) = false)).card * q ^ p ≤
        F.card * (ℓ ^ 2) ^ p * q ^ n := by
  intro m
  induction m with
  | zero =>
    intro F hFm hFcard hFnorm
    have hF0 : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hFm)
    subst hF0
    refine ⟨∅, ⟨by simp, by simp, ?_⟩, fun _ h => h, by simp⟩
    rintro ⟨G, hG, hGp, _⟩
    have : G = ∅ := Finset.subset_empty.mp hG
    subst this; simp at hGp; omega
  | succ m ih =>
    intro F hFm hFcard hFnorm
    classical
    by_cases hsf : ∃ G ⊆ F, G.card = p ∧ ∃ C, IsSF G C
    · obtain ⟨G, hGF, hGp, C, hGSF⟩ := hsf
      have hGC : ∀ A ∈ G, C ⊆ A := by
        intro A hA
        obtain ⟨B, hB, hAB⟩ := Finset.exists_mem_ne (show 1 < G.card by omega) A
        rw [← hGSF A hA B hB (Ne.symm hAB)]
        exact Finset.inter_subset_left
      have hGdisj : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint (A \ C) (B \ C) := by
        intro A hA B hB hAB
        rw [Finset.disjoint_left]
        intro x hxA hxB
        have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxA).1, (Finset.mem_sdiff.mp hxB).1⟩
        rw [hGSF A hA B hB hAB] at hxAB
        exact (Finset.mem_sdiff.mp hxA).2 hxAB
      let F1 : Finset (Finset (Fin n)) := insert (normSet C) (F \ G)
      have hF1_card : F1.card + 1 ≤ F.card := by
        have hsd : (F \ G).card = F.card - G.card := Finset.card_sdiff_of_subset hGF
        have hle : F1.card ≤ (F \ G).card + 1 := Finset.card_insert_le _ _
        have hGpF : p ≤ F.card := hGp ▸ Finset.card_le_card hGF
        omega
      have hF1_le : ∀ A ∈ F1, A.card ≤ ℓ := by
        intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hA'
        · obtain ⟨B, hBG⟩ := Finset.card_pos.mp (show 0 < G.card by omega)
          exact le_trans (card_normSet_le C) (le_trans (Finset.card_le_card (hGC B hBG)) (hFcard B (hGF hBG)))
        · exact hFcard A (Finset.mem_sdiff.mp hA').1
      have hF1_norm : ∀ A ∈ F1, A = ∅ ∨ 2 ≤ A.card := by
        intro A hA
        rcases Finset.mem_insert.mp hA with rfl | hA'
        · exact normSet_zero_or_two C
        · exact hFnorm A (Finset.mem_sdiff.mp hA').1
      obtain ⟨F', hF'good, hF'mono, hF'neg⟩ := ih F1 (by omega) hF1_le hF1_norm
      have hstep_mono : ∀ x : Graph n, evalF F x = true → evalF F1 x = true := by
        intro x hx
        unfold evalF at hx ⊢
        rw [decide_eq_true_eq] at hx ⊢
        obtain ⟨A, hAF, hAx⟩ := hx
        by_cases hAG : A ∈ G
        · refine ⟨normSet C, Finset.mem_insert_self _ _, ?_⟩
          rw [indSet_normSet]
          exact indSet_anti (hGC A hAG) x hAx
        · exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hAF, hAG⟩), hAx⟩
      -- Bound negative error of F -> F1
      have hstep_neg : (Finset.univ.filter (fun χ : Fin n → Fin q =>
          evalF F1 (negGraph χ) = true ∧ evalF F (negGraph χ) = false)).card * q ^ p ≤
          (ℓ ^ 2) ^ p * q ^ n := by
        have hsub : (Finset.univ.filter (fun χ : Fin n → Fin q =>
            evalF F1 (negGraph χ) = true ∧ evalF F (negGraph χ) = false)).card ≤
            (Finset.univ.filter (fun χ : Fin n → Fin q =>
              Set.InjOn χ C ∧ ∀ A ∈ G, ¬ Set.InjOn χ A)).card := by
          apply Finset.card_le_card
          intro χ hχ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
          unfold evalF at hχ
          rw [decide_eq_true_eq, decide_eq_false_iff_not] at hχ
          obtain ⟨⟨A, hAF1, hAind⟩, hFfalse⟩ := hχ
          push Not at hFfalse
          have hAeq : A = normSet C := by
            rcases Finset.mem_insert.mp hAF1 with h | h
            · exact h
            · exact (hFfalse A (Finset.mem_sdiff.mp h).1 hAind).elim
          subst hAeq
          rw [indSet_normSet, indSet_negGraph_iff] at hAind
          refine ⟨hAind, fun B hBG hinj => ?_⟩
          exact hFfalse B (hGF hBG) ((indSet_negGraph_iff B χ).mpr hinj)
        have hpb := sunflower_pluck_neg_bound hℓq C G (fun A hA => hFcard A (hGF hA)) hGC hGdisj
        rw [hGp] at hpb
        exact le_trans (Nat.mul_le_mul_right _ hsub) hpb
      -- Combine F -> F1 and F1 -> F'
      have hcomb_sub : (Finset.univ.filter (fun χ : Fin n → Fin q =>
          evalF F' (negGraph χ) = true ∧ evalF F (negGraph χ) = false)).card ≤
          (Finset.univ.filter (fun χ : Fin n → Fin q =>
            evalF F1 (negGraph χ) = true ∧ evalF F (negGraph χ) = false)).card +
          (Finset.univ.filter (fun χ : Fin n → Fin q =>
            evalF F' (negGraph χ) = true ∧ evalF F1 (negGraph χ) = false)).card := by
        calc (Finset.univ.filter (fun χ : Fin n → Fin q =>
                evalF F' (negGraph χ) = true ∧ evalF F (negGraph χ) = false)).card
            ≤ ((Finset.univ.filter (fun χ : Fin n → Fin q =>
                  evalF F1 (negGraph χ) = true ∧ evalF F (negGraph χ) = false)) ∪
               (Finset.univ.filter (fun χ : Fin n → Fin q =>
                  evalF F' (negGraph χ) = true ∧ evalF F1 (negGraph χ) = false))).card := by
              apply Finset.card_le_card
              intro χ hχ
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
              cases h1 : evalF F1 (negGraph χ)
              · exact Or.inr ⟨hχ.1, rfl⟩
              · exact Or.inl ⟨rfl, hχ.2⟩
          _ ≤ _ := Finset.card_union_le _ _
      refine ⟨F', hF'good, fun x hx => hF'mono x (hstep_mono x hx), ?_⟩
      calc (Finset.univ.filter (fun χ : Fin n → Fin q =>
              evalF F' (negGraph χ) = true ∧ evalF F (negGraph χ) = false)).card * q ^ p
          ≤ ((Finset.univ.filter (fun χ : Fin n → Fin q =>
                evalF F1 (negGraph χ) = true ∧ evalF F (negGraph χ) = false)).card +
             (Finset.univ.filter (fun χ : Fin n → Fin q =>
                evalF F' (negGraph χ) = true ∧ evalF F1 (negGraph χ) = false)).card) * q ^ p :=
            Nat.mul_le_mul_right _ hcomb_sub
        _ = (Finset.univ.filter (fun χ : Fin n → Fin q =>
                evalF F1 (negGraph χ) = true ∧ evalF F (negGraph χ) = false)).card * q ^ p +
            (Finset.univ.filter (fun χ : Fin n → Fin q =>
                evalF F' (negGraph χ) = true ∧ evalF F1 (negGraph χ) = false)).card * q ^ p := add_mul _ _ _
        _ ≤ (ℓ ^ 2) ^ p * q ^ n + F1.card * (ℓ ^ 2) ^ p * q ^ n := Nat.add_le_add hstep_neg hF'neg
        _ = (F1.card + 1) * (ℓ ^ 2) ^ p * q ^ n := by ring
        _ ≤ F.card * (ℓ ^ 2) ^ p * q ^ n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF1_card)
    · exact ⟨F, ⟨hFcard, hFnorm, hsf⟩, fun _ h => h, by simp⟩

/-! ## Part 7: Wire evaluation and Gate-by-Gate Circuit Approximation -/

private def approxWire {n : ℕ} (Fs : List (Finset (Finset (Fin n)))) :
    Wire (Fin n × Fin n) → Finset (Finset (Fin n))
  | .const false => ∅
  | .const true => {∅}
  | .input p => if p.1 = p.2 then ∅ else {{p.1, p.2}}
  | .gate i => Fs.getD i ∅

private theorem approxWire_good {n ℓ p : ℕ} (hℓ : 2 ≤ ℓ) (hp : 2 ≤ p)
    (Fs : List (Finset (Finset (Fin n)))) (hFs : ∀ F ∈ Fs, GoodFam ℓ p F)
    (w : Wire (Fin n × Fin n)) : GoodFam ℓ p (approxWire Fs w) := by
  cases w with
  | const b =>
    cases b
    · refine ⟨by simp [approxWire], by simp [approxWire], ?_⟩
      rintro ⟨G, hG, hGp, _⟩
      have : G = ∅ := Finset.subset_empty.mp hG
      subst this; simp at hGp; omega
    · refine ⟨by simp [approxWire], by simp [approxWire], ?_⟩
      rintro ⟨G, hG, hGp, _⟩
      have := Finset.card_le_card hG
      simp [approxWire] at this; omega
  | input e =>
    dsimp [approxWire]
    split_ifs with he
    · refine ⟨by simp, by simp, ?_⟩
      rintro ⟨G, hG, hGp, _⟩
      have : G = ∅ := Finset.subset_empty.mp hG
      subst this; simp at hGp; omega
    · refine ⟨?_, ?_, ?_⟩
      · intro A hA
        rw [Finset.mem_singleton.mp hA, Finset.card_pair he]; exact hℓ
      · intro A hA
        rw [Finset.mem_singleton.mp hA, Finset.card_pair he]; exact Or.inr le_rfl
      · rintro ⟨G, hG, hGp, _⟩
        have := Finset.card_le_card hG
        simp at this; omega
  | gate i =>
    dsimp [approxWire]
    by_cases hi : i < Fs.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hFs _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      refine ⟨by simp, by simp, ?_⟩
      rintro ⟨G, hG, hGp, _⟩
      have : G = ∅ := Finset.subset_empty.mp hG
      subst this; simp at hGp; omega

private theorem approxWire_pos_exact {n : ℕ} (S : Finset (Fin n))
    (Fs : List (Finset (Finset (Fin n)))) (vals : List Bool)
    (hagree : ∀ i, vals.getD i false = true → evalF (Fs.getD i ∅) (posGraph S) = true)
    (w : Wire (Fin n × Fin n)) :
    w.eval (posGraph S) vals = true → evalF (approxWire Fs w) (posGraph S) = true := by
  cases w with
  | const b =>
    cases b <;> simp [Wire.eval, approxWire, evalF, indSet]
  | input e =>
    simp only [Wire.eval, approxWire, posGraph]
    split_ifs with he
    · simp [he]
    · intro h
      simp only [decide_eq_true_eq] at h
      unfold evalF
      rw [decide_eq_true_eq]
      refine ⟨{e.1, e.2}, Finset.mem_singleton_self _, ?_⟩
      apply indSet_posGraph_of_subset
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h.1
      · rw [Finset.mem_singleton.mp hx']; exact h.2.1
  | gate i =>
    exact hagree i

private theorem approxWire_neg_exact {n q : ℕ} (χ : Fin n → Fin q)
    (Fs : List (Finset (Finset (Fin n)))) (vals : List Bool)
    (hagree : ∀ i, evalF (Fs.getD i ∅) (negGraph χ) = true → vals.getD i false = true)
    (w : Wire (Fin n × Fin n)) :
    evalF (approxWire Fs w) (negGraph χ) = true → w.eval (negGraph χ) vals = true := by
  cases w with
  | const b =>
    cases b <;> simp [Wire.eval, approxWire, evalF]
  | input e =>
    simp only [Wire.eval, approxWire, negGraph]
    split_ifs with he
    · simp [evalF]
    · intro h
      unfold evalF at h
      rw [decide_eq_true_eq] at h
      obtain ⟨A, hA, hAind⟩ := h
      rw [Finset.mem_singleton.mp hA] at hAind
      unfold indSet negGraph at hAind
      rw [decide_eq_true_eq] at hAind
      exact hAind e.1 (Finset.mem_insert_self _ _) e.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) he
  | gate i =>
    exact hagree i

private theorem evalGates_append_singleton {α : Type} (x : α → Bool) (gs : List (Gate α)) (g : Gate α) :
    evalGates x (gs ++ [g]) = evalGates x gs ++ [g.eval x (evalGates x gs)] := by
  unfold evalGates
  simp [List.foldl_append]

private theorem evalGates_length {α : Type} (x : α → Bool) (gs : List (Gate α)) :
    (evalGates x gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    simp [evalGates_append_singleton, ih]

private theorem approx_circuit_gates {n k ℓ p : ℕ}
    (hℓ : 2 ≤ ℓ) (hp : 2 ≤ p) (hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n) (hℓq : ℓ ≤ k - 1)
    (hM2 : 2 ≤ (p - 1) ^ ℓ * ℓ.factorial)
    (gs : List (Gate (Fin n × Fin n)))
    (hmono : ∀ g ∈ gs, IsMonoGate g) :
    let M := (p - 1) ^ ℓ * ℓ.factorial
    ∃ Fs : List (Finset (Finset (Fin n))),
      Fs.length = gs.length ∧
      (∀ F ∈ Fs, GoodFam ℓ p F) ∧
      (Finset.univ.filter (fun S : Finset (Fin n) =>
        S.card = k ∧ ∃ i, (evalGates (posGraph S) gs).getD i false = true ∧
          evalF (Fs.getD i ∅) (posGraph S) = false)).card * n ^ (ℓ + 1) ≤
      gs.length * M ^ 2 * n.choose k * k ^ (ℓ + 1) ∧
      (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
        ∃ i, evalF (Fs.getD i ∅) (negGraph χ) = true ∧
          (evalGates (negGraph χ) gs).getD i false = false)).card * (k - 1) ^ p ≤
      gs.length * M ^ 2 * (ℓ ^ 2) ^ p * (k - 1) ^ n := by
  classical
  set M := (p - 1) ^ ℓ * ℓ.factorial
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨[], rfl, by simp, ?_, ?_⟩
    · have hempty : Finset.univ.filter (fun S : Finset (Fin n) =>
          S.card = k ∧ ∃ i, (evalGates (posGraph S) []).getD i false = true ∧
            evalF (([] : List (Finset (Finset (Fin n)))).getD i ∅) (posGraph S) = false) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S _ ⟨_, i, hi, _⟩
        simp [evalGates] at hi
      rw [hempty]; simp
    · have hempty : Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
          ∃ i, evalF (([] : List (Finset (Finset (Fin n)))).getD i ∅) (negGraph χ) = true ∧
            (evalGates (negGraph χ) []).getD i false = false) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro χ _ ⟨i, hi, _⟩
        simp [evalF] at hi
      rw [hempty]; simp
  | append_singleton gs g ih =>
    have hmono_gs : ∀ g' ∈ gs, IsMonoGate g' := fun g' hg' => hmono g' (List.mem_append_left _ hg')
    have hmono_g : IsMonoGate g := hmono g (List.mem_append_right _ (List.mem_singleton_self g))
    obtain ⟨Fs, hFslen, hFsgood, hPosIH, hNegIH⟩ := ih hmono_gs
    -- Construct new family Fnew for gate g
    have hgate : ∃ Fnew : Finset (Finset (Fin n)),
        GoodFam ℓ p Fnew ∧
        (Finset.univ.filter (fun S : Finset (Fin n) =>
          S.card = k ∧
          (∀ i, (evalGates (posGraph S) gs).getD i false = true →
            evalF (Fs.getD i ∅) (posGraph S) = true) ∧
          g.eval (posGraph S) (evalGates (posGraph S) gs) = true ∧
          evalF Fnew (posGraph S) = false)).card * n ^ (ℓ + 1) ≤
        M ^ 2 * n.choose k * k ^ (ℓ + 1) ∧
        (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
          (∀ i, evalF (Fs.getD i ∅) (negGraph χ) = true →
            (evalGates (negGraph χ) gs).getD i false = true) ∧
          evalF Fnew (negGraph χ) = true ∧
          g.eval (negGraph χ) (evalGates (negGraph χ) gs) = false)).card * (k - 1) ^ p ≤
        M ^ 2 * (ℓ ^ 2) ^ p * (k - 1) ^ n := by
      cases g with
      | not _ => exact hmono_g.elim
      | or w₁ w₂ =>
        let F₁ := approxWire Fs w₁
        let F₂ := approxWire Fs w₂
        have h1 : GoodFam ℓ p F₁ := approxWire_good hℓ hp Fs hFsgood w₁
        have h2 : GoodFam ℓ p F₂ := approxWire_good hℓ hp Fs hFsgood w₂
        let Fu := F₁ ∪ F₂
        have hFu_card : Fu.card ≤ M ^ 2 := by
          have hc1 : F₁.card ≤ M := goodFam_card_le (by omega) h1
          have hc2 : F₂.card ≤ M := goodFam_card_le (by omega) h2
          have hu : Fu.card ≤ F₁.card + F₂.card := Finset.card_union_le F₁ F₂
          nlinarith
        obtain ⟨Fnew, hFnew_good, hFnew_mono, hFnew_neg⟩ :=
          exists_pluck (q := k - 1) hp hℓq Fu.card Fu le_rfl
            (fun A hA => by rcases Finset.mem_union.mp hA with h | h; exact h1.1 A h; exact h2.1 A h)
            (fun A hA => by rcases Finset.mem_union.mp hA with h | h; exact h1.2.1 A h; exact h2.2.1 A h)
        refine ⟨Fnew, hFnew_good, ?_, ?_⟩
        · -- Zero positive error for OR gate!
          have hempty : Finset.univ.filter (fun S : Finset (Fin n) =>
              S.card = k ∧
              (∀ i, (evalGates (posGraph S) gs).getD i false = true →
                evalF (Fs.getD i ∅) (posGraph S) = true) ∧
              (Gate.or w₁ w₂).eval (posGraph S) (evalGates (posGraph S) gs) = true ∧
              evalF Fnew (posGraph S) = false) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro S _ ⟨_, hagr, hor, hfalse⟩
            simp only [Gate.eval, Bool.or_eq_true] at hor
            have hFu_true : evalF Fu (posGraph S) = true := by
              unfold evalF at *
              rw [decide_eq_true_eq]
              rcases hor with hw1 | hw2
              · have := approxWire_pos_exact S Fs _ hagr w₁ hw1
                unfold evalF at this; rw [decide_eq_true_eq] at this
                obtain ⟨A, hA, hAx⟩ := this
                exact ⟨A, Finset.mem_union_left _ hA, hAx⟩
              · have := approxWire_pos_exact S Fs _ hagr w₂ hw2
                unfold evalF at this; rw [decide_eq_true_eq] at this
                obtain ⟨A, hA, hAx⟩ := this
                exact ⟨A, Finset.mem_union_right _ hA, hAx⟩
            have := hFnew_mono (posGraph S) hFu_true
            rw [hfalse] at this; cases this
          rw [hempty]; simp
        · -- Negative error of OR gate comes solely from plucking Fu -> Fnew
          have hsub : (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
              (∀ i, evalF (Fs.getD i ∅) (negGraph χ) = true →
                (evalGates (negGraph χ) gs).getD i false = true) ∧
              evalF Fnew (negGraph χ) = true ∧
              (Gate.or w₁ w₂).eval (negGraph χ) (evalGates (negGraph χ) gs) = false)).card ≤
            (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
              evalF Fnew (negGraph χ) = true ∧ evalF Fu (negGraph χ) = false)).card := by
            apply Finset.card_le_card
            intro χ hχ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
            refine ⟨hχ.2.1, ?_⟩
            unfold evalF
            rw [decide_eq_false_iff_not]
            rintro ⟨A, hAFu, hAind⟩
            simp only [Gate.eval, Bool.or_eq_false_iff] at hχ
            rcases Finset.mem_union.mp hAFu with hA1 | hA2
            · have h1t : evalF F₁ (negGraph χ) = true := by
                unfold evalF; rw [decide_eq_true_eq]; exact ⟨A, hA1, hAind⟩
              have := approxWire_neg_exact χ Fs _ hχ.1 w₁ h1t
              rw [hχ.2.2.1] at this; cases this
            · have h2t : evalF F₂ (negGraph χ) = true := by
                unfold evalF; rw [decide_eq_true_eq]; exact ⟨A, hA2, hAind⟩
              have := approxWire_neg_exact χ Fs _ hχ.1 w₂ h2t
              rw [hχ.2.2.2] at this; cases this
          calc _ ≤ (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
                    evalF Fnew (negGraph χ) = true ∧ evalF Fu (negGraph χ) = false)).card * (k - 1) ^ p :=
                Nat.mul_le_mul_right _ hsub
            _ ≤ Fu.card * (ℓ ^ 2) ^ p * (k - 1) ^ n := hFnew_neg
            _ ≤ M ^ 2 * (ℓ ^ 2) ^ p * (k - 1) ^ n :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hFu_card)
      | and w₁ w₂ =>
        let F₁ := approxWire Fs w₁
        let F₂ := approxWire Fs w₂
        have h1 : GoodFam ℓ p F₁ := approxWire_good hℓ hp Fs hFsgood w₁
        have h2 : GoodFam ℓ p F₂ := approxWire_good hℓ hp Fs hFsgood w₂
        let pairs := F₁ ×ˢ F₂
        let smallPairs := pairs.filter (fun ab => (ab.1 ∪ ab.2).card ≤ ℓ)
        let bigPairs := pairs.filter (fun ab => ℓ + 1 ≤ (ab.1 ∪ ab.2).card)
        let Fand : Finset (Finset (Fin n)) := smallPairs.image (fun ab => ab.1 ∪ ab.2)
        have hpairs_card : pairs.card ≤ M ^ 2 := by
          rw [Finset.card_product, sq]
          exact Nat.mul_le_mul (goodFam_card_le (by omega) h1) (goodFam_card_le (by omega) h2)
        have hFand_card : Fand.card ≤ M ^ 2 :=
          le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) hpairs_card)
        have hFand_le : ∀ A ∈ Fand, A.card ≤ ℓ := by
          intro A hA
          obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hA
          exact (Finset.mem_filter.mp hab).2
        have hFand_norm : ∀ A ∈ Fand, A = ∅ ∨ 2 ≤ A.card := by
          intro A hA
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hA
          have ha := (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
          have hb := (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).2
          rcases h1.2.1 a ha with rfl | ha2
          · simpa using h2.2.1 b hb
          · exact Or.inr (le_trans ha2 (Finset.card_le_card Finset.subset_union_left))
        obtain ⟨Fnew, hFnew_good, hFnew_mono, hFnew_neg⟩ :=
          exists_pluck (q := k - 1) hp hℓq Fand.card Fand le_rfl hFand_le hFand_norm
        refine ⟨Fnew, hFnew_good, ?_, ?_⟩
        · -- Positive error of AND gate: only from bigPairs!
          have hsub : (Finset.univ.filter (fun S : Finset (Fin n) =>
              S.card = k ∧
              (∀ i, (evalGates (posGraph S) gs).getD i false = true →
                evalF (Fs.getD i ∅) (posGraph S) = true) ∧
              (Gate.and w₁ w₂).eval (posGraph S) (evalGates (posGraph S) gs) = true ∧
              evalF Fnew (posGraph S) = false)).card ≤
            (bigPairs.biUnion (fun ab =>
              Finset.univ.filter (fun S : Finset (Fin n) => S.card = k ∧ (ab.1 ∪ ab.2) ⊆ S))).card := by
            apply Finset.card_le_card
            intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            simp only [Gate.eval, Bool.and_eq_true] at hS
            have hf1 := approxWire_pos_exact S Fs _ hS.2.1 w₁ hS.2.2.1.1
            have hf2 := approxWire_pos_exact S Fs _ hS.2.1 w₂ hS.2.2.1.2
            unfold evalF at hf1 hf2
            rw [decide_eq_true_eq] at hf1 hf2
            obtain ⟨a, ha, hai⟩ := hf1
            obtain ⟨b, hb, hbi⟩ := hf2
            have haS : a ⊆ S := (indSet_posGraph_iff_subset (h1.2.1 a ha)).mp hai
            have hbS : b ⊆ S := (indSet_posGraph_iff_subset (h2.2.1 b hb)).mp hbi
            have habS : a ∪ b ⊆ S := Finset.union_subset haS hbS
            have hbig : ℓ + 1 ≤ (a ∪ b).card := by
              by_contra hle
              have hle' : (a ∪ b).card ≤ ℓ := by omega
              have hmem : a ∪ b ∈ Fand :=
                Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hle'⟩, rfl⟩
              have hFandt : evalF Fand (posGraph S) = true := by
                unfold evalF; rw [decide_eq_true_eq]
                exact ⟨a ∪ b, hmem, indSet_posGraph_of_subset habS⟩
              have := hFnew_mono (posGraph S) hFandt
              rw [hS.2.2.2] at this; cases this
            exact Finset.mem_biUnion.mpr ⟨(a, b),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hbig⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.1, habS⟩⟩
          calc _ ≤ (bigPairs.biUnion (fun ab =>
                    Finset.univ.filter (fun S : Finset (Fin n) => S.card = k ∧ (ab.1 ∪ ab.2) ⊆ S))).card *
                      n ^ (ℓ + 1) := Nat.mul_le_mul_right _ hsub
            _ ≤ (∑ ab ∈ bigPairs, (Finset.univ.filter (fun S : Finset (Fin n) =>
                  S.card = k ∧ (ab.1 ∪ ab.2) ⊆ S)).card) * n ^ (ℓ + 1) :=
                Nat.mul_le_mul_right _ Finset.card_biUnion_le
            _ = ∑ ab ∈ bigPairs, (Finset.univ.filter (fun S : Finset (Fin n) =>
                  S.card = k ∧ (ab.1 ∪ ab.2) ⊆ S)).card * n ^ (ℓ + 1) := Finset.sum_mul _ _ _
            _ ≤ ∑ _ab ∈ bigPairs, (n.choose k * k ^ (ℓ + 1)) := by
                refine Finset.sum_le_sum fun ab hab => ?_
                exact card_ksubsets_superset_le (ab.1 ∪ ab.2) (Finset.mem_filter.mp hab).2 hℓk hkn
            _ = bigPairs.card * (n.choose k * k ^ (ℓ + 1)) := by simp
            _ ≤ M ^ 2 * (n.choose k * k ^ (ℓ + 1)) :=
                Nat.mul_le_mul_right _ (le_trans (Finset.card_filter_le _ _) hpairs_card)
            _ = M ^ 2 * n.choose k * k ^ (ℓ + 1) := by ring
        · -- Negative error of AND gate: only from plucking Fand -> Fnew!
          have hsub : (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
              (∀ i, evalF (Fs.getD i ∅) (negGraph χ) = true →
                (evalGates (negGraph χ) gs).getD i false = true) ∧
              evalF Fnew (negGraph χ) = true ∧
              (Gate.and w₁ w₂).eval (negGraph χ) (evalGates (negGraph χ) gs) = false)).card ≤
            (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
              evalF Fnew (negGraph χ) = true ∧ evalF Fand (negGraph χ) = false)).card := by
            apply Finset.card_le_card
            intro χ hχ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
            refine ⟨hχ.2.1, ?_⟩
            unfold evalF
            rw [decide_eq_false_iff_not]
            rintro ⟨A, hAFand, hAind⟩
            obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hAFand
            have ha := (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
            have hb := (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).2
            have ha_t : evalF F₁ (negGraph χ) = true := by
              unfold evalF; rw [decide_eq_true_eq]
              exact ⟨a, ha, indSet_anti Finset.subset_union_left _ hAind⟩
            have hb_t : evalF F₂ (negGraph χ) = true := by
              unfold evalF; rw [decide_eq_true_eq]
              exact ⟨b, hb, indSet_anti Finset.subset_union_right _ hAind⟩
            have hw1 := approxWire_neg_exact χ Fs _ hχ.1 w₁ ha_t
            have hw2 := approxWire_neg_exact χ Fs _ hχ.1 w₂ hb_t
            simp only [Gate.eval, hw1, hw2, Bool.and_self] at hχ
            cases hχ.2.2
          calc _ ≤ (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
                    evalF Fnew (negGraph χ) = true ∧ evalF Fand (negGraph χ) = false)).card * (k - 1) ^ p :=
                Nat.mul_le_mul_right _ hsub
            _ ≤ Fand.card * (ℓ ^ 2) ^ p * (k - 1) ^ n := hFnew_neg
            _ ≤ M ^ 2 * (ℓ ^ 2) ^ p * (k - 1) ^ n :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hFand_card)
    obtain ⟨Fnew, hFnew_good, hPosNew, hNegNew⟩ := hgate
    refine ⟨Fs ++ [Fnew], by simp [hFslen], ?_, ?_, ?_⟩
    · intro F hF
      rcases List.mem_append.mp hF with h | h
      · exact hFsgood F h
      · rw [List.mem_singleton.mp h]; exact hFnew_good
    · -- Combine positive error sets
      have hsub : (Finset.univ.filter (fun S : Finset (Fin n) =>
          S.card = k ∧ ∃ i, (evalGates (posGraph S) (gs ++ [g])).getD i false = true ∧
            evalF ((Fs ++ [Fnew]).getD i ∅) (posGraph S) = false)).card ≤
        (Finset.univ.filter (fun S : Finset (Fin n) =>
          S.card = k ∧ ∃ i, (evalGates (posGraph S) gs).getD i false = true ∧
            evalF (Fs.getD i ∅) (posGraph S) = false)).card +
        (Finset.univ.filter (fun S : Finset (Fin n) =>
          S.card = k ∧
          (∀ i, (evalGates (posGraph S) gs).getD i false = true →
            evalF (Fs.getD i ∅) (posGraph S) = true) ∧
          g.eval (posGraph S) (evalGates (posGraph S) gs) = true ∧
          evalF Fnew (posGraph S) = false)).card := by
        calc _ ≤ ((Finset.univ.filter (fun S : Finset (Fin n) =>
                    S.card = k ∧ ∃ i, (evalGates (posGraph S) gs).getD i false = true ∧
                      evalF (Fs.getD i ∅) (posGraph S) = false)) ∪
                  (Finset.univ.filter (fun S : Finset (Fin n) =>
                    S.card = k ∧
                    (∀ i, (evalGates (posGraph S) gs).getD i false = true →
                      evalF (Fs.getD i ∅) (posGraph S) = true) ∧
                    g.eval (posGraph S) (evalGates (posGraph S) gs) = true ∧
                    evalF Fnew (posGraph S) = false))).card := by
              apply Finset.card_le_card
              intro S hS
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
              by_cases hprev : ∃ i, (evalGates (posGraph S) gs).getD i false = true ∧
                  evalF (Fs.getD i ∅) (posGraph S) = false
              · exact Or.inl ⟨hS.1, hprev⟩
              · right
                have hagr : ∀ i, (evalGates (posGraph S) gs).getD i false = true →
                    evalF (Fs.getD i ∅) (posGraph S) = true := by
                  intro i hi
                  cases hf : evalF (Fs.getD i ∅) (posGraph S)
                  · exact (hprev ⟨i, hi, hf⟩).elim
                  · rfl
                obtain ⟨i, hi_eval, hi_f⟩ := hS.2
                rw [evalGates_append_singleton] at hi_eval
                have hlen := evalGates_length (posGraph S) gs
                by_cases hlt : i < gs.length
                · have h1 : (evalGates (posGraph S) gs ++ [g.eval (posGraph S) (evalGates (posGraph S) gs)]).getD i false =
                      (evalGates (posGraph S) gs).getD i false := by
                    rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
                        List.getElem_append_left (by omega),
                        List.getD_eq_getElem _ _ (by omega)]
                  have h2 : (Fs ++ [Fnew]).getD i ∅ = Fs.getD i ∅ := by
                    rw [List.getD_eq_getElem _ _ (by simp [hFslen]; omega),
                        List.getElem_append_left (by omega),
                        List.getD_eq_getElem _ _ (by omega)]
                  rw [h1] at hi_eval; rw [h2] at hi_f
                  exact (hprev ⟨i, hi_eval, hi_f⟩).elim
                · by_cases heq : i = gs.length
                  · subst heq
                    have h1 : (evalGates (posGraph S) gs ++ [g.eval (posGraph S) (evalGates (posGraph S) gs)]).getD gs.length false =
                        g.eval (posGraph S) (evalGates (posGraph S) gs) := by
                      rw [List.getD_eq_getElem _ _ (by simp [hlen])]
                      simp [List.getElem_append_right, hlen]
                    have h2 : (Fs ++ [Fnew]).getD gs.length ∅ = Fnew := by
                      rw [List.getD_eq_getElem _ _ (by simp [hFslen])]
                      simp [List.getElem_append_right, hFslen]
                    rw [h1] at hi_eval; rw [h2] at hi_f
                    exact ⟨hS.1, hagr, hi_eval, hi_f⟩
                  · have hgt : (evalGates (posGraph S) gs ++ [g.eval (posGraph S) (evalGates (posGraph S) gs)]).length ≤ i := by
                      simp [hlen]; omega
                    rw [List.getD_eq_default _ _ hgt] at hi_eval
                    cases hi_eval
          _ ≤ _ := Finset.card_union_le _ _
      rw [List.length_append, List.length_singleton]
      calc _ ≤ (_ + _) * n ^ (ℓ + 1) := Nat.mul_le_mul_right _ hsub
        _ = _ * n ^ (ℓ + 1) + _ * n ^ (ℓ + 1) := add_mul _ _ _
        _ ≤ gs.length * M ^ 2 * n.choose k * k ^ (ℓ + 1) + M ^ 2 * n.choose k * k ^ (ℓ + 1) :=
            Nat.add_le_add hPosIH hPosNew
        _ = (gs.length + 1) * M ^ 2 * n.choose k * k ^ (ℓ + 1) := by ring
    · -- Combine negative error sets
      have hsub : (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
          ∃ i, evalF ((Fs ++ [Fnew]).getD i ∅) (negGraph χ) = true ∧
            (evalGates (negGraph χ) (gs ++ [g])).getD i false = false)).card ≤
        (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
          ∃ i, evalF (Fs.getD i ∅) (negGraph χ) = true ∧
            (evalGates (negGraph χ) gs).getD i false = false)).card +
        (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
          (∀ i, evalF (Fs.getD i ∅) (negGraph χ) = true →
            (evalGates (negGraph χ) gs).getD i false = true) ∧
          evalF Fnew (negGraph χ) = true ∧
          g.eval (negGraph χ) (evalGates (negGraph χ) gs) = false)).card := by
        calc _ ≤ ((Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
                    ∃ i, evalF (Fs.getD i ∅) (negGraph χ) = true ∧
                      (evalGates (negGraph χ) gs).getD i false = false)) ∪
                  (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
                    (∀ i, evalF (Fs.getD i ∅) (negGraph χ) = true →
                      (evalGates (negGraph χ) gs).getD i false = true) ∧
                    evalF Fnew (negGraph χ) = true ∧
                    g.eval (negGraph χ) (evalGates (negGraph χ) gs) = false))).card := by
              apply Finset.card_le_card
              intro χ hχ
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
              by_cases hprev : ∃ i, evalF (Fs.getD i ∅) (negGraph χ) = true ∧
                  (evalGates (negGraph χ) gs).getD i false = false
              · exact Or.inl hprev
              · right
                have hagr : ∀ i, evalF (Fs.getD i ∅) (negGraph χ) = true →
                    (evalGates (negGraph χ) gs).getD i false = true := by
                  intro i hi
                  cases hv : (evalGates (negGraph χ) gs).getD i false
                  · exact (hprev ⟨i, hi, hv⟩).elim
                  · rfl
                obtain ⟨i, hi_f, hi_eval⟩ := hχ
                rw [evalGates_append_singleton] at hi_eval
                have hlen := evalGates_length (negGraph χ) gs
                by_cases hlt : i < gs.length
                · have h1 : (evalGates (negGraph χ) gs ++ [g.eval (negGraph χ) (evalGates (negGraph χ) gs)]).getD i false =
                      (evalGates (negGraph χ) gs).getD i false := by
                    rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega),
                        List.getElem_append_left (by omega),
                        List.getD_eq_getElem _ _ (by omega)]
                  have h2 : (Fs ++ [Fnew]).getD i ∅ = Fs.getD i ∅ := by
                    rw [List.getD_eq_getElem _ _ (by simp [hFslen]; omega),
                        List.getElem_append_left (by omega),
                        List.getD_eq_getElem _ _ (by omega)]
                  rw [h1] at hi_eval; rw [h2] at hi_f
                  exact (hprev ⟨i, hi_f, hi_eval⟩).elim
                · by_cases heq : i = gs.length
                  · subst heq
                    have h1 : (evalGates (negGraph χ) gs ++ [g.eval (negGraph χ) (evalGates (negGraph χ) gs)]).getD gs.length false =
                        g.eval (negGraph χ) (evalGates (negGraph χ) gs) := by
                      rw [List.getD_eq_getElem _ _ (by simp [hlen])]
                      simp [List.getElem_append_right, hlen]
                    have h2 : (Fs ++ [Fnew]).getD gs.length ∅ = Fnew := by
                      rw [List.getD_eq_getElem _ _ (by simp [hFslen])]
                      simp [List.getElem_append_right, hFslen]
                    rw [h1] at hi_eval; rw [h2] at hi_f
                    exact ⟨hagr, hi_f, hi_eval⟩
                  · have hgt : (Fs ++ [Fnew]).length ≤ i := by simp [hFslen]; omega
                    rw [List.getD_eq_default _ _ hgt] at hi_f
                    simp [evalF] at hi_f
          _ ≤ _ := Finset.card_union_le _ _
      rw [List.length_append, List.length_singleton]
      calc _ ≤ (_ + _) * (k - 1) ^ p := Nat.mul_le_mul_right _ hsub
        _ = _ * (k - 1) ^ p + _ * (k - 1) ^ p := add_mul _ _ _
        _ ≤ gs.length * M ^ 2 * (ℓ ^ 2) ^ p * (k - 1) ^ n + M ^ 2 * (ℓ ^ 2) ^ p * (k - 1) ^ n :=
            Nat.add_le_add hNegIH hNegNew
        _ = (gs.length + 1) * M ^ 2 * (ℓ ^ 2) ^ p * (k - 1) ^ n := by ring

/-! ## Part 8: Main Theorem (`RamseyLB.clique_mono_superpoly`) -/

theorem main_superpoly (c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (C : Circuit (Fin n × Fin n)), IsMonoCircuit C →
      (∀ x : Graph n, C.eval x = CliqueFun (Nat.sqrt (Nat.sqrt n)) n x) →
        n ^ c < C.size := by
  classical
  let ℓ : ℕ := 2 * c + 2
  let p : ℕ := 4 * c + 5
  let M : ℕ := (p - 1) ^ ℓ * ℓ.factorial
  have hℓ : 2 ≤ ℓ := by omega
  have hp : 2 ≤ p := by omega
  have hM2 : 2 ≤ M := by
    have h1 : 2 ≤ (p - 1) ^ ℓ := le_trans (by omega : 2 ≤ 4 ^ 2)
      (le_trans (Nat.pow_le_pow_left (by omega : 4 ≤ p - 1) 2) (Nat.pow_le_pow_right (by omega) hℓ))
    have h2 : 1 ≤ ℓ.factorial := Nat.factorial_pos ℓ
    exact le_trans h1 (Nat.le_mul_of_pos_right _ h2)
  let K0 : ℕ := max (2 * ℓ ^ 2 + 2) (2 * 16 ^ c * M ^ 2 * (ℓ ^ 2) ^ p + M + 2)
  refine ⟨K0 ^ 4 + 1, ?_⟩
  intro n hn C hmono heval
  let k : ℕ := Nat.sqrt (Nat.sqrt n)
  have hk_ge : K0 ≤ k := by
    have h1 : K0 ^ 2 ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]
      have : K0 ^ 2 * K0 ^ 2 = K0 ^ 4 := by ring
      omega
    exact Nat.le_sqrt.mpr (by rw [← sq]; exact h1)
  have hk4_le : k ^ 4 ≤ n := by
    have h1 : k * k ≤ Nat.sqrt n := Nat.sqrt_le (Nat.sqrt n)
    have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h3 : (k * k) * (k * k) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul h1 h1
    have h4 : k ^ 4 = (k * k) * (k * k) := by ring
    omega
  have hn_lt : n < (k + 1) ^ 4 := by
    have h1 : Nat.sqrt n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (Nat.sqrt n)
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h3 : Nat.sqrt n + 1 ≤ (k + 1) * (k + 1) := by omega
    have h4 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ ((k + 1) * (k + 1)) * ((k + 1) * (k + 1)) :=
      Nat.mul_le_mul h3 h3
    have h5 : (k + 1) ^ 4 = ((k + 1) * (k + 1)) * ((k + 1) * (k + 1)) := by ring
    omega
  have hℓk : ℓ + 1 ≤ k := by
    have : 2 * ℓ ^ 2 + 2 ≤ K0 := le_max_left _ _
    nlinarith
  have hkn : k ≤ n := by
    have h1 : 1 ≤ k := by omega
    have h2 : k ≤ k ^ 4 := le_self_pow₀ h1 (by omega)
    omega
  have h2ℓq : 2 * ℓ ^ 2 ≤ k - 1 := by
    have : 2 * ℓ ^ 2 + 2 ≤ K0 := le_max_left _ _
    omega
  have hℓq : ℓ ≤ k - 1 := by nlinarith
  have hqpos : 0 < k - 1 := by nlinarith
  have hk1 : 1 ≤ k := by omega
  obtain ⟨Fs, hFslen, hFsgood, hPosBound, hNegBound⟩ :=
    approx_circuit_gates hℓ hp hℓk hkn hℓq hM2 C.gates hmono
  let Fout := approxWire Fs C.output
  have hFout_good : GoodFam ℓ p Fout := approxWire_good hℓ hp Fs hFsgood C.output
  by_contra hle_size
  push Not at hle_size
  change C.gates.length ≤ n ^ c at hle_size
  by_cases hEmpty : Fout = ∅
  · -- Case A: Fout = ∅ -> every k-clique S must suffer a positive error!
    have hall_pos : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)).card ≤
        (Finset.univ.filter (fun S : Finset (Fin n) =>
          S.card = k ∧ ∃ i, (evalGates (posGraph S) C.gates).getD i false = true ∧
            evalF (Fs.getD i ∅) (posGraph S) = false)).card := by
      apply Finset.card_le_card
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      refine ⟨hS, ?_⟩
      by_contra hnoerr
      push Not at hnoerr
      have hagr : ∀ i, (evalGates (posGraph S) C.gates).getD i false = true →
          evalF (Fs.getD i ∅) (posGraph S) = true := by
        intro i hi
        cases hf : evalF (Fs.getD i ∅) (posGraph S)
        · exact (hnoerr i hi hf).elim
        · rfl
      have hCe : C.eval (posGraph S) = true := by
        rw [heval (posGraph S)]; exact cliqueFun_posGraph hS
      have hFt := approxWire_pos_exact S Fs _ hagr C.output hCe
      change evalF Fout (posGraph S) = true at hFt
      rw [hEmpty] at hFt
      simp [evalF] at hFt
    have hcard_k : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)).card = n.choose k := by
      have : Finset.univ.filter (fun S : Finset (Fin n) => S.card = k) =
          (Finset.univ : Finset (Fin n)).powersetCard k := by
        ext S; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard_k] at hall_pos
    have hbound1 : n.choose k * n ^ (ℓ + 1) ≤
        n.choose k * (C.gates.length * M ^ 2 * k ^ (ℓ + 1)) := by
      calc n.choose k * n ^ (ℓ + 1)
          ≤ _ * n ^ (ℓ + 1) := Nat.mul_le_mul_right _ hall_pos
        _ ≤ C.gates.length * M ^ 2 * n.choose k * k ^ (ℓ + 1) := hPosBound
        _ = n.choose k * (C.gates.length * M ^ 2 * k ^ (ℓ + 1)) := by ring
    have hch_pos : 0 < n.choose k := Nat.choose_pos hkn
    have hbound2 : n ^ (ℓ + 1) ≤ C.gates.length * M ^ 2 * k ^ (ℓ + 1) :=
      Nat.le_of_mul_le_mul_left hbound1 hch_pos
    have hbound3 : n ^ (4 * (ℓ + 1)) ≤ (C.gates.length * M ^ 2) ^ 4 * n ^ (ℓ + 1) := by
      calc n ^ (4 * (ℓ + 1))
          = (n ^ (ℓ + 1)) ^ 4 := by rw [← pow_mul, mul_comm]
        _ ≤ (C.gates.length * M ^ 2 * k ^ (ℓ + 1)) ^ 4 := Nat.pow_le_pow_left hbound2 4
        _ = (C.gates.length * M ^ 2) ^ 4 * (k ^ 4) ^ (ℓ + 1) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (ℓ + 1) 4]
        _ ≤ (C.gates.length * M ^ 2) ^ 4 * n ^ (ℓ + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk4_le (ℓ + 1))
    have hnpos : 0 < n ^ (ℓ + 1) := Nat.pow_pos (by omega)
    have hbound4 : n ^ (3 * (ℓ + 1)) ≤ (C.gates.length * M ^ 2) ^ 4 := by
      have hsplit : n ^ (4 * (ℓ + 1)) = n ^ (3 * (ℓ + 1)) * n ^ (ℓ + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit] at hbound3
      exact Nat.le_of_mul_le_mul_right hbound3 hnpos
    have hbound5 : n ^ (6 * c + 9) ≤ n ^ (4 * c) * M ^ 8 := by
      have h3l : 3 * (ℓ + 1) = 6 * c + 9 := by omega
      rw [h3l] at hbound4
      calc n ^ (6 * c + 9)
          ≤ (C.gates.length * M ^ 2) ^ 4 := hbound4
        _ ≤ (n ^ c * M ^ 2) ^ 4 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hle_size) 4
        _ = n ^ (4 * c) * M ^ 8 := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    have hnc_pos : 0 < n ^ (4 * c) := Nat.pow_pos (by omega)
    have hbound6 : n ^ (2 * c + 9) ≤ M ^ 8 := by
      have hsplit : n ^ (6 * c + 9) = n ^ (4 * c) * n ^ (2 * c + 9) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit] at hbound5
      exact Nat.le_of_mul_le_mul_left hbound5 hnc_pos
    have hMn : M < n := by
      have h1 : M + 2 ≤ K0 := le_trans (by omega) (le_max_right _ _)
      have h2 : K0 ≤ n := by
        have : K0 ≤ K0 ^ 4 := le_self_pow₀ (by omega) (by omega)
        omega
      omega
    have hlt : M ^ 8 < n ^ (2 * c + 9) := by
      calc M ^ 8 < n ^ 8 := Nat.pow_lt_pow_left hMn (by omega)
        _ ≤ n ^ (2 * c + 9) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · -- Case B: Fout ≠ ∅ -> pick A ∈ Fout, at least half of all colorings suffer a negative error!
    obtain ⟨A, hAFout⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hAcard : A.card ≤ ℓ := hFout_good.1 A hAFout
    have hhalf := single_set_neg_accept A hAcard h2ℓq hqpos
    have hall_neg : (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) => Set.InjOn χ A)).card ≤
        (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
          ∃ i, evalF (Fs.getD i ∅) (negGraph χ) = true ∧
            (evalGates (negGraph χ) C.gates).getD i false = false)).card := by
      apply Finset.card_le_card
      intro χ hχ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
      by_contra hnoerr
      push Not at hnoerr
      have hagr : ∀ i, evalF (Fs.getD i ∅) (negGraph χ) = true →
          (evalGates (negGraph χ) C.gates).getD i false = true := by
        intro i hi
        cases hv : (evalGates (negGraph χ) C.gates).getD i false
        · exact (hnoerr i hi hv).elim
        · rfl
      have hFout_t : evalF Fout (negGraph χ) = true := by
        unfold evalF; rw [decide_eq_true_eq]
        exact ⟨A, hAFout, (indSet_negGraph_iff A χ).mpr hχ⟩
      have hCt : C.eval (negGraph χ) = true := approxWire_neg_exact χ Fs _ hagr C.output hFout_t
      rw [heval (negGraph χ), cliqueFun_negGraph hk1 χ] at hCt
      cases hCt
    have hbound1 : (k - 1) ^ n * (k - 1) ^ p ≤
        (k - 1) ^ n * (2 * C.gates.length * M ^ 2 * (ℓ ^ 2) ^ p) := by
      calc (k - 1) ^ n * (k - 1) ^ p
          ≤ (2 * (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) => Set.InjOn χ A)).card) *
              (k - 1) ^ p := Nat.mul_le_mul_right _ hhalf
        _ ≤ (2 * (Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
              ∃ i, evalF (Fs.getD i ∅) (negGraph χ) = true ∧
                (evalGates (negGraph χ) C.gates).getD i false = false)).card) *
              (k - 1) ^ p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hall_neg)
        _ = 2 * ((Finset.univ.filter (fun χ : Fin n → Fin (k - 1) =>
              ∃ i, evalF (Fs.getD i ∅) (negGraph χ) = true ∧
                (evalGates (negGraph χ) C.gates).getD i false = false)).card * (k - 1) ^ p) := by ring
        _ ≤ 2 * (C.gates.length * M ^ 2 * (ℓ ^ 2) ^ p * (k - 1) ^ n) := Nat.mul_le_mul_left 2 hNegBound
        _ = (k - 1) ^ n * (2 * C.gates.length * M ^ 2 * (ℓ ^ 2) ^ p) := by ring
    have hqn_pos : 0 < (k - 1) ^ n := Nat.pow_pos hqpos
    have hbound2 : (k - 1) ^ p ≤ 2 * C.gates.length * M ^ 2 * (ℓ ^ 2) ^ p :=
      Nat.le_of_mul_le_mul_left hbound1 hqn_pos
    have hn_le_q4 : n ≤ 16 * (k - 1) ^ 4 := by
      have hk12 : k + 1 ≤ 2 * (k - 1) := by omega
      have h1 : (k + 1) ^ 4 ≤ (2 * (k - 1)) ^ 4 := Nat.pow_le_pow_left hk12 4
      have h2 : (2 * (k - 1)) ^ 4 = 16 * (k - 1) ^ 4 := by ring
      omega
    have hnc_le : n ^ c ≤ 16 ^ c * (k - 1) ^ (4 * c) := by
      calc n ^ c
          ≤ (16 * (k - 1) ^ 4) ^ c := Nat.pow_le_pow_left hn_le_q4 c
        _ = 16 ^ c * (k - 1) ^ (4 * c) := by rw [mul_pow, ← pow_mul]
    have hbound3 : (k - 1) ^ (4 * c + 5) ≤ (k - 1) ^ (4 * c) * (2 * 16 ^ c * M ^ 2 * (ℓ ^ 2) ^ p) := by
      calc (k - 1) ^ (4 * c + 5)
          ≤ 2 * C.gates.length * M ^ 2 * (ℓ ^ 2) ^ p := hbound2
        _ ≤ 2 * n ^ c * M ^ 2 * (ℓ ^ 2) ^ p :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hle_size))
        _ ≤ 2 * (16 ^ c * (k - 1) ^ (4 * c)) * M ^ 2 * (ℓ ^ 2) ^ p :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hnc_le))
        _ = (k - 1) ^ (4 * c) * (2 * 16 ^ c * M ^ 2 * (ℓ ^ 2) ^ p) := by ring
    have hq4c_pos : 0 < (k - 1) ^ (4 * c) := Nat.pow_pos hqpos
    have hbound4 : (k - 1) ^ 5 ≤ 2 * 16 ^ c * M ^ 2 * (ℓ ^ 2) ^ p := by
      have hsplit : (k - 1) ^ (4 * c + 5) = (k - 1) ^ (4 * c) * (k - 1) ^ 5 := by rw [pow_add]
      rw [hsplit] at hbound3
      exact Nat.le_of_mul_le_mul_left hbound3 hq4c_pos
    have hbig : 2 * 16 ^ c * M ^ 2 * (ℓ ^ 2) ^ p < k - 1 := by
      have : 2 * 16 ^ c * M ^ 2 * (ℓ ^ 2) ^ p + M + 2 ≤ K0 := le_max_right _ _
      omega
    have hpow : k - 1 ≤ (k - 1) ^ 5 := le_self_pow₀ (by omega) (by omega)
    omega

end RamseyLBSuperpolyProof

theorem solution (c : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (C : NaturalProofs.Circuit (Fin n × Fin n)), RamseyLB.IsMonoCircuit C →
      (∀ x : RamseyLB.Graph n, C.eval x = RamseyLB.CliqueFun (Nat.sqrt (Nat.sqrt n)) n x) →
        n ^ c < C.size :=
  RamseyLBSuperpolyProof.main_superpoly c
