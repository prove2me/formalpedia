-- Prove2me | solution 1 for AuctionMatroidInt.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:27:28.256191+00:00
-- url     : https://prove2.me/submissions/0161da9b-8c60-4cee-b7dd-1eb9f3af4ca2

import Mathlib
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_ba.hex_dc.Def_AuctionMatroidInt_QueryTree
import Definitions.hex_38.hex_0b.Def_AuctionMatroidInt_IsMaxBase
import Definitions.hex_29.hex_a8.Def_AuctionMatroidInt_maxBaseWeight
import Definitions.hex_62.hex_98.Def_AuctionMatroidInt_roundUp
import Theorems.hex_52.hex_0c.Thm_CombOpt_MatroidPolytope_isMaxWeightIndep_iff

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Basic

open CombOpt.MatroidPolytope

variable {α : Type*} [DecidableEq α]

/-- Any independent subset of `A` extends to a basis of `A`. -/
lemma exists_basis_extend [Fintype α] (I : Finset α → Prop) (A J : Finset α) (hJ : I J)
    (hJA : J ⊆ A) : ∃ B, IsBasisOf I A B ∧ J ⊆ B := by
  classical
  let C : Finset (Finset α) := A.powerset.filter (fun J' => J ⊆ J' ∧ I J')
  have hne : C.Nonempty := ⟨J, by simp [C, hJA, hJ]⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image C Finset.card hne
  simp only [C, Finset.mem_filter, Finset.mem_powerset] at hB
  refine ⟨B, ⟨hB.1, hB.2.2, ?_⟩, hB.2.1⟩
  intro J' hBJ' hJ'A hJ'
  have : J' ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hJ'A, hB.2.1.trans hBJ', hJ'⟩
  have := hmax J' this
  exact (Finset.eq_of_subset_of_card_le hBJ' this).symm

end AuctionMatroidInt.Dev.Basic
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Conv

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma weight_swap (c : α → ℝ) (X : Finset α) (a b : α) (ha : a ∉ X) (hb : b ∈ X) :
    weight c ((insert a X).erase b) = weight c X + c a - c b := by
  have hab : a ≠ b := fun h => ha (h ▸ hb)
  unfold weight
  rw [Finset.erase_insert_of_ne hab, Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h)),
    Finset.sum_erase_eq_sub hb]
  ring

end AuctionMatroidInt.Dev.Conv
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L51

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma maxBaseWeight_le (I : Finset α → Prop) (hne : ∃ B, IsBasisOf I Finset.univ B) (q : α → ℝ)
    (c : ℝ) (h : ∀ B, IsBasisOf I Finset.univ B → weight q B ≤ c) : maxBaseWeight I q ≤ c := by
  unfold maxBaseWeight
  split_ifs with hn
  · exact Finset.sup'_le _ _ (fun b hb => h b (by simpa using hb))
  · exfalso; apply hn
    obtain ⟨B, hB⟩ := hne
    exact ⟨B, by simpa using hB⟩

lemma le_maxBaseWeight (I : Finset α → Prop) (q : α → ℝ) (B : Finset α)
    (hB : IsBasisOf I Finset.univ B) : weight q B ≤ maxBaseWeight I q := by
  unfold maxBaseWeight
  rw [dif_pos ⟨B, by simpa using hB⟩]
  exact Finset.le_sup' (f := weight q) (by simpa using hB)

lemma maxBaseWeight_eq (I : Finset α → Prop) (q : α → ℝ) (Z : Finset α)
    (hZ : IsMaxBase I q Z) : maxBaseWeight I q = weight q Z :=
  le_antisymm (maxBaseWeight_le I ⟨Z, hZ.1⟩ q _ hZ.2) (le_maxBaseWeight I q Z hZ.1)

/-- An independent set of the size of a base is a base. -/
lemma isBasis_of_indep_card (I : Finset α → Prop) (hI : IsMatroid I) (Z X : Finset α)
    (hZ : IsBasisOf I Finset.univ Z) (hX : I X) (hc : Z.card ≤ X.card) :
    IsBasisOf I Finset.univ X := by
  obtain ⟨B, hB, hXB⟩ := exists_basis_extend I Finset.univ X hX (Finset.subset_univ _)
  have h1 := hI.2 _ _ _ hB hZ
  have : X = B := Finset.eq_of_subset_of_card_le hXB (by omega)
  exact this ▸ hB

lemma lambda_nonneg (ε : ℝ) (hε : 0 < ε) (x : ℝ) (h : InLambda ε x) : 0 ≤ x := by
  rcases h with rfl | ⟨k, rfl⟩
  · exact le_rfl
  · exact (zpow_pos (by linarith) k).le

lemma lambda_two (ε : ℝ) (hε : 0 < ε) (a b : ℝ) (ha : InLambda ε a) (hb : InLambda ε b)
    (hab : a < b) : a ≤ b / (1 + ε) := by
  have h1 : (1 : ℝ) < 1 + ε := by linarith
  have hpos : (0 : ℝ) < 1 + ε := by linarith
  rcases hb with rfl | ⟨m, rfl⟩
  · have := lambda_nonneg ε hε a ha; linarith
  · rcases ha with rfl | ⟨k, rfl⟩
    · exact div_nonneg (zpow_pos hpos m).le hpos.le
    · have hkm : k < m := (zpow_lt_zpow_iff_right₀ h1).mp hab
      have : (1 + ε) ^ k ≤ (1 + ε) ^ (m - 1) := zpow_le_zpow_right₀ h1.le (by omega)
      calc (1 + ε) ^ k ≤ (1 + ε) ^ (m - 1) := this
        _ = (1 + ε) ^ m / (1 + ε) := by
          rw [zpow_sub₀ hpos.ne', zpow_one]

end AuctionMatroidInt.Dev.L51

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv
  AuctionMatroidInt.Dev.L51

theorem chk_lemma_5_1 {α : Type*} [Fintype α] [DecidableEq α] (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (I : Finset α → Prop) (hI : CombOpt.MatroidPolytope.IsMatroid I) (q q' : α → ℝ)
    (hq : ∀ e, InLambda ε (q e)) (hq' : ∀ e, InLambda ε (q' e)) (Y : Finset α)
    (hY : ∃ B, IsMaxBase I q B ∧ Y ⊆ B)
    (H1 : ∀ e, q' e ≤ q e)
    (H2 : ∀ e, e ∉ Y → (∃ B, IsMaxBase I q B ∧ insert e Y ⊆ B) → q' e ≤ q e / (1 + ε)) :
    maxBaseWeight I q' - CombOpt.MatroidPolytope.weight q Y ≤
      1 / (1 + ε) * (maxBaseWeight I q - CombOpt.MatroidPolytope.weight q Y) := by
  classical
  obtain ⟨Z, hZ, hYZ⟩ := hY
  have hpos : (0 : ℝ) < 1 + ε := by linarith
  let qh : α → ℝ := fun e => if e ∈ Y then q e else if e ∈ Z then q e / (1 + ε) else q' e
  have hqq : ∀ e, q' e ≤ qh e := by
    intro e
    by_cases hY' : e ∈ Y
    · simp only [qh, hY', if_true]; exact H1 e
    · by_cases hZ' : e ∈ Z
      · simp only [qh, hY', hZ', if_true, if_false]
        refine H2 e hY' ⟨Z, hZ, ?_⟩
        exact Finset.insert_subset hZ' hYZ
      · simp only [qh, hY', hZ', if_false]; exact le_rfl
  have hqh_nonneg : ∀ e ∈ Z, 0 ≤ qh e := by
    intro e he
    have h0 := lambda_nonneg ε hε _ (hq e)
    by_cases hY' : e ∈ Y
    · simp only [qh, hY', if_true]; exact h0
    · simp only [qh, hY', he, if_true, if_false]; exact div_nonneg h0 hpos.le
  -- the weight of qh on Z
  have hsplit := Finset.sum_sdiff (f := q) hYZ
  have hwZ : weight qh Z = weight q Y + (weight q Z - weight q Y) / (1 + ε) := by
    unfold weight at *
    rw [← Finset.sum_sdiff hYZ (f := qh)]
    have h1 : ∑ x ∈ Y, qh x = ∑ x ∈ Y, q x :=
      Finset.sum_congr rfl (fun x hx => by simp [qh, hx])
    have h2 : ∑ x ∈ Z \ Y, qh x = ∑ x ∈ Z \ Y, q x / (1 + ε) :=
      Finset.sum_congr rfl (fun x hx => by
        have := Finset.mem_sdiff.mp hx
        simp [qh, this.1, this.2])
    rw [h1, h2, ← Finset.sum_div, ← hsplit]
    ring
  -- Z is a qh-maximum independent set
  have hZi : I Z := hZ.1.2.1
  have hmax : IsMaxWeightIndep I qh Z := by
    rw [CombOpt.MatroidPolytope.isMaxWeightIndep_iff I hI qh Z hZi]
    refine ⟨hqh_nonneg, ?_, ?_⟩
    · intro e heZ hins
      exact absurd (hZ.1.2.2 _ (Finset.subset_insert _ _) (Finset.subset_univ _) hins ▸
        Finset.mem_insert_self e Z) heZ
    · intro e f heZ hfZ hswap
      have hcard : ((insert e Z).erase f).card = Z.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hfZ),
          Finset.card_insert_of_notMem heZ]; simp
      have hbase := isBasis_of_indep_card I hI Z _ hZ.1 hswap (by omega)
      have hw := weight_swap q Z e f heZ hfZ
      have hqef : q e ≤ q f := by have := hZ.2 _ hbase; linarith
      have hqe : qh e = q' e := by
        have : e ∉ Y := fun h => heZ (hYZ h)
        simp [qh, this, heZ]
      have hqe' := H1 e
      by_cases hfY : f ∈ Y
      · have : qh f = q f := by simp [qh, hfY]
        rw [hqe, this]; linarith
      · have hqf : qh f = q f / (1 + ε) := by simp [qh, hfY, hfZ]
        rcases lt_or_eq_of_le hqef with hlt | heq
        · have := lambda_two ε hε _ _ (hq e) (hq f) hlt
          rw [hqe, hqf]; linarith
        · have hmaxb : IsMaxBase I q ((insert e Z).erase f) := by
            refine ⟨hbase, fun B' hB' => ?_⟩
            have := hZ.2 B' hB'
            linarith
          have hsub : insert e Y ⊆ (insert e Z).erase f := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact Finset.mem_erase.mpr ⟨fun h => heZ (h ▸ hfZ), Finset.mem_insert_self _ _⟩
            · exact Finset.mem_erase.mpr ⟨fun h => hfY (h ▸ hx),
                Finset.mem_insert_of_mem (hYZ hx)⟩
          have := H2 e (fun h => heZ (hYZ h)) ⟨_, hmaxb, hsub⟩
          rw [hqe, hqf, ← heq]; exact this
  -- conclude
  have hle : maxBaseWeight I q' ≤ weight qh Z := by
    refine maxBaseWeight_le I ⟨Z, hZ.1⟩ q' _ (fun B hB => ?_)
    have h1 : weight q' B ≤ weight qh B :=
      Finset.sum_le_sum (fun x _ => hqq x)
    exact h1.trans (hmax.2 B hB.2.1)
  rw [hwZ] at hle
  have : maxBaseWeight I q' - weight q Y ≤ (weight q Z - weight q Y) / (1 + ε) := by linarith
  rw [maxBaseWeight_eq I q Z hZ]
  calc maxBaseWeight I q' - weight q Y ≤ (weight q Z - weight q Y) / (1 + ε) := this
    _ = 1 / (1 + ε) * (weight q Z - weight q Y) := by ring

end AuctionMatroidInt
end

theorem solution : type_of% @AuctionMatroidInt.chk_lemma_5_1 := @AuctionMatroidInt.chk_lemma_5_1
