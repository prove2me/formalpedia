-- Prove2me | solution 1 for SPGT.S14.maximal_cube_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:21:45.174485+00:00
-- url     : https://prove2.me/submissions/88a75a39-db6f-46ca-a72f-43632eb9cfb2

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Theorems.hex_61.hex_92.Thm_SPGT_S14_crst_14_1
import Theorems.hex_9d.hex_f8.Thm_SPGT_S14_crst_14_2
import Theorems.hex_55.hex_41.Thm_SPGT_S14_claim_14_3_2
import Theorems.hex_39.hex_b7.Thm_SPGT_S14_claim_14_3_4
import Theorems.hex_45.hex_40.Thm_SPGT_S14_claim_14_3_4_cd
import Theorems.hex_4b.hex_3a.Thm_SPGT_Tools_lemma_4_2
import Theorems.hex_d0.hex_fd.Thm_SPGT_Tools_bsp_compl
open StrongPerfectGraph.Main SPGT SPGT.S14
namespace S14M
variable {V : Type*}
theorem berge_compl {G : SimpleGraph V} (hB : IsBerge G) : IsBerge Gᶜ :=
  ⟨hB.2, by simpa [compl_compl] using hB.1⟩
theorem nadj_of_cadj {G : SimpleGraph V} {x y : V} (h : Gᶜ.Adj x y) : ¬ G.Adj x y :=
  ((SimpleGraph.compl_adj G x y).1 h).2
theorem ncadj_of_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : ¬ Gᶜ.Adj x y :=
  fun h' => ((SimpleGraph.compl_adj G x y).1 h').2 h
theorem cadj_of {G : SimpleGraph V} {x y : V} (hne : x ≠ y) (h : ¬ G.Adj x y) : Gᶜ.Adj x y :=
  (SimpleGraph.compl_adj G x y).2 ⟨hne, h⟩
theorem adj_of_ncadj {G : SimpleGraph V} {x y : V} (hne : x ≠ y) (h : ¬ Gᶜ.Adj x y) :
    G.Adj x y := by
  by_contra h'; exact h (cadj_of hne h')
theorem ne_of_disj {A B : Set V} (h : Disjoint A B) {x y : V} (hx : x ∈ A) (hy : y ∈ B) :
    x ≠ y := fun e => Set.disjoint_left.1 h hx (e ▸ hy)
theorem square_swap {G : SimpleGraph V} {A B : Set V} {a1 b1 b2 a2 : V}
    (h : IsSquare G A B a1 b1 b2 a2) : IsSquare G B A b1 a1 a2 b2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h3, h4, h1, h2, h5.symm, h8.symm, h7.symm, h6.symm, h10, h9⟩
theorem square_mono {G : SimpleGraph V} {A B A' B' : Set V} (hA : A ⊆ A') (hB : B ⊆ B')
    {a1 b1 b2 a2 : V} (h : IsSquare G A B a1 b1 b2 a2) : IsSquare G A' B' a1 b1 b2 a2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨hA h1, hA h2, hB h3, hB h4, h5⟩
theorem sqconn_swap {G : SimpleGraph V} {A B : Set V} (h : IsSquareConnected G A B) :
    IsSquareConnected G B A := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h2, h1, ?_, ?_⟩
  · intro X hX hne hc
    obtain ⟨a1, b1, b2, a2, hs, hb1, hb2⟩ := h4 X hX hne hc
    exact ⟨b1, a1, a2, b2, square_swap hs, hb1, hb2⟩
  · intro X hX hne hc
    obtain ⟨a1, b1, b2, a2, hs, ha1, ha2⟩ := h3 X hX hne hc
    exact ⟨b1, a1, a2, b2, square_swap hs, ha1, ha2⟩
theorem cube_swap {G : SimpleGraph V} {A B C D : Set V} (h : IsCube G A B C D) :
    IsCube G B A D C := by
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := h
  exact ⟨nB, nA, nD, nC, dAB.symm, dBD, dBC, dAD, dAC, dCD.symm, cBD, cAC, aBC, aAD,
    sqconn_swap sAB, sqconn_swap sCD⟩
theorem cube_compl {G : SimpleGraph V} {A B C D : Set V} (h : IsCube G A B C D) :
    IsCube Gᶜ C D B A := by
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := h
  refine ⟨nC, nD, nB, nA, dCD, dBC.symm, dAC.symm, dBD.symm, dAD.symm, dAB.symm, ?_, ?_, ?_, ?_,
    sCD, by rw [compl_compl]; exact sqconn_swap sAB⟩
  · intro c hc b hb
    exact cadj_of (ne_of_disj dBC.symm hc hb) (fun e => aBC b hb c hc e.symm)
  · intro d hd a ha
    exact cadj_of (ne_of_disj dAD.symm hd ha) (fun e => aAD a ha d hd e.symm)
  · intro c hc a ha
    exact ncadj_of_adj (cAC a ha c hc).symm
  · intro d hd b hb
    exact ncadj_of_adj (cBD b hb d hd).symm
theorem maxcube_swap {G : SimpleGraph V} {A B C D : Set V} (h : IsMaximalCube G A B C D) :
    IsMaximalCube G B A D C := by
  refine ⟨cube_swap h.1, fun P Q R S hc h1 h2 h3 h4 => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := h.2 Q P S R (cube_swap hc) h2 h1 h4 h3
  exact ⟨e2, e1, e4, e3⟩
theorem maxcube_compl {G : SimpleGraph V} {A B C D : Set V} (h : IsMaximalCube G A B C D) :
    IsMaximalCube Gᶜ C D B A := by
  refine ⟨cube_compl h.1, fun P Q R S hc h1 h2 h3 h4 => ?_⟩
  have hc' := cube_compl hc
  rw [compl_compl] at hc'
  obtain ⟨e1, e2, e3, e4⟩ := h.2 S R P Q (cube_swap hc') h4 h3 h1 h2
  exact ⟨e3, e4, e2, e1⟩
theorem sq_exists {G : SimpleGraph V} {A B : Set V} (h : IsSquareConnected G A B) :
    ∃ a1 b1 b2 a2, IsSquare G A B a1 b1 b2 a2 := by
  obtain ⟨⟨x, hx, y, hy, hxy⟩, -, h3, -⟩ := h
  obtain ⟨a1, b1, b2, a2, hs, -⟩ := h3 {x} (by simpa using hx) (by simp)
    ⟨y, hy, by simpa using hxy.symm⟩
  exact ⟨a1, b1, b2, a2, hs⟩
theorem adj_AB {G : SimpleGraph V} {A B C D : Set V} (h : IsCube G A B C D) :
    ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  obtain ⟨a1, b1, b2, a2, hs⟩ := sq_exists h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨a1, hs.1, b1, hs.2.2.1, hs.2.2.2.2.1⟩
theorem adj_CD {G : SimpleGraph V} {A B C D : Set V} (h : IsCube G A B C D) :
    ∃ c ∈ C, ∃ d ∈ D, G.Adj c d := by
  obtain ⟨c1, d1, d2, c2, hs⟩ := sq_exists h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨c1, hs.1, d2, hs.2.2.2.1,
    adj_of_ncadj (ne_of_disj h.2.2.2.2.2.2.2.2.2.1 hs.1 hs.2.2.2.1) hs.2.2.2.2.2.2.2.2.1⟩
theorem disj6 {G : SimpleGraph V} {A B C D : Set V} (hK : IsCube G A B C D) (x : V) :
    (x ∈ A → x ∉ B) ∧ (x ∈ A → x ∉ C) ∧ (x ∈ A → x ∉ D) ∧ (x ∈ B → x ∉ C) ∧
      (x ∈ B → x ∉ D) ∧ (x ∈ C → x ∉ D) := by
  obtain ⟨-, -, -, -, dAB, dAC, dAD, dBC, dBD, dCD, -⟩ := hK
  exact ⟨fun h => Set.disjoint_left.1 dAB h, fun h => Set.disjoint_left.1 dAC h,
    fun h => Set.disjoint_left.1 dAD h, fun h => Set.disjoint_left.1 dBC h,
    fun h => Set.disjoint_left.1 dBD h, fun h => Set.disjoint_left.1 dCD h⟩
theorem f5_compl {G : SimpleGraph V} (h : F5 G) : F5 Gᶜ :=
  ⟨⟨berge_compl h.1.1, h.1.2.2, by rw [compl_compl]; exact h.1.2.1⟩, h.2.2,
    by rw [compl_compl]; exact h.2.1⟩
section transfer
variable {G : SimpleGraph V} {A B C D : Set V}
theorem minC_maj (hK : IsCube G A B C D) (X X' : Set V)
    (hc : ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → (x ∈ X' ↔ x ∉ X))
    (hX' : ∀ x ∈ X', x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D)
    (h : MinorShape Gᶜ C D B A X') : MajorShape G A B C D X := by
  obtain ⟨h1, h2⟩ := h
  have gen : ∀ (S T : Set V), (∀ x, x ∈ S → x ∈ T → False) →
      (∀ x ∈ S, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → X' ⊆ T → S ⊆ X := by
    intro S T hST hSK hT x hx
    by_contra hn
    exact hST x hx (hT ((hc x (hSK x hx)).2 hn))
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h | h | h
    · left
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
    · right; left
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
    · right; right; left
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
    · right; right; right
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
  · rintro x ⟨hxAD, hxX⟩ y ⟨hyBC, hyX⟩ hxy
    have hxK : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by
      rcases hxAD with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    have hyK : y ∈ A ∨ y ∈ B ∨ y ∈ C ∨ y ∈ D := by
      rcases hyBC with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    have hx' := (hc x hxK).2 hxX
    have hy' := (hc y hyK).2 hyX
    have hyCB : y ∈ C ∪ B := by
      rcases hyBC with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hxDA : x ∈ D ∪ A := by
      rcases hxAD with h | h
      · exact Or.inr h
      · exact Or.inl h
    exact nadj_of_cadj (h2 y ⟨hy', hyCB⟩ x ⟨hx', hxDA⟩) hxy.symm
theorem maj_minC (hK : IsCube G A B C D) (X X' : Set V)
    (hc : ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → (x ∈ X' ↔ x ∉ X))
    (hX' : ∀ x ∈ X', x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D)
    (h : MajorShape G A B C D X) : MinorShape Gᶜ C D B A X' := by
  obtain ⟨h1, h2⟩ := h
  have gen : ∀ (S T : Set V), (∀ x, x ∈ X' → x ∉ S → x ∈ T) → S ⊆ X → X' ⊆ T := by
    intro S T hST hS x hx
    exact hST x hx (fun h => ((hc x (hX' x hx)).1 hx) (hS h))
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h | h | h
    · left
      exact gen _ _ (fun x hx hxS => by
        have := hX' x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
    · right; left
      exact gen _ _ (fun x hx hxS => by
        have := hX' x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
    · right; right; left
      exact gen _ _ (fun x hx hxS => by
        have := hX' x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
    · right; right; right
      exact gen _ _ (fun x hx hxS => by
        have := hX' x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
  · rintro x ⟨hx, hxCB⟩ y ⟨hy, hyDA⟩
    have hxX := (hc x (hX' x hx)).1 hx
    have hyX := (hc y (hX' y hy)).1 hy
    have hxBC : x ∈ B ∪ C := by
      rcases hxCB with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hyAD : y ∈ A ∪ D := by
      rcases hyDA with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hne : x ≠ y := by
      rintro rfl
      have := disj6 hK x
      simp only [Set.mem_union] at hxBC hyAD
      tauto
    exact cadj_of hne (fun e => h2 y ⟨hyAD, hyX⟩ x ⟨hxBC, hxX⟩ e.symm)
theorem min_majC (hK : IsCube G A B C D) (X X' : Set V)
    (hc : ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → (x ∈ X' ↔ x ∉ X))
    (hX : ∀ x ∈ X, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D)
    (h : MinorShape G A B C D X) : MajorShape Gᶜ C D B A X' := by
  obtain ⟨h1, h2⟩ := h
  have gen : ∀ (S T : Set V), (∀ x, x ∈ S → x ∈ T → False) →
      (∀ x ∈ S, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → X ⊆ T → S ⊆ X' := by
    intro S T hST hSK hT x hx
    exact (hc x (hSK x hx)).2 (fun h => hST x hx (hT h))
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h | h | h
    · left
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
    · right; left
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
    · right; right; right
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
    · right; right; left
      exact gen _ _ (fun x hx hx' => by
        have := disj6 hK x; simp only [Set.mem_union] at hx hx'; tauto)
        (fun x hx => by simp only [Set.mem_union] at hx; tauto) h
  · rintro x ⟨hxCA, hxX'⟩ y ⟨hyDB, hyX'⟩ hxy
    have hxK : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by
      rcases hxCA with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h
    have hyK : y ∈ A ∨ y ∈ B ∨ y ∈ C ∨ y ∈ D := by
      rcases hyDB with h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
    have hxX : x ∈ X := by by_contra h; exact hxX' ((hc x hxK).2 h)
    have hyX : y ∈ X := by by_contra h; exact hyX' ((hc y hyK).2 h)
    have hxAC : x ∈ A ∪ C := by
      rcases hxCA with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hyBD : y ∈ B ∪ D := by
      rcases hyDB with h | h
      · exact Or.inr h
      · exact Or.inl h
    exact nadj_of_cadj hxy (h2 x ⟨hxX, hxAC⟩ y ⟨hyX, hyBD⟩)
theorem majC_min (hK : IsCube G A B C D) (X X' : Set V)
    (hc : ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → (x ∈ X' ↔ x ∉ X))
    (hX : ∀ x ∈ X, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D)
    (h : MajorShape Gᶜ C D B A X') : MinorShape G A B C D X := by
  obtain ⟨h1, h2⟩ := h
  have gen : ∀ (S T : Set V), (∀ x, x ∈ X → x ∉ S → x ∈ T) → S ⊆ X' → X ⊆ T := by
    intro S T hST hS x hx
    exact hST x hx (fun h => ((hc x (hX x hx)).1 (hS h)) hx)
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h | h | h
    · left
      exact gen _ _ (fun x hx hxS => by
        have := hX x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
    · right; left
      exact gen _ _ (fun x hx hxS => by
        have := hX x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
    · right; right; right
      exact gen _ _ (fun x hx hxS => by
        have := hX x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
    · right; right; left
      exact gen _ _ (fun x hx hxS => by
        have := hX x hx; simp only [Set.mem_union] at hxS ⊢; tauto) h
  · rintro x ⟨hx, hxAC⟩ y ⟨hy, hyBD⟩
    have hx' : x ∉ X' := fun h => (hc x (hX x hx)).1 h hx
    have hy' : y ∉ X' := fun h => (hc y (hX y hy)).1 h hy
    have hxCA : x ∈ C ∪ A := by
      rcases hxAC with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hyDB : y ∈ D ∪ B := by
      rcases hyBD with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hne : x ≠ y := by
      rintro rfl
      have := disj6 hK x
      simp only [Set.mem_union] at hxAC hyBD
      tauto
    exact adj_of_ncadj hne (h2 x ⟨hxCA, hx'⟩ y ⟨hyDB, hy'⟩)
end transfer
section sets
variable (G : SimpleGraph V) (A B C D : Set V)
def Fs : Set V :=
  {v | (v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) ∧ MinorShape G A B C D (Attach G A B C D {v})}
def Ys : Set V :=
  {v | (v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) ∧ MajorShape G A B C D (Attach G A B C D {v})}
end sets
section setlemmas
variable {G : SimpleGraph V} {A B C D : Set V}
theorem attachK {S : Set V} : ∀ x ∈ Attach G A B C D S, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D :=
  fun _ hx => hx.1
theorem attachKC {S : Set V} :
    ∀ x ∈ Attach Gᶜ C D B A S, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by
  intro x hx
  have := hx.1
  tauto
theorem hc_single {v : V} (hv : v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) :
    ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) →
      (x ∈ Attach Gᶜ C D B A {v} ↔ x ∉ Attach G A B C D {v}) := by
  intro x hx
  have hne : v ≠ x := by
    rintro rfl
    tauto
  constructor
  · rintro ⟨-, f, hf, h⟩ ⟨-, f', hf', h'⟩
    rw [Set.mem_singleton_iff] at hf hf'
    subst hf hf'
    exact nadj_of_cadj h h'
  · intro h
    refine ⟨by tauto, v, rfl, cadj_of hne (fun h' => h ⟨hx, v, rfl, h'⟩)⟩
theorem hc_set {S : Set V} (hS : ∀ v ∈ S, v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) :
    ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) →
      (x ∈ Attach Gᶜ C D B A S ↔
        x ∉ {z | (z ∈ A ∨ z ∈ B ∨ z ∈ C ∨ z ∈ D) ∧ ∀ y ∈ S, G.Adj y z}) := by
  intro x hx
  constructor
  · rintro ⟨-, f, hf, h⟩ ⟨-, h'⟩
    exact nadj_of_cadj h (h' f hf)
  · intro h
    have : ∃ y ∈ S, ¬ G.Adj y x := by
      by_contra hc
      push Not at hc
      exact h ⟨hx, hc⟩
    obtain ⟨y, hy, hyx⟩ := this
    have hne : y ≠ x := by
      rintro rfl
      have := hS y hy
      tauto
    exact ⟨by tauto, y, hy, cadj_of hne hyx⟩
theorem Ys_eq (hK : IsCube G A B C D) : Ys G A B C D = Fs Gᶜ C D B A := by
  ext v
  constructor
  · rintro ⟨hv, hmaj⟩
    exact ⟨by tauto, maj_minC hK _ _ (hc_single hv) attachKC hmaj⟩
  · rintro ⟨hv, hmin⟩
    have hv' : v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D := by tauto
    exact ⟨hv', minC_maj hK _ _ (hc_single hv') attachKC hmin⟩
theorem Fs_eq (hK : IsCube G A B C D) : Fs G A B C D = Ys Gᶜ C D B A := by
  ext v
  constructor
  · rintro ⟨hv, hmin⟩
    exact ⟨by tauto, min_majC hK _ _ (hc_single hv) attachK hmin⟩
  · rintro ⟨hv, hmaj⟩
    have hv' : v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D := by tauto
    exact ⟨hv', majC_min hK _ _ (hc_single hv') attachK hmaj⟩
theorem attach_swap (S : Set V) : Attach G B A D C S = Attach G A B C D S := by
  ext x
  simp only [Attach, Set.mem_setOf_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by tauto, h2⟩
theorem minor_swap {X : Set V} (h : MinorShape G A B C D X) : MinorShape G B A D C X := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun x hx y hy => (h2 y hy x hx).symm⟩
  rcases h1 with h | h | h | h
  · left; rw [Set.union_comm]; exact h
  · right; left; rw [Set.union_comm]; exact h
  · right; right; right; exact h
  · right; right; left; exact h
theorem major_swap {X : Set V} (h : MajorShape G A B C D X) : MajorShape G B A D C X := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun x hx y hy hxy => h2 y hy x hx hxy.symm⟩
  rcases h1 with h | h | h | h
  · left; rw [Set.union_comm]; exact h
  · right; left; rw [Set.union_comm]; exact h
  · right; right; right; exact h
  · right; right; left; exact h
theorem Fs_swap : Fs G B A D C = Fs G A B C D := by
  ext v
  simp only [Fs, Set.mem_setOf_eq, attach_swap]
  constructor
  · rintro ⟨hv, h⟩; exact ⟨by tauto, by simpa using minor_swap h⟩
  · rintro ⟨hv, h⟩; exact ⟨by tauto, minor_swap h⟩
theorem Ys_swap : Ys G B A D C = Ys G A B C D := by
  ext v
  simp only [Ys, Set.mem_setOf_eq, attach_swap]
  constructor
  · rintro ⟨hv, h⟩; exact ⟨by tauto, by simpa using major_swap h⟩
  · rintro ⟨hv, h⟩; exact ⟨by tauto, major_swap h⟩
theorem not_minor_major (hK : IsCube G A B C D) {X : Set V} (hmin : MinorShape G A B C D X)
    (hmaj : MajorShape G A B C D X) : False := by
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK
  obtain ⟨a1, b1, b2, a2, hs⟩ := sq_exists sAB
  obtain ⟨c1, d1, d2, c2, hs'⟩ := sq_exists sCD
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := And.intro nA (And.intro nB (And.intro nC nD))
  have nb : ∀ x, x ∈ A → x ∈ B → False := fun x h1 h2 => Set.disjoint_left.1 dAB h1 h2
  have nc' : ∀ x, x ∈ A → x ∈ C → False := fun x h1 h2 => Set.disjoint_left.1 dAC h1 h2
  have nd : ∀ x, x ∈ A → x ∈ D → False := fun x h1 h2 => Set.disjoint_left.1 dAD h1 h2
  have nbc : ∀ x, x ∈ B → x ∈ C → False := fun x h1 h2 => Set.disjoint_left.1 dBC h1 h2
  have nbd : ∀ x, x ∈ B → x ∈ D → False := fun x h1 h2 => Set.disjoint_left.1 dBD h1 h2
  have ncd : ∀ x, x ∈ C → x ∈ D → False := fun x h1 h2 => Set.disjoint_left.1 dCD h1 h2
  obtain ⟨m1, m2⟩ := hmin
  obtain ⟨M1, -⟩ := hmaj
  rcases m1 with h | h | h | h <;> rcases M1 with H | H | H | H
  · 
    exact hs.2.2.2.2.2.2.2.2.1 (m2 a1 ⟨H (Or.inl hs.1), Or.inl hs.1⟩ b2
      ⟨H (Or.inr hs.2.2.2.1), Or.inl hs.2.2.2.1⟩)
  · rcases h (H (Or.inl hc)) with h' | h'
    · exact nc' c h' hc
    · exact nbc c h' hc
  · rcases h (H (Or.inr hd)) with h' | h'
    · exact nd d h' hd
    · exact nbd d h' hd
  · rcases h (H (Or.inr hc)) with h' | h'
    · exact nc' c h' hc
    · exact nbc c h' hc
  · rcases h (H (Or.inl ha)) with h' | h'
    · exact nc' a ha h'
    · exact nd a ha h'
  · exact nadj_of_cadj hs'.2.2.2.2.1 (m2 c1 ⟨H (Or.inl hs'.1), Or.inr hs'.1⟩ d1
      ⟨H (Or.inr hs'.2.2.1), Or.inr hs'.2.2.1⟩)
  · rcases h (H (Or.inl ha)) with h' | h'
    · exact nc' a ha h'
    · exact nd a ha h'
  · rcases h (H (Or.inl hb)) with h' | h'
    · exact nbc b hb h'
    · exact nbd b hb h'
  · rcases h (H (Or.inr hb)) with h' | h'
    · exact nb b h' hb
    · exact nbc b hb h'
  · rcases h (H (Or.inr hd)) with h' | h'
    · exact nd d h' hd
    · exact ncd d h' hd
  · rcases h (H (Or.inr hd)) with h' | h'
    · exact nd d h' hd
    · exact ncd d h' hd
  · rcases h (H (Or.inl hb)) with h' | h'
    · exact nb b h' hb
    · exact nbc b hb h'
  · rcases h (H (Or.inl ha)) with h' | h'
    · exact nb a ha h'
    · exact nd a ha h'
  · rcases h (H (Or.inl hc)) with h' | h'
    · exact nbc c h' hc
    · exact ncd c hc h'
  · rcases h (H (Or.inl ha)) with h' | h'
    · exact nb a ha h'
    · exact nd a ha h'
  · rcases h (H (Or.inr hc)) with h' | h'
    · exact nbc c h' hc
    · exact ncd c hc h'
end setlemmas
section comp
variable {G : SimpleGraph V}
theorem reach_inv {S P : Set V} (hP : ∀ b ∈ P, ∀ c ∈ S, G.Adj b c → c ∈ P) {p z : V}
    (hp : p ∈ S) (hz : z ∈ S) (hpP : p ∈ P)
    (h : (G.induce S).Reachable ⟨p, hp⟩ ⟨z, hz⟩) : z ∈ P := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨p, hp⟩ w → w.1 ∈ P := by
    intro w hw
    induction hw with
    | refl => exact hpP
    | tail _ hbc ih => exact hP _ ih _ (Subtype.prop _) hbc
  exact key _ h
theorem reach_mono {S T : Set V} (hST : S ⊆ T) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (h : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  have key : ∀ w : S, Relation.ReflTransGen (G.induce S).Adj ⟨u, hu⟩ w →
      Relation.ReflTransGen (G.induce T).Adj ⟨u, hST hu⟩ ⟨w.1, hST w.2⟩ := by
    intro w hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail hbc
  exact key _ h
theorem reach_of_adj {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)
def RSet (G : SimpleGraph V) (X : Set V) (x : V) : Set V :=
  {z | ∃ (hx : x ∈ X) (hz : z ∈ X), (G.induce X).Reachable ⟨x, hx⟩ ⟨z, hz⟩}
theorem rset_sub {X : Set V} {x : V} : RSet G X x ⊆ X := fun _ ⟨_, hz, _⟩ => hz
theorem self_mem_rset {X : Set V} {x : V} (hx : x ∈ X) : x ∈ RSet G X x :=
  ⟨hx, hx, SimpleGraph.Reachable.refl _⟩
theorem rset_reach {X : Set V} {x : V} (hx : x ∈ X) {z : V} (hz : z ∈ RSet G X x) :
    (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨z, hz⟩ := by
  obtain ⟨-, hzX, hr⟩ := hz
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ w : X, Relation.ReflTransGen (G.induce X).Adj ⟨x, hx⟩ w →
      ∃ hw : w.1 ∈ RSet G X x,
        (G.induce (RSet G X x)).Reachable ⟨x, self_mem_rset hx⟩ ⟨w.1, hw⟩ := by
    intro w hw
    induction hw with
    | refl => exact ⟨self_mem_rset hx, SimpleGraph.Reachable.refl _⟩
    | @tail b c hab hbc ih =>
      obtain ⟨hb, hrb⟩ := ih
      have hc : c.1 ∈ RSet G X x :=
        ⟨hx, c.2, (SimpleGraph.reachable_iff_reflTransGen _ _).2 (hab.tail hbc)⟩
      exact ⟨hc, hrb.trans (reach_of_adj hb hc hbc)⟩
  obtain ⟨_, h⟩ := key ⟨z, hzX⟩ hr
  exact h
theorem rset_conn {X : Set V} {x : V} (hx : x ∈ X) : IsConnectedSet G (RSet G X x) := by
  intro u hu v hv
  exact (rset_reach hx hu).symm.trans (rset_reach hx hv)
theorem conn_reach {S T : Set V} (hS : IsConnectedSet G S) (hST : S ⊆ T) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) : (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ :=
  reach_mono hST hu hv (hS u hu v hv)
theorem rset_comp {X : Set V} {x : V} (hx : x ∈ X) : IsComponentOf G X (RSet G X x) := by
  refine ⟨⟨x, self_mem_rset hx⟩, rset_sub, rset_conn hx, ?_⟩
  intro D hRD hDX hD z hz
  exact ⟨hx, hDX hz, conn_reach hD hDX (hRD (self_mem_rset hx)) hz⟩
theorem comp_eq_rset {X C0 : Set V} (hC : IsComponentOf G X C0) {x : V} (hx : x ∈ C0) :
    C0 = RSet G X x := by
  have hxX := hC.2.1 hx
  have h1 : C0 ⊆ RSet G X x := fun z hz => ⟨hxX, hC.2.1 hz, conn_reach hC.2.2.1 hC.2.1 hx hz⟩
  exact Set.Subset.antisymm h1 (hC.2.2.2 _ h1 rset_sub (rset_conn hxX))
theorem comp_adj {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : G.Adj z y) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, reach_of_adj _ _ h⟩
theorem comp_reach {X C0 : Set V} (hC : IsComponentOf G X C0) {z y : V} (hz : z ∈ C0)
    (hy : y ∈ X) (h : (G.induce X).Reachable ⟨z, hC.2.1 hz⟩ ⟨y, hy⟩) : y ∈ C0 := by
  rw [comp_eq_rset hC hz]
  exact ⟨hC.2.1 hz, hy, h⟩
theorem not_conn_split {S P Q : Set V} (hS : S = P ∪ Q) (hPQ : Disjoint P Q)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) :
    ¬ IsConnectedSet G S := by
  intro hc
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  have hpS : p ∈ S := hS ▸ Or.inl hp
  have hqS : q ∈ S := hS ▸ Or.inr hq
  have := reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) hpS hqS hp (hc p hpS q hqS)
  exact Set.disjoint_left.1 hPQ this hq
theorem comp_sub_part {S P Q C0 : Set V} (hS : S = P ∪ Q)
    (hno : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) (hC : IsComponentOf G S C0) {p : V}
    (hp : p ∈ C0) (hpP : p ∈ P) : C0 ⊆ P := by
  intro z hz
  exact reach_inv (P := P) (fun b hb c hc' hbc => by
      rw [hS] at hc'
      rcases hc' with h | h
      · exact h
      · exact absurd hbc (hno b hb c h)) (hC.2.1 hp) (hC.2.1 hz) hpP
    (conn_reach hC.2.2.1 hC.2.1 hp hz)
end comp
section main
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B C D : Set V}
theorem notK_of_Fs {v : V} (hv : v ∈ Fs G A B C D) : ¬ (v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D) := by
  have := hv.1; tauto
theorem notK_of_Ys {v : V} (hv : v ∈ Ys G A B C D) : ¬ (v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D) := by
  have := hv.1; tauto
theorem total (hG : F5 G) (hK : IsMaximalCube G A B C D) {v : V}
    (hv : ¬ (v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D)) : v ∈ Fs G A B C D ∨ v ∈ Ys G A B C D := by
  have hv' : v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D := by tauto
  rcases crst_14_1 G hG.1.1 A B C D hK v hv' with h | h
  · exact Or.inl ⟨hv', h⟩
  · exact Or.inr ⟨hv', h⟩
theorem excl (hK : IsCube G A B C D) {v : V} (h1 : v ∈ Fs G A B C D) (h2 : v ∈ Ys G A B C D) :
    False := not_minor_major hK h1.2 h2.2
theorem claim1 (hG : F5 G) (hK : IsMaximalCube G A B C D) {Y1 : Set V}
    (hY1 : IsComponentOf Gᶜ (Ys G A B C D) Y1) :
    MajorShape G A B C D {z | (z ∈ A ∨ z ∈ B ∨ z ∈ C ∨ z ∈ D) ∧ ∀ y ∈ Y1, G.Adj y z} := by
  have hsub : Y1 ⊆ Fs Gᶜ C D B A := by rw [← Ys_eq hK.1]; exact hY1.2.1
  have h142 := crst_14_2 Gᶜ (f5_compl hG) C D B A (maxcube_compl hK) Y1 hY1.2.2.1
    (fun f hf => hsub hf)
  refine minC_maj hK.1 _ _ (hc_set (fun v hv => (hY1.2.1 hv).1)) attachKC h142
theorem bsp_of_compl (h : AdmitsBalancedSkewPartition Gᶜ) : AdmitsBalancedSkewPartition G :=
  (SPGT.Tools.bsp_compl G).1 h
theorem cadj_out {v x : V} (hv : ¬ (v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D))
    (hx : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) (h : ¬ G.Adj v x) : Gᶜ.Adj v x :=
  cadj_of (fun e => hv (e ▸ hx)) h
theorem claim3a (hG : F5 G) (hK : IsMaximalCube G A B C D) {F1 : Set V}
    (hF1 : IsComponentOf G (Fs G A B C D) F1) (hn : ∀ f ∈ F1, ∀ x ∈ A ∪ C, ¬ G.Adj f x) :
    AdmitsBalancedSkewPartition G := by
  apply bsp_of_compl
  refine claim_14_3_2 Gᶜ (f5_compl hG) C D B A (maxcube_compl hK) F1 ?_ ?_
  · have h' : IsComponentOf G (Ys Gᶜ C D B A) F1 := by rw [← Fs_eq hK.1]; exact hF1
    rw [compl_compl]; exact h'
  · intro y hy x hx
    have hx' : x ∈ A ∪ C := by
      rcases hx with h | h
      · exact Or.inr h
      · exact Or.inl h
    refine cadj_out (notK_of_Fs (hF1.2.1 hy)) ?_ (hn y hy x hx')
    rcases hx' with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
theorem claim3b (hG : F5 G) (hK : IsMaximalCube G A B C D) {F1 : Set V}
    (hF1 : IsComponentOf G (Fs G A B C D) F1) (hn : ∀ f ∈ F1, ∀ x ∈ B ∪ D, ¬ G.Adj f x) :
    AdmitsBalancedSkewPartition G := by
  apply bsp_of_compl
  refine claim_14_3_2 Gᶜ (f5_compl hG) D C A B (maxcube_compl (maxcube_swap hK)) F1 ?_ ?_
  · have h' : IsComponentOf G (Ys Gᶜ D C A B) F1 := by
      rw [← Fs_eq (maxcube_swap hK).1, Fs_swap]; exact hF1
    rw [compl_compl]; exact h'
  · intro y hy x hx
    have hx' : x ∈ B ∪ D := by
      rcases hx with h | h
      · exact Or.inr h
      · exact Or.inl h
    refine cadj_out (notK_of_Fs (hF1.2.1 hy)) ?_ (hn y hy x hx')
    rcases hx' with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
theorem claim2b (hG : F5 G) (hK : IsMaximalCube G A B C D) {Y1 : Set V}
    (hY1 : IsComponentOf Gᶜ (Ys G A B C D) Y1) (hc : ∀ y ∈ Y1, ∀ x ∈ B ∪ C, G.Adj y x) :
    AdmitsBalancedSkewPartition G := by
  have h' : IsComponentOf Gᶜ (Ys G B A D C) Y1 := by rw [Ys_swap]; exact hY1
  exact claim_14_3_2 G hG B A D C (maxcube_swap hK) Y1 h' hc
theorem attach_rset (hG : F5 G) (hK : IsMaximalCube G A B C D) {f : V}
    (hf : f ∈ Fs G A B C D) :
    MinorShape G A B C D (Attach G A B C D (RSet G (Fs G A B C D) f)) :=
  crst_14_2 G hG A B C D hK _ (rset_conn hf) (fun g hg => (rset_sub hg : g ∈ Fs G A B C D))
theorem attach_shape (hG : F5 G) (hK : IsMaximalCube G A B C D)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) {f : V} (hf : f ∈ Fs G A B C D) :
    (Attach G A B C D (RSet G (Fs G A B C D) f) ⊆ A ∪ B ∨
      Attach G A B C D (RSet G (Fs G A B C D) f) ⊆ C ∪ D) ∧
    (∃ g ∈ RSet G (Fs G A B C D) f, ∃ x ∈ A ∪ C, G.Adj g x) ∧
    (∃ g ∈ RSet G (Fs G A B C D) f, ∃ x ∈ B ∪ D, G.Adj g x) := by
  have hcomp := rset_comp (G := G) hf
  have h1 : ∃ g ∈ RSet G (Fs G A B C D) f, ∃ x ∈ A ∪ C, G.Adj g x := by
    by_contra h; push Not at h; exact hbsp (claim3a hG hK hcomp h)
  have h2 : ∃ g ∈ RSet G (Fs G A B C D) f, ∃ x ∈ B ∪ D, G.Adj g x := by
    by_contra h; push Not at h; exact hbsp (claim3b hG hK hcomp h)
  refine ⟨?_, h1, h2⟩
  have hK1 := hK.1
  rcases (attach_rset hG hK hf).1 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    obtain ⟨g, hg, x, hx, hgx⟩ := h2
    have hxK : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by
      rcases hx with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr h'))
    have hm := h ⟨hxK, g, hg, hgx⟩
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := disj6 hK1 x
    rcases hx with h' | h' <;> rcases hm with h'' | h''
    all_goals first
      | exact e1 h' h'' | exact e1 h'' h' | exact e2 h' h'' | exact e2 h'' h'
      | exact e3 h' h'' | exact e3 h'' h' | exact e4 h' h'' | exact e4 h'' h'
      | exact e5 h' h'' | exact e5 h'' h' | exact e6 h' h'' | exact e6 h'' h'
  · exfalso
    obtain ⟨g, hg, x, hx, hgx⟩ := h1
    have hxK : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by
      rcases hx with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inl h'))
    have hm := h ⟨hxK, g, hg, hgx⟩
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := disj6 hK1 x
    rcases hx with h' | h' <;> rcases hm with h'' | h''
    all_goals first
      | exact e1 h' h'' | exact e1 h'' h' | exact e2 h' h'' | exact e2 h'' h'
      | exact e3 h' h'' | exact e3 h'' h' | exact e4 h' h'' | exact e4 h'' h'
      | exact e5 h' h'' | exact e5 h'' h' | exact e6 h' h'' | exact e6 h'' h'
theorem sqconn_reach_all {A' B' S : Set V} (hs : IsSquareConnected G A' B') (hAS : A' ⊆ S)
    (hBS : B' ⊆ S) {a0 : V} (ha0 : a0 ∈ A') : A' ∪ B' ⊆ RSet G S a0 := by
  have hc := rset_comp (G := G) (hAS ha0)
  have cl : ∀ z ∈ RSet G S a0, ∀ y ∈ S, G.Adj z y → y ∈ RSet G S a0 :=
    fun z hz y hy h => comp_adj hc hz hy h
  have hA : A' ⊆ RSet G S a0 := by
    intro a ha
    by_contra hna
    obtain ⟨a1, b1, b2, a2, hsq, ha1, ha2⟩ := hs.2.2.1 (A' ∩ RSet G S a0)
      Set.inter_subset_left ⟨a0, ha0, self_mem_rset (hAS ha0)⟩ ⟨a, ha, fun h => hna h.2⟩
    exact ha2 ⟨hsq.2.1, cl a1 ha1.2 a2 (hAS hsq.2.1) hsq.2.2.2.2.2.2.2.1.symm⟩
  refine Set.union_subset hA ?_
  obtain ⟨x, hx, y, hy, hxy⟩ := hs.1
  have hother : ∃ a ∈ A', a ≠ a0 := by
    by_cases h : x = a0
    · exact ⟨y, hy, fun e => hxy (h.trans e.symm)⟩
    · exact ⟨x, hx, h⟩
  obtain ⟨a', ha', hne⟩ := hother
  obtain ⟨a1, b1, b2, a2, hsq, ha1, -⟩ := hs.2.2.1 {a0} (by simpa using ha0) (by simp)
    ⟨a', ha', by simpa using hne⟩
  rw [Set.mem_singleton_iff] at ha1
  subst ha1
  have hb1 : b1 ∈ RSet G S a1 := cl a1 (self_mem_rset (hAS ha0)) b1 (hBS hsq.2.2.1) hsq.2.2.2.2.1
  intro b hb
  by_contra hnb
  obtain ⟨a1', b1', b2', a2', hsq', hb1', hb2'⟩ := hs.2.2.2 (B' ∩ RSet G S a1)
    Set.inter_subset_left ⟨b1, hsq.2.2.1, hb1⟩ ⟨b, hb, fun h => hnb h.2⟩
  exact hb2' ⟨hsq'.2.2.2.1, cl b1' hb1'.2 b2' (hBS hsq'.2.2.2.1) hsq'.2.2.2.2.2.1⟩
theorem c_has_d (hK : IsCube G A B C D) {c : V} (hc : c ∈ C) : ∃ d ∈ D, G.Adj c d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, dCD, -, -, -, -, -, sCD⟩ := hK
  obtain ⟨x, hx, y, hy, hxy⟩ := sCD.1
  have hother : ∃ a ∈ C, a ≠ c := by
    by_cases h : x = c
    · exact ⟨y, hy, fun e => hxy (h.trans e.symm)⟩
    · exact ⟨x, hx, h⟩
  obtain ⟨a', ha', hne⟩ := hother
  obtain ⟨c1, d1, d2, c2, hsq, hc1, -⟩ := sCD.2.2.1 {c} (by simpa using hc) (by simp)
    ⟨a', ha', by simpa using hne⟩
  rw [Set.mem_singleton_iff] at hc1
  subst hc1
  exact ⟨d2, hsq.2.2.2.1, adj_of_ncadj (ne_of_disj dCD hc hsq.2.2.2.1) hsq.2.2.2.2.2.2.2.2.1⟩
theorem d_has_c (hK : IsCube G A B C D) {d : V} (hd : d ∈ D) : ∃ c ∈ C, G.Adj d c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, dCD, -, -, -, -, -, sCD⟩ := hK
  obtain ⟨x, hx, y, hy, hxy⟩ := sCD.2.1
  have hother : ∃ a ∈ D, a ≠ d := by
    by_cases h : x = d
    · exact ⟨y, hy, fun e => hxy (h.trans e.symm)⟩
    · exact ⟨x, hx, h⟩
  obtain ⟨a', ha', hne⟩ := hother
  obtain ⟨c1, d1, d2, c2, hsq, hd1, -⟩ := sCD.2.2.2 {d} (by simpa using hd) (by simp)
    ⟨a', ha', by simpa using hne⟩
  rw [Set.mem_singleton_iff] at hd1
  subst hd1
  exact ⟨c2, hsq.2.1, adj_of_ncadj (ne_of_disj dCD hsq.2.1 hd).symm hsq.2.2.2.2.2.2.2.2.2⟩
theorem rset_same {X : Set V} {f g : V} (hf : f ∈ X) (hg : g ∈ RSet G X f) :
    RSet G X g = RSet G X f :=
  (comp_eq_rset (rset_comp hf) hg).symm
theorem mem_rset_of_adj {X : Set V} {f g : V} (hf : f ∈ X) (hg : g ∈ X) (h : G.Adj f g) :
    g ∈ RSet G X f := ⟨hf, hg, reach_of_adj hf hg h⟩
theorem twojoin (hG : F5 G) (hK : IsMaximalCube G A B C D) (hY : Ys G A B C D = ∅) :
    IsProperTwoJoin G ∨ AdmitsBalancedSkewPartition G := by
  by_cases hbsp : AdmitsBalancedSkewPartition G
  · exact Or.inr hbsp
  left
  have hK1 := hK.1
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  have hall : ∀ v, ¬ (v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D) → v ∈ Fs G A B C D := by
    intro v hv
    rcases total hG hK hv with h | h
    · exact h
    · rw [hY] at h; exact h.elim
  have hnotK := fun {v : V} (h : v ∈ Fs G A B C D) => notK_of_Fs h
  let att : V → Prop := fun f => ∃ g ∈ RSet G (Fs G A B C D) f, ∃ x ∈ A ∪ B, G.Adj g x
  have att_closed : ∀ f g, f ∈ Fs G A B C D → g ∈ RSet G (Fs G A B C D) f → (att g ↔ att f) := by
    intro f g hf hg
    simp only [att, rset_same hf hg]
  have att_sub : ∀ f, f ∈ Fs G A B C D → att f →
      Attach G A B C D (RSet G (Fs G A B C D) f) ⊆ A ∪ B := by
    intro f hf ha
    rcases (attach_shape hG hK hbsp hf).1 with h | h
    · exact h
    · exfalso
      obtain ⟨g, hg, x, hx, hgx⟩ := ha
      have hxK : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by
        rcases hx with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      have hm := h ⟨hxK, g, hg, hgx⟩
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := disj6 hK1 x
      rcases hx with h' | h' <;> rcases hm with h'' | h''
      all_goals first
        | exact e1 h' h'' | exact e1 h'' h' | exact e2 h' h'' | exact e2 h'' h'
        | exact e3 h' h'' | exact e3 h'' h' | exact e4 h' h'' | exact e4 h'' h'
        | exact e5 h' h'' | exact e5 h'' h' | exact e6 h' h'' | exact e6 h'' h'
  set X1 : Set V := A ∪ B ∪ {f | f ∈ Fs G A B C D ∧ att f} with hX1
  have memX1 : ∀ v, v ∈ X1 ↔ (v ∈ A ∨ v ∈ B) ∨ (v ∈ Fs G A B C D ∧ att v) := fun v => Iff.rfl
  have notX1 : ∀ v, v ∉ X1 → (v ∈ C ∨ v ∈ D) ∨ (v ∈ Fs G A B C D ∧ ¬ att v) := by
    intro v hv
    rw [memX1] at hv
    by_cases hvK : v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D
    · left; tauto
    · right; exact ⟨hall v hvK, fun h => hv (Or.inr ⟨hall v hvK, h⟩)⟩
  have CX2 : C ⊆ X1ᶜ := by
    intro c hc h
    rcases (memX1 c).1 h with (h' | h') | h'
    · exact Set.disjoint_left.1 dAC h' hc
    · exact Set.disjoint_left.1 dBC h' hc
    · exact hnotK h'.1 (Or.inr (Or.inr (Or.inl hc)))
  have DX2 : D ⊆ X1ᶜ := by
    intro d hd h
    rcases (memX1 d).1 h with (h' | h') | h'
    · exact Set.disjoint_left.1 dAD h' hd
    · exact Set.disjoint_left.1 dBD h' hd
    · exact hnotK h'.1 (Or.inr (Or.inr (Or.inr hd)))
  have rsetX1 : ∀ f, f ∈ Fs G A B C D → att f → RSet G (Fs G A B C D) f ⊆ X1 := by
    intro f hf ha g hg
    exact Or.inr ⟨rset_sub hg, (att_closed f g hf hg).2 ha⟩
  have rsetX2 : ∀ f, f ∈ Fs G A B C D → ¬ att f → RSet G (Fs G A B C D) f ⊆ X1ᶜ := by
    intro f hf ha g hg h
    rcases (memX1 g).1 h with (h' | h') | h'
    · exact hnotK (rset_sub hg) (Or.inl h')
    · exact hnotK (rset_sub hg) (Or.inr (Or.inl h'))
    · exact ha ((att_closed f g hf hg).1 h'.2)
  refine ⟨X1, X1ᶜ, A, B, C, D, disjoint_compl_right, Set.union_compl_self _, nA, nB, nC, nD,
    dAB, dCD, fun a ha => Or.inl (Or.inl ha), fun b hb => Or.inl (Or.inr hb), CX2, DX2,
    ?_, ?_, ?_, ?_, ?_⟩
  · 
    intro u hu v hv
    rcases notX1 v hv with hvCD | ⟨hvF, hvatt⟩
    · rcases (memX1 u).1 hu with (huA | huB) | ⟨huF, huatt⟩
      · rcases hvCD with hvC | hvD
        · exact ⟨fun _ => Or.inl ⟨huA, hvC⟩, fun _ => cAC u huA v hvC⟩
        · refine ⟨fun h => absurd h (aAD u huA v hvD), ?_⟩
          rintro (⟨-, h⟩ | ⟨h, -⟩)
          · exact absurd h (fun h' => Set.disjoint_left.1 dCD h' hvD)
          · exact absurd h (fun h' => Set.disjoint_left.1 dAB huA h')
      · rcases hvCD with hvC | hvD
        · refine ⟨fun h => absurd h (aBC u huB v hvC), ?_⟩
          rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd h (fun h' => Set.disjoint_left.1 dAB h' huB)
          · exact absurd h (fun h' => Set.disjoint_left.1 dCD hvC h')
        · exact ⟨fun _ => Or.inr ⟨huB, hvD⟩, fun _ => cBD u huB v hvD⟩
      · have hvK : v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D := by tauto
        refine ⟨fun h => ?_, ?_⟩
        · exfalso
          have := att_sub u huF huatt ⟨hvK, u, self_mem_rset huF, h⟩
          obtain ⟨e1, e2, e3, e4, e5, e6⟩ := disj6 hK1 v
          rcases this with h' | h' <;> rcases hvCD with h'' | h''
          all_goals first
            | exact e2 h' h'' | exact e3 h' h'' | exact e4 h' h'' | exact e5 h' h''
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact absurd (Or.inl h) (hnotK huF)
          · exact absurd (Or.inr (Or.inl h)) (hnotK huF)
    · have hvnK := hnotK hvF
      have rhs : ¬ ((u ∈ A ∧ v ∈ C) ∨ (u ∈ B ∧ v ∈ D)) := by
        rintro (⟨-, h⟩ | ⟨-, h⟩)
        · exact hvnK (Or.inr (Or.inr (Or.inl h)))
        · exact hvnK (Or.inr (Or.inr (Or.inr h)))
      refine ⟨fun h => absurd ?_ rhs, fun h => absurd h rhs⟩
      exfalso
      rcases (memX1 u).1 hu with (huA | huB) | ⟨huF, huatt⟩
      · exact hvatt ⟨v, self_mem_rset hvF, u, Or.inl huA, h.symm⟩
      · exact hvatt ⟨v, self_mem_rset hvF, u, Or.inr huB, h.symm⟩
      · have huv : u ∈ RSet G (Fs G A B C D) v := mem_rset_of_adj hvF huF h.symm
        exact hvatt ((att_closed v u hvF huv).1 huatt)
  · 
    intro C0 hC0
    obtain ⟨a0, ha0⟩ := nA
    have ha0X : a0 ∈ X1 := Or.inl (Or.inl ha0)
    have hR := rset_comp (G := G) ha0X
    have hAB : A ∪ B ⊆ RSet G X1 a0 :=
      sqconn_reach_all sAB (fun a ha => Or.inl (Or.inl ha)) (fun b hb => Or.inl (Or.inr hb)) ha0
    have hall1 : X1 ⊆ RSet G X1 a0 := by
      intro z hz
      rcases (memX1 z).1 hz with (h | h) | ⟨hzF, hzatt⟩
      · exact hAB (Or.inl h)
      · exact hAB (Or.inr h)
      · obtain ⟨g, hg, y, hy, hgy⟩ := hzatt
        have hsub := rsetX1 z hzF ⟨g, hg, y, hy, hgy⟩
        have hgX : g ∈ X1 := hsub hg
        have hgR : g ∈ RSet G X1 a0 :=
          (comp_adj hR (hAB hy) hgX hgy.symm)
        have hreach := (rset_reach (G := G) hzF hg).symm
        have hreach' := reach_mono hsub hg (self_mem_rset hzF) hreach
        exact comp_reach hR hgR hz hreach'
    obtain ⟨x, hx⟩ := hC0.1
    have hxR := hall1 (hC0.2.1 hx)
    have e1 : C0 = RSet G X1 x := comp_eq_rset hC0 hx
    have e2 : RSet G X1 a0 = RSet G X1 x := comp_eq_rset hR hxR
    obtain ⟨b0, hb0⟩ := nB
    refine ⟨⟨a0, ?_, ha0⟩, ⟨b0, ?_, hb0⟩⟩
    · rw [e1, ← e2]; exact hAB (Or.inl ha0)
    · rw [e1, ← e2]; exact hAB (Or.inr hb0)
  · 
    intro C0 hC0
    obtain ⟨x, hx⟩ := hC0.1
    have hxX := hC0.2.1 hx
    rcases notX1 x hxX with (hxC | hxD) | ⟨hxF, hxatt⟩
    · obtain ⟨d, hd, hxd⟩ := c_has_d hK1 hxC
      exact ⟨⟨x, hx, hxC⟩, ⟨d, comp_adj hC0 hx (DX2 hd) hxd, hd⟩⟩
    · obtain ⟨c, hc, hxc⟩ := d_has_c hK1 hxD
      exact ⟨⟨c, comp_adj hC0 hx (CX2 hc) hxc, hc⟩, ⟨x, hx, hxD⟩⟩
    · obtain ⟨-, ⟨g, hg, z, hz, hgz⟩, ⟨g', hg', w, hw, hgw⟩⟩ := attach_shape hG hK hbsp hxF
      have hsub := rsetX2 x hxF hxatt
      have hzC : z ∈ C := by
        rcases hz with h | h
        · exact absurd ⟨g, hg, z, Or.inl h, hgz⟩ hxatt
        · exact h
      have hwD : w ∈ D := by
        rcases hw with h | h
        · exact absurd ⟨g', hg', w, Or.inr h, hgw⟩ hxatt
        · exact h
      have hgC0 : g ∈ C0 := comp_reach hC0 hx (hsub hg)
        (reach_mono hsub (self_mem_rset hxF) hg (rset_reach hxF hg))
      have hg'C0 : g' ∈ C0 := comp_reach hC0 hx (hsub hg')
        (reach_mono hsub (self_mem_rset hxF) hg' (rset_reach hxF hg'))
      exact ⟨⟨z, comp_adj hC0 hgC0 (CX2 hzC) hgz, hzC⟩,
        ⟨w, comp_adj hC0 hg'C0 (DX2 hwD) hgw, hwD⟩⟩
  · intro p a b hA1 _ _ _ _ _
    exfalso
    obtain ⟨x, hx, y, hy, hxy⟩ := sAB.1
    rw [hA1] at hx hy
    exact hxy (hx.trans hy.symm)
  · intro p a b hA1 _ _ _ _ _
    exfalso
    obtain ⟨x, hx, y, hy, hxy⟩ := sCD.1
    rw [hA1] at hx hy
    exact hxy (hx.trans hy.symm)
theorem final (hG : F5 G) (hK : IsMaximalCube G A B C D) (hYne : (Ys G A B C D).Nonempty)
    (hno : ∀ Y1, IsComponentOf Gᶜ (Ys G A B C D) Y1 → ¬ ∀ y ∈ Y1, ∀ x ∈ A ∪ B, G.Adj y x) :
    AdmitsBalancedSkewPartition G := by
  by_contra hbsp
  have hK1 := hK.1
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  obtain ⟨y0, hy0⟩ := hYne
  have hY1 : IsComponentOf Gᶜ (Ys G A B C D) (RSet Gᶜ (Ys G A B C D) y0) := rset_comp hy0
  set Y1 := RSet Gᶜ (Ys G A B C D) y0 with hY1def
  set Z : Set V := {z | (z ∈ A ∨ z ∈ B ∨ z ∈ C ∨ z ∈ D) ∧ ∀ y ∈ Y1, G.Adj y z} with hZ
  have hmaj : MajorShape G A B C D Z := claim1 hG hK hY1
  have compl_of : ∀ S : Set V, S ⊆ Z → ∀ y ∈ Y1, ∀ x ∈ S, G.Adj y x :=
    fun S hS y hy x hx => (hS hx).2 y hy
  have hCD : C ∪ D ⊆ Z := by
    rcases hmaj.1 with h | h | h | h
    · exact absurd (compl_of _ h) (hno Y1 hY1)
    · exact h
    · exact absurd (claim_14_3_2 G hG A B C D hK Y1 hY1 (compl_of _ h)) hbsp
    · exact absurd (claim2b hG hK hY1 (compl_of _ h)) hbsp
  have hAZ : ∃ a ∈ A, a ∉ Z := by
    by_contra h
    push Not at h
    exact hbsp (claim_14_3_2 G hG A B C D hK Y1 hY1
      (compl_of (A ∪ D) (Set.union_subset h (fun d hd => hCD (Or.inr hd)))))
  have hBZ : ∃ b ∈ B, b ∉ Z := by
    by_contra h
    push Not at h
    exact hbsp (claim2b hG hK hY1
      (compl_of (B ∪ C) (Set.union_subset h (fun c hc => hCD (Or.inl hc)))))
  have hnotK := fun {v : V} (h : v ∈ Fs G A B C D) => notK_of_Fs h
  have attAB : ∀ f ∈ Fs G A B C D,
      Attach G A B C D (RSet G (Fs G A B C D) f) ⊆ A ∪ B := by
    intro f hf
    have hcomp := rset_comp (G := G) hf
    rcases (attach_rset hG hK hf).1 with h | h | h | h
    · exact h
    · exact absurd (claim_14_3_4_cd G hG A B C D hK _ Y1 hcomp h hY1 (compl_of _ hCD)) hbsp
    · exfalso
      refine hbsp (claim3b hG hK hcomp (fun g hg x hx hgx => ?_))
      have hxK : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by
        rcases hx with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inr h'))
      have hm := h ⟨hxK, g, hg, hgx⟩
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := disj6 hK1 x
      rcases hx with h' | h' <;> rcases hm with h'' | h''
      all_goals first
        | exact e1 h' h'' | exact e1 h'' h' | exact e2 h' h'' | exact e2 h'' h'
        | exact e3 h' h'' | exact e3 h'' h' | exact e4 h' h'' | exact e4 h'' h'
        | exact e5 h' h'' | exact e5 h'' h' | exact e6 h' h'' | exact e6 h'' h'
    · exfalso
      refine hbsp (claim3a hG hK hcomp (fun g hg x hx hgx => ?_))
      have hxK : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D := by
        rcases hx with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr (Or.inl h'))
      have hm := h ⟨hxK, g, hg, hgx⟩
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := disj6 hK1 x
      rcases hx with h' | h' <;> rcases hm with h'' | h''
      all_goals first
        | exact e1 h' h'' | exact e1 h'' h' | exact e2 h' h'' | exact e2 h'' h'
        | exact e3 h' h'' | exact e3 h'' h' | exact e4 h' h'' | exact e4 h'' h'
        | exact e5 h' h'' | exact e5 h'' h' | exact e6 h' h'' | exact e6 h'' h'
  have noAB : ∀ a ∈ A, a ∉ Z → ∀ b ∈ B, b ∉ Z → ¬ G.Adj a b :=
    fun a ha haZ b hb hbZ => hmaj.2 a ⟨Or.inl ha, haZ⟩ b ⟨Or.inl hb, hbZ⟩
  let attA : V → Prop := fun f => ∃ g ∈ RSet G (Fs G A B C D) f, ∃ x ∈ A, x ∉ Z ∧ G.Adj g x
  have attA_closed : ∀ f g, f ∈ Fs G A B C D → g ∈ RSet G (Fs G A B C D) f →
      (attA g ↔ attA f) := by
    intro f g hf hg
    simp only [attA, rset_same hf hg]
  set L : Set V := {x | x ∈ A ∧ x ∉ Z} ∪ {f | f ∈ Fs G A B C D ∧ attA f} with hL
  set M : Set V := {x | x ∈ B ∧ x ∉ Z} ∪ {f | f ∈ Fs G A B C D ∧ ¬ attA f} with hM
  set T : Set V := Z ∪ Ys G A B C D with hT
  have noLM : ∀ p ∈ L, ∀ q ∈ M, ¬ G.Adj p q := by
    rintro p (⟨hpA, hpZ⟩ | ⟨hpF, hpatt⟩) q (⟨hqB, hqZ⟩ | ⟨hqF, hqatt⟩) h
    · exact noAB p hpA hpZ q hqB hqZ h
    · exact hqatt ⟨q, self_mem_rset hqF, p, hpA, hpZ, h.symm⟩
    · obtain ⟨g, hg, x, hxA, hxZ, hgx⟩ := hpatt
      have hmin := attach_rset hG hK hpF
      have hx : x ∈ Attach G A B C D (RSet G (Fs G A B C D) p) := ⟨Or.inl hxA, g, hg, hgx⟩
      have hq : q ∈ Attach G A B C D (RSet G (Fs G A B C D) p) :=
        ⟨Or.inr (Or.inl hqB), p, self_mem_rset hpF, h⟩
      exact noAB x hxA hxZ q hqB hqZ (hmin.2 x ⟨hx, Or.inl hxA⟩ q ⟨hq, Or.inl hqB⟩)
    · have hqp : q ∈ RSet G (Fs G A B C D) p := mem_rset_of_adj hpF hqF h
      exact hqatt ((attA_closed p q hpF hqp).2 hpatt)
  have hdisjLM : Disjoint L M := by
    rw [Set.disjoint_left]
    rintro v (⟨hvA, -⟩ | ⟨hvF, hvatt⟩) (⟨hvB, -⟩ | ⟨hvF', hvatt'⟩)
    · exact Set.disjoint_left.1 dAB hvA hvB
    · exact hnotK hvF' (Or.inl hvA)
    · exact hnotK hvF (Or.inr (Or.inl hvB))
    · exact hvatt' hvatt
  obtain ⟨a, ha, haZ⟩ := hAZ
  obtain ⟨b, hb, hbZ⟩ := hBZ
  have haL : a ∈ L := Or.inl ⟨ha, haZ⟩
  have hbM : b ∈ M := Or.inl ⟨hb, hbZ⟩
  have hY1sub : Y1 ⊆ T := fun y hy => Or.inr (rset_sub hy)
  have hskew : IsSkewPartition G (L ∪ M) T := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro v ((⟨hvA, hvZ⟩ | ⟨hvF, -⟩) | (⟨hvB, hvZ⟩ | ⟨hvF, -⟩)) (hvZ' | hvY)
      · exact hvZ hvZ'
      · exact notK_of_Ys hvY (Or.inl hvA)
      · exact hnotK hvF hvZ'.1
      · exact excl hK1 hvF hvY
      · exact hvZ hvZ'
      · exact notK_of_Ys hvY (Or.inr (Or.inl hvB))
      · exact hnotK hvF hvZ'.1
      · exact excl hK1 hvF hvY
    · refine Set.eq_univ_of_forall (fun v => ?_)
      by_cases hvK : v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D
      · by_cases hvZ : v ∈ Z
        · exact Or.inr (Or.inl hvZ)
        · rcases hvK with hvA | hvB | hvC | hvD
          · exact Or.inl (Or.inl (Or.inl ⟨hvA, hvZ⟩))
          · exact Or.inl (Or.inr (Or.inl ⟨hvB, hvZ⟩))
          · exact absurd (hCD (Or.inl hvC)) hvZ
          · exact absurd (hCD (Or.inr hvD)) hvZ
      · rcases total hG hK hvK with hvF | hvY
        · by_cases hatt : attA v
          · exact Or.inl (Or.inl (Or.inr ⟨hvF, hatt⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨hvF, hatt⟩))
        · exact Or.inr (Or.inr hvY)
    · exact not_conn_split rfl hdisjLM ⟨a, haL⟩ ⟨b, hbM⟩ noLM
    · obtain ⟨c, hc⟩ := nC
      have hcZ : c ∈ Z := hCD (Or.inl hc)
      refine not_conn_split (P := Y1) (Q := T \ Y1) (Set.union_diff_cancel hY1sub).symm
        Set.disjoint_sdiff_right ⟨y0, self_mem_rset hy0⟩
        ⟨c, Or.inl hcZ, fun h => notK_of_Ys (rset_sub h) (Or.inr (Or.inr (Or.inl hc)))⟩ ?_
      rintro p hp q ⟨hqZ | hqY, hqY1⟩ h
      · exact nadj_of_cadj h (hqZ.2 p hp)
      · exact hqY1 (comp_adj hY1 hp hqY h)
  have hloose : IsLoose G (L ∪ M) T := by
    obtain ⟨d, hd⟩ := nD
    have hdZ : d ∈ Z := hCD (Or.inr hd)
    have haLM : a ∈ L ∪ M := Or.inl haL
    have hcomp := rset_comp (G := G) haLM
    have hsubL : RSet G (L ∪ M) a ⊆ L :=
      comp_sub_part rfl noLM hcomp (self_mem_rset haLM) haL
    refine Or.inl ⟨d, Or.inl hdZ, RSet G (L ∪ M) a, hcomp, fun c hc h => ?_⟩
    rcases hsubL hc with ⟨hcA, -⟩ | ⟨hcF, -⟩
    · exact aAD c hcA d hd h.symm
    · have := attAB c hcF ⟨Or.inr (Or.inr (Or.inr hd)), c, self_mem_rset hcF, h.symm⟩
      rcases this with h' | h'
      · exact Set.disjoint_left.1 dAD h' hd
      · exact Set.disjoint_left.1 dBD h' hd
  exact hbsp (SPGT.Tools.lemma_4_2 G hG.1.1 _ _ hskew hloose)
theorem mcd (hG : F5 G) (hK : IsMaximalCube G A B C D) :
    IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ ∨ AdmitsBalancedSkewPartition G := by
  by_cases hY : Ys G A B C D = ∅
  · rcases twojoin hG hK hY with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  by_cases hF : Fs G A B C D = ∅
  · have hY' : Ys Gᶜ C D B A = ∅ := by rw [← Fs_eq hK.1]; exact hF
    rcases twojoin (f5_compl hG) (maxcube_compl hK) hY' with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (bsp_of_compl h))
  right; right
  have hYne := Set.nonempty_iff_ne_empty.2 hY
  have hFne := Set.nonempty_iff_ne_empty.2 hF
  by_cases hAB : ∃ Y1, IsComponentOf Gᶜ (Ys G A B C D) Y1 ∧ ∀ y ∈ Y1, ∀ x ∈ A ∪ B, G.Adj y x
  · obtain ⟨Y1, hY1, hc⟩ := hAB
    by_cases hF1 : ∃ F1, IsComponentOf G (Fs G A B C D) F1 ∧ Attach G A B C D F1 ⊆ A ∪ B
    · obtain ⟨F1, hF1, ha⟩ := hF1
      exact claim_14_3_4 G hG A B C D hK F1 Y1 hF1 ha hY1 hc
    · apply bsp_of_compl
      apply final (f5_compl hG) (maxcube_compl hK)
      · rw [← Fs_eq hK.1]; exact hFne
      · intro Y1' hY1' hc'
        apply hF1
        rw [← Fs_eq hK.1, compl_compl] at hY1'
        refine ⟨Y1', hY1', ?_⟩
        rintro x ⟨hxK, f, hf, hfx⟩
        by_contra hxAB
        have hxCD : x ∈ C ∪ D := by
          simp only [Set.mem_union] at hxAB ⊢
          tauto
        exact nadj_of_cadj (hc' f hf x hxCD) hfx
  · push Not at hAB
    refine final hG hK hYne (fun Y1 hY1 hc => ?_)
    obtain ⟨y, hy, x, hx, h⟩ := hAB Y1 hY1
    exact h (hc y hy x hx)
end main
end S14M
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F5 G) (A B C D : Set V) (hK : IsMaximalCube G A B C D) :
    IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ ∨ AdmitsBalancedSkewPartition G :=
  S14M.mcd hG hK
