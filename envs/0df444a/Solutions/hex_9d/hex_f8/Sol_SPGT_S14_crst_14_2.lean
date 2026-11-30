-- Prove2me | solution 1 for SPGT.S14.crst_14_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:21.507825+00:00
-- url     : https://prove2.me/submissions/93c0faab-af6b-484a-a112-1522df40d47c

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Theorems.hex_13.hex_97.Thm_SPGT_S10_appears_of_appearance
open StrongPerfectGraph.Main SPGT SPGT.S14
namespace S14R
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
section tools
variable {G : SimpleGraph V}
theorem noOdd (hB : IsBerge G) : SPGT.RR.NoOdd G := fun L hL => hB.1 L hL
theorem square_rev {H : SimpleGraph V} {P Q : Set V} {a1 b1 b2 a2 : V}
    (h : IsSquare H P Q a1 b1 b2 a2) : IsSquare H P Q a2 b2 b1 a1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h2, h1, h4, h3, h7.symm, h6.symm, h5.symm, h8.symm, fun e => h10 e.symm,
    fun e => h9 e.symm⟩
theorem sq_left {H : SimpleGraph V} {P Q : Set V} (hs : IsSquareConnected H P Q) {p : V}
    (hp : p ∈ P) : ∃ b1 b2 a2, IsSquare H P Q p b1 b2 a2 := by
  obtain ⟨⟨x, hx, y, hy, hxy⟩, -, h3, -⟩ := hs
  have hother : ∃ z ∈ P, z ≠ p := by
    by_cases h : x = p
    · exact ⟨y, hy, fun e => hxy (h.trans e.symm)⟩
    · exact ⟨x, hx, h⟩
  obtain ⟨z, hz, hzp⟩ := hother
  obtain ⟨a1, b1, b2, a2, hsq, ha1, -⟩ := h3 {p} (by simpa using hp) (by simp)
    ⟨z, hz, by simpa using hzp⟩
  rw [Set.mem_singleton_iff] at ha1
  subst ha1
  exact ⟨b1, b2, a2, hsq⟩
theorem sq_right {H : SimpleGraph V} {P Q : Set V} (hs : IsSquareConnected H P Q) {q : V}
    (hq : q ∈ Q) : ∃ a1 b2 a2, IsSquare H P Q a1 q b2 a2 := by
  obtain ⟨b1, b2, a2, h⟩ := sq_left (sqconn_swap hs) hq
  exact ⟨b1, a2, b2, square_swap h⟩
theorem sq_partA {H : SimpleGraph V} {P Q : Set V} (hs : IsSquareConnected H P Q) {X : Set V}
    (hX : X ⊆ P) {x y : V} (hx : x ∈ X) (hy : y ∈ P) (hyX : y ∉ X) :
    ∃ a1 b1 b2 a2, IsSquare H P Q a1 b1 b2 a2 ∧ a1 ∈ X ∧ a2 ∉ X :=
  hs.2.2.1 X hX ⟨x, hx⟩ ⟨y, hy, hyX⟩
theorem sq_partB {H : SimpleGraph V} {P Q : Set V} (hs : IsSquareConnected H P Q) {X : Set V}
    (hX : X ⊆ Q) {x y : V} (hx : x ∈ X) (hy : y ∈ Q) (hyX : y ∉ X) :
    ∃ a1 b1 b2 a2, IsSquare H P Q a1 b1 b2 a2 ∧ b1 ∈ X ∧ b2 ∉ X :=
  hs.2.2.2 X hX ⟨x, hx⟩ ⟨y, hy, hyX⟩
variable {A B C D : Set V}
theorem A_hasB (hK : IsCube G A B C D) {a : V} (ha : a ∈ A) : ∃ b ∈ B, G.Adj a b := by
  obtain ⟨b1, b2, a2, h⟩ := sq_left hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha
  exact ⟨b1, h.2.2.1, h.2.2.2.2.1⟩
theorem A_nonB (hK : IsCube G A B C D) {a : V} (ha : a ∈ A) : ∃ b ∈ B, ¬ G.Adj a b := by
  obtain ⟨b1, b2, a2, h⟩ := sq_left hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha
  exact ⟨b2, h.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
theorem B_hasA (hK : IsCube G A B C D) {b : V} (hb : b ∈ B) : ∃ a ∈ A, G.Adj b a := by
  obtain ⟨a1, b2, a2, h⟩ := sq_right hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb
  exact ⟨a1, h.1, h.2.2.2.2.1.symm⟩
theorem B_nonA (hK : IsCube G A B C D) {b : V} (hb : b ∈ B) : ∃ a ∈ A, ¬ G.Adj b a := by
  obtain ⟨a1, b2, a2, h⟩ := sq_right hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb
  exact ⟨a2, h.2.1, h.2.2.2.2.2.2.2.2.2⟩
theorem C_hasD (hK : IsCube G A B C D) {c : V} (hc : c ∈ C) : ∃ d ∈ D, G.Adj c d := by
  obtain ⟨d1, d2, c2, h⟩ := sq_left hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hc
  exact ⟨d2, h.2.2.2.1, adj_of_ncadj (ne_of_disj hK.2.2.2.2.2.2.2.2.2.1 hc h.2.2.2.1)
    h.2.2.2.2.2.2.2.2.1⟩
theorem C_nonD (hK : IsCube G A B C D) {c : V} (hc : c ∈ C) : ∃ d ∈ D, ¬ G.Adj c d := by
  obtain ⟨d1, d2, c2, h⟩ := sq_left hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hc
  exact ⟨d1, h.2.2.1, nadj_of_cadj h.2.2.2.2.1⟩
theorem D_hasC (hK : IsCube G A B C D) {d : V} (hd : d ∈ D) : ∃ c ∈ C, G.Adj d c := by
  obtain ⟨c1, d2, c2, h⟩ := sq_right hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hd
  exact ⟨c2, h.2.1, adj_of_ncadj (ne_of_disj hK.2.2.2.2.2.2.2.2.2.1 h.2.1 hd).symm
    h.2.2.2.2.2.2.2.2.2⟩
theorem D_nonC (hK : IsCube G A B C D) {d : V} (hd : d ∈ D) : ∃ c ∈ C, ¬ G.Adj d c := by
  obtain ⟨c1, d2, c2, h⟩ := sq_right hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hd
  exact ⟨c1, h.1, fun e => nadj_of_cadj h.2.2.2.2.1 e.symm⟩
theorem minor_comp {v x y : V} (hm : MinorShape G A B C D (Attach G A B C D {v}))
    (hx : x ∈ A ∪ C) (hy : y ∈ B ∪ D) (hvx : G.Adj v x) (hvy : G.Adj v y) : G.Adj x y := by
  refine hm.2 x ⟨⟨?_, v, rfl, hvx⟩, hx⟩ y ⟨⟨?_, v, rfl, hvy⟩, hy⟩
  · rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · rcases hy with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
theorem minor_AD (hK : IsCube G A B C D) {v a d : V}
    (hm : MinorShape G A B C D (Attach G A B C D {v})) (ha : a ∈ A) (hd : d ∈ D)
    (hva : G.Adj v a) (hvd : G.Adj v d) : False := by
  have hxa : a ∈ Attach G A B C D {v} := ⟨Or.inl ha, v, rfl, hva⟩
  have hxd : d ∈ Attach G A B C D {v} := ⟨Or.inr (Or.inr (Or.inr hd)), v, rfl, hvd⟩
  obtain ⟨ea1, ea2, ea3, -, -, -⟩ := disj6 hK a
  obtain ⟨-, -, ed3, -, ed5, ed6⟩ := disj6 hK d
  rcases hm.1 with h | h | h | h
  · rcases h hxd with h' | h'
    · exact ed3 h' hd
    · exact ed5 h' hd
  · rcases h hxa with h' | h'
    · exact ea2 ha h'
    · exact ea3 ha h'
  · rcases h hxd with h' | h'
    · exact ed3 h' hd
    · exact ed6 h' hd
  · rcases h hxa with h' | h'
    · exact ea1 ha h'
    · exact ea3 ha h'
theorem minor_BC (hK : IsCube G A B C D) {v b c : V}
    (hm : MinorShape G A B C D (Attach G A B C D {v})) (hb : b ∈ B) (hc : c ∈ C)
    (hvb : G.Adj v b) (hvc : G.Adj v c) : False := by
  have hxb : b ∈ Attach G A B C D {v} := ⟨Or.inr (Or.inl hb), v, rfl, hvb⟩
  have hxc : c ∈ Attach G A B C D {v} := ⟨Or.inr (Or.inr (Or.inl hc)), v, rfl, hvc⟩
  obtain ⟨eb1, -, -, eb4, eb5, -⟩ := disj6 hK b
  obtain ⟨-, ec2, -, ec4, -, ec6⟩ := disj6 hK c
  rcases hm.1 with h | h | h | h
  · rcases h hxc with h' | h'
    · exact ec2 h' hc
    · exact ec4 h' hc
  · rcases h hxb with h' | h'
    · exact eb4 hb h'
    · exact eb5 hb h'
  · rcases h hxb with h' | h'
    · exact eb1 h' hb
    · exact eb4 hb h'
  · rcases h hxc with h' | h'
    · exact ec4 h' hc
    · exact ec6 hc h'
theorem sqconn_ext {H : SimpleGraph V} {P Q : Set V} (hs : IsSquareConnected H P Q) {v w : V}
    (hvP : v ∉ P) (hwQ : w ∉ Q)
    (s1 : ∃ x y p, IsSquare H (insert v P) (insert w Q) v x y p ∧ p ∈ P)
    (s2 : ∃ x q y, IsSquare H (insert v P) (insert w Q) x w q y ∧ q ∈ Q) :
    IsSquareConnected H (insert v P) (insert w Q) := by
  obtain ⟨x1, y1, p, hs1, hp⟩ := s1
  obtain ⟨x2, q, y2, hs2, hq⟩ := s2
  refine ⟨⟨v, Set.mem_insert _ _, p, Set.mem_insert_of_mem _ hp, fun e => hvP (e ▸ hp)⟩,
    ⟨w, Set.mem_insert _ _, q, Set.mem_insert_of_mem _ hq, fun e => hwQ (e ▸ hq)⟩, ?_, ?_⟩
  · intro X hX ⟨x, hx⟩ ⟨y, hy, hyX⟩
    by_cases hvX : v ∈ X
    · by_cases hXP : ∃ z ∈ P, z ∈ X
      · obtain ⟨z, hzP, hzX⟩ := hXP
        have hyP : y ∈ P := by
          rcases hy with h | h
          · exact absurd (h ▸ hvX) hyX
          · exact h
        obtain ⟨a1, b1, b2, a2, hsq, ha1, ha2⟩ :=
          sq_partA hs (X := X ∩ P) Set.inter_subset_right ⟨hzX, hzP⟩ hyP (fun h => hyX h.1)
        exact ⟨a1, b1, b2, a2, square_mono (Set.subset_insert _ _) (Set.subset_insert _ _) hsq,
          ha1.1, fun h => ha2 ⟨h, hsq.2.1⟩⟩
      · push Not at hXP
        exact ⟨v, x1, y1, p, hs1, hvX, hXP p hp⟩
    · have hXP : X ⊆ P := by
        intro z hz
        rcases hX hz with h | h
        · exact absurd (h ▸ hz) hvX
        · exact h
      by_cases hPX : ∃ z ∈ P, z ∉ X
      · obtain ⟨z, hzP, hzX⟩ := hPX
        obtain ⟨a1, b1, b2, a2, hsq, ha1, ha2⟩ := sq_partA hs hXP hx hzP hzX
        exact ⟨a1, b1, b2, a2, square_mono (Set.subset_insert _ _) (Set.subset_insert _ _) hsq,
          ha1, ha2⟩
      · push Not at hPX
        exact ⟨p, y1, x1, v, square_rev hs1, hPX p hp, hvX⟩
  · intro X hX ⟨x, hx⟩ ⟨y, hy, hyX⟩
    by_cases hwX : w ∈ X
    · by_cases hXQ : ∃ z ∈ Q, z ∈ X
      · obtain ⟨z, hzQ, hzX⟩ := hXQ
        have hyQ : y ∈ Q := by
          rcases hy with h | h
          · exact absurd (h ▸ hwX) hyX
          · exact h
        obtain ⟨a1, b1, b2, a2, hsq, hb1, hb2⟩ :=
          sq_partB hs (X := X ∩ Q) Set.inter_subset_right ⟨hzX, hzQ⟩ hyQ (fun h => hyX h.1)
        exact ⟨a1, b1, b2, a2, square_mono (Set.subset_insert _ _) (Set.subset_insert _ _) hsq,
          hb1.1, fun h => hb2 ⟨h, hsq.2.2.2.1⟩⟩
      · push Not at hXQ
        exact ⟨x2, w, q, y2, hs2, hwX, hXQ q hq⟩
    · have hXQ : X ⊆ Q := by
        intro z hz
        rcases hX hz with h | h
        · exact absurd (h ▸ hz) hwX
        · exact h
      by_cases hQX : ∃ z ∈ Q, z ∉ X
      · obtain ⟨z, hzQ, hzX⟩ := hQX
        obtain ⟨a1, b1, b2, a2, hsq, hb1, hb2⟩ := sq_partB hs hXQ hx hzQ hzX
        exact ⟨a1, b1, b2, a2, square_mono (Set.subset_insert _ _) (Set.subset_insert _ _) hsq,
          hb1, hb2⟩
      · push Not at hQX
        exact ⟨y2, q, w, x2, square_rev hs2, hQX q hq, hwX⟩
theorem ext_CD (hK : IsMaximalCube G A B C D) {v w : V}
    (hv : v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) (hw : w ∉ A ∧ w ∉ B ∧ w ∉ C ∧ w ∉ D) (hvw : v ≠ w)
    (hvA : ∀ a ∈ A, G.Adj v a) (hvB : ∀ b ∈ B, ¬ G.Adj v b)
    (hwB : ∀ b ∈ B, G.Adj w b) (hwA : ∀ a ∈ A, ¬ G.Adj w a)
    (s1 : ∃ x y p, IsSquare Gᶜ (insert v C) (insert w D) v x y p ∧ p ∈ C)
    (s2 : ∃ x q y, IsSquare Gᶜ (insert v C) (insert w D) x w q y ∧ q ∈ D) : False := by
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  have hcube : IsCube G A B (insert v C) (insert w D) := by
    refine ⟨nA, nB, ⟨v, Set.mem_insert _ _⟩, ⟨w, Set.mem_insert _ _⟩, dAB, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, sAB, sqconn_ext sCD hv.2.2.1 hw.2.2.2 s1 s2⟩
    · rw [Set.disjoint_insert_right]; exact ⟨hv.1, dAC⟩
    · rw [Set.disjoint_insert_right]; exact ⟨hw.1, dAD⟩
    · rw [Set.disjoint_insert_right]; exact ⟨hv.2.1, dBC⟩
    · rw [Set.disjoint_insert_right]; exact ⟨hw.2.1, dBD⟩
    · rw [Set.disjoint_insert_left, Set.disjoint_insert_right]
      exact ⟨fun h => h.elim hvw hv.2.2.2, hw.2.2.1, dCD⟩
    · intro a ha c hc
      rcases hc with rfl | hc
      · exact (hvA a ha).symm
      · exact cAC a ha c hc
    · intro b hb d hd
      rcases hd with rfl | hd
      · exact (hwB b hb).symm
      · exact cBD b hb d hd
    · intro a ha d hd
      rcases hd with rfl | hd
      · exact fun h => hwA a ha h.symm
      · exact aAD a ha d hd
    · intro b hb c hc
      rcases hc with rfl | hc
      · exact fun h => hvB b hb h.symm
      · exact aBC b hb c hc
  obtain ⟨-, -, e3, -⟩ := hK.2 A B (insert v C) (insert w D) hcube le_rfl le_rfl
    (Set.subset_insert _ _) (Set.subset_insert _ _)
  exact hv.2.2.1 (e3 ▸ Set.mem_insert v C)
theorem ext_free (hK : IsMaximalCube G A B C D) {v w : V}
    (hv : v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) (hw : w ∉ A ∧ w ∉ B ∧ w ∉ C ∧ w ∉ D) (hvw : G.Adj v w)
    (hvA : ∀ a ∈ A, G.Adj v a) (hvB : ∀ b ∈ B, ¬ G.Adj v b)
    (hwB : ∀ b ∈ B, G.Adj w b) (hwA : ∀ a ∈ A, ¬ G.Adj w a)
    (hvC : ∀ c ∈ C, ¬ G.Adj v c) (hvD : ∀ d ∈ D, ¬ G.Adj v d)
    (hwC : ∀ c ∈ C, ¬ G.Adj w c) (hwD : ∀ d ∈ D, ¬ G.Adj w d) : False := by
  obtain ⟨c, hc, d, hd, hcd⟩ := adj_CD hK.1
  have hsq : IsSquare Gᶜ (insert v C) (insert w D) v d w c :=
    ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ hc, Set.mem_insert_of_mem _ hd,
      Set.mem_insert _ _, cadj_of (fun e => hv.2.2.2 (e ▸ hd)) (hvD d hd),
      cadj_of (fun e => hw.2.2.2 (e ▸ hd)) (fun h => hwD d hd h.symm),
      cadj_of (fun e => hw.2.2.1 (e ▸ hc)) (hwC c hc),
      cadj_of (fun e => hv.2.2.1 (e ▸ hc)) (fun h => hvC c hc h.symm),
      ncadj_of_adj hvw, ncadj_of_adj hcd.symm⟩
  exact ext_CD hK hv hw hvw.ne hvA hvB hwB hwA ⟨d, w, c, hsq, hc⟩ ⟨c, d, v, square_rev hsq, hd⟩
end tools
section paths
variable {G : SimpleGraph V}
theorem indp2 {x0 x1 : V} (e01 : G.Adj x0 x1) : IsInducedPath G [x0, x1] := by
  refine ⟨by simp, by simp [e01.ne], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [e01, e01.symm]
theorem indp3 {x0 x1 x2 : V} (e01 : G.Adj x0 x1) (e12 : G.Adj x1 x2) (n02 : ¬ G.Adj x0 x2)
    (d02 : x0 ≠ x2) : IsInducedPath G [x0, x1, x2] := by
  have n20 : ¬ G.Adj x2 x0 := fun h => n02 h.symm
  refine ⟨by simp, by simp [e01.ne, e12.ne, d02], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [e01, e12, e01.symm, e12.symm, n02, n20]
theorem indp4 {x0 x1 x2 x3 : V} (e01 : G.Adj x0 x1) (e12 : G.Adj x1 x2)
    (e23 : G.Adj x2 x3) (n02 : ¬ G.Adj x0 x2) (n03 : ¬ G.Adj x0 x3) (n13 : ¬ G.Adj x1 x3) :
    IsInducedPath G [x0, x1, x2, x3] := by
  have d02 : x0 ≠ x2 := fun h => n03 (h ▸ e23)
  have d03 : x0 ≠ x3 := fun h => n02 (h ▸ e23.symm)
  have d13 : x1 ≠ x3 := fun h => n03 (h ▸ e01)
  have n20 : ¬ G.Adj x2 x0 := fun h => n02 h.symm
  have n30 : ¬ G.Adj x3 x0 := fun h => n03 h.symm
  have n31 : ¬ G.Adj x3 x1 := fun h => n13 h.symm
  refine ⟨by simp, by simp [e01.ne, e12.ne, e23.ne, d02, d03, d13], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [e01, e12, e23, e01.symm, e12.symm, e23.symm, n02, n03, n13, n20, n30, n31]
theorem indp5 {x0 x1 x2 x3 x4 : V} (e01 : G.Adj x0 x1) (e12 : G.Adj x1 x2)
    (e23 : G.Adj x2 x3) (e34 : G.Adj x3 x4) (n02 : ¬ G.Adj x0 x2) (n03 : ¬ G.Adj x0 x3)
    (n04 : ¬ G.Adj x0 x4) (n13 : ¬ G.Adj x1 x3) (n14 : ¬ G.Adj x1 x4) (n24 : ¬ G.Adj x2 x4) :
    IsInducedPath G [x0, x1, x2, x3, x4] := by
  have d02 : x0 ≠ x2 := fun h => n03 (h ▸ e23)
  have d03 : x0 ≠ x3 := fun h => n04 (h ▸ e34)
  have d04 : x0 ≠ x4 := fun h => n03 (h ▸ e34.symm)
  have d13 : x1 ≠ x3 := fun h => n03 (h ▸ e01)
  have d14 : x1 ≠ x4 := fun h => n04 (h ▸ e01)
  have d24 : x2 ≠ x4 := fun h => n14 (h ▸ e12)
  have n20 : ¬ G.Adj x2 x0 := fun h => n02 h.symm
  have n30 : ¬ G.Adj x3 x0 := fun h => n03 h.symm
  have n40 : ¬ G.Adj x4 x0 := fun h => n04 h.symm
  have n31 : ¬ G.Adj x3 x1 := fun h => n13 h.symm
  have n41 : ¬ G.Adj x4 x1 := fun h => n14 h.symm
  have n42 : ¬ G.Adj x4 x2 := fun h => n24 h.symm
  refine ⟨by simp, by simp [e01.ne, e12.ne, e23.ne, e34.ne, d02, d03, d04, d13, d14, d24], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [e01, e12, e23, e34, e01.symm, e12.symm, e23.symm, e34.symm, n02, n03, n04, n13, n14,
      n24, n20, n30, n40, n31, n41, n42]
theorem hole_gen (hB : SPGT.RR.NoOdd G) {q : ℕ → V} {m : ℕ} (hq : SPGT.RR.IP G q m)
    {L : List V} {x : V} (hL : IsInducedPath G L) (hd : ∀ i ≤ m, ∀ y ∈ L, q i ≠ y)
    (hc : ∀ i ≤ m, ∀ j, j < L.length →
      (G.Adj (q i) (L.getD j x) ↔ (i = m ∧ j = 0) ∨ (i = 0 ∧ j = L.length - 1)))
    (h4 : 4 ≤ m + L.length + 1) : Even (m + L.length + 1) := by
  have hpos : 0 < L.length := List.length_pos_iff.mpr hL.1
  have hr := SPGT.RR.IP_of_isInducedPath hL x
  have hh := SPGT.RR.hole_of_append hq hr
    (fun i j hi hj => hd i hi _ (by
      rw [SPGT.RR.getD_eq_getElem' x (show j < L.length by omega)]; exact List.getElem_mem _))
    (fun i j hi hj => hc i hi j (by omega)) (by omega)
  have := hh.even hB
  have e : m + (L.length - 1) + 2 = m + L.length + 1 := by omega
  rwa [e] at this
theorem hole2 (hB : SPGT.RR.NoOdd G) {q : ℕ → V} {m : ℕ} (hq : SPGT.RR.IP G q m) (hm : 1 ≤ m)
    {x0 x1 : V} (e01 : G.Adj x0 x1) (hd : ∀ i ≤ m, q i ≠ x0 ∧ q i ≠ x1)
    (c0 : ∀ i ≤ m, G.Adj (q i) x0 ↔ i = m) (c1 : ∀ i ≤ m, G.Adj (q i) x1 ↔ i = 0) :
    Even (m + 3) := by
  have := hole_gen (x := x0) hB hq (indp2 e01)
    (fun i hi y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact (hd i hi).1
      · exact (hd i hi).2)
    (fun i hi j hj => by
      simp only [List.length_cons, List.length_nil] at hj ⊢
      interval_cases j
      · simp [c0 i hi]
      · simp [c1 i hi])
    (by simp only [List.length_cons, List.length_nil]; omega)
  simpa using this
theorem hole3 (hB : SPGT.RR.NoOdd G) {q : ℕ → V} {m : ℕ} (hq : SPGT.RR.IP G q m)
    {x0 x1 x2 : V} (e01 : G.Adj x0 x1) (e12 : G.Adj x1 x2) (n02 : ¬ G.Adj x0 x2)
    (d02 : x0 ≠ x2) (hd : ∀ i ≤ m, q i ≠ x0 ∧ q i ≠ x1 ∧ q i ≠ x2)
    (c0 : ∀ i ≤ m, G.Adj (q i) x0 ↔ i = m) (c1 : ∀ i ≤ m, ¬ G.Adj (q i) x1)
    (c2 : ∀ i ≤ m, G.Adj (q i) x2 ↔ i = 0) : Even (m + 4) := by
  have := hole_gen (x := x0) hB hq (indp3 e01 e12 n02 d02)
    (fun i hi y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact (hd i hi).1
      · exact (hd i hi).2.1
      · exact (hd i hi).2.2)
    (fun i hi j hj => by
      simp only [List.length_cons, List.length_nil] at hj ⊢
      interval_cases j
      · simp [c0 i hi]
      · simp [c1 i hi]
      · simp [c2 i hi])
    (by simp)
  simpa using this
theorem hole4 (hB : SPGT.RR.NoOdd G) {q : ℕ → V} {m : ℕ} (hq : SPGT.RR.IP G q m)
    {x0 x1 x2 x3 : V} (e01 : G.Adj x0 x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3)
    (n02 : ¬ G.Adj x0 x2) (n03 : ¬ G.Adj x0 x3) (n13 : ¬ G.Adj x1 x3)
    (hd : ∀ i ≤ m, q i ≠ x0 ∧ q i ≠ x1 ∧ q i ≠ x2 ∧ q i ≠ x3)
    (c0 : ∀ i ≤ m, G.Adj (q i) x0 ↔ i = m) (c1 : ∀ i ≤ m, ¬ G.Adj (q i) x1)
    (c2 : ∀ i ≤ m, ¬ G.Adj (q i) x2) (c3 : ∀ i ≤ m, G.Adj (q i) x3 ↔ i = 0) :
    Even (m + 5) := by
  have := hole_gen (x := x0) hB hq (indp4 e01 e12 e23 n02 n03 n13)
    (fun i hi y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact (hd i hi).1
      · exact (hd i hi).2.1
      · exact (hd i hi).2.2.1
      · exact (hd i hi).2.2.2)
    (fun i hi j hj => by
      simp only [List.length_cons, List.length_nil] at hj ⊢
      interval_cases j
      · simp [c0 i hi]
      · simp [c1 i hi]
      · simp [c2 i hi]
      · simp [c3 i hi])
    (by simp)
  simpa using this
theorem hole5 (hB : SPGT.RR.NoOdd G) {q : ℕ → V} {m : ℕ} (hq : SPGT.RR.IP G q m)
    {x0 x1 x2 x3 x4 : V} (e01 : G.Adj x0 x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3)
    (e34 : G.Adj x3 x4) (n02 : ¬ G.Adj x0 x2) (n03 : ¬ G.Adj x0 x3) (n04 : ¬ G.Adj x0 x4)
    (n13 : ¬ G.Adj x1 x3) (n14 : ¬ G.Adj x1 x4) (n24 : ¬ G.Adj x2 x4)
    (hd : ∀ i ≤ m, q i ≠ x0 ∧ q i ≠ x1 ∧ q i ≠ x2 ∧ q i ≠ x3 ∧ q i ≠ x4)
    (c0 : ∀ i ≤ m, G.Adj (q i) x0 ↔ i = m) (c1 : ∀ i ≤ m, ¬ G.Adj (q i) x1)
    (c2 : ∀ i ≤ m, ¬ G.Adj (q i) x2) (c3 : ∀ i ≤ m, ¬ G.Adj (q i) x3)
    (c4 : ∀ i ≤ m, G.Adj (q i) x4 ↔ i = 0) : Even (m + 6) := by
  have := hole_gen (x := x0) hB hq (indp5 e01 e12 e23 e34 n02 n03 n04 n13 n14 n24)
    (fun i hi y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact (hd i hi).1
      · exact (hd i hi).2.1
      · exact (hd i hi).2.2.1
      · exact (hd i hi).2.2.2.1
      · exact (hd i hi).2.2.2.2)
    (fun i hi j hj => by
      simp only [List.length_cons, List.length_nil] at hj ⊢
      interval_cases j
      · simp [c0 i hi]
      · simp [c1 i hi]
      · simp [c2 i hi]
      · simp [c3 i hi]
      · simp [c4 i hi])
    (by simp)
  simpa using this
theorem ip_cons {q : ℕ → V} {m : ℕ} (hq : SPGT.RR.IP G q m) {a : V} (hd : ∀ j ≤ m, a ≠ q j)
    (hc : ∀ j ≤ m, G.Adj a (q j) ↔ j = 0) :
    SPGT.RR.IP G (fun t => if t = 0 then a else q (t - 1)) (m + 1) := by
  have h := SPGT.RR.IP.append (SPGT.RR.IP.single G a) hq (fun i j _ hj => hd j hj)
    (fun i j hi hj => by rw [hc j hj]; omega)
  have e : (SPGT.RR.app (fun _ => a) 0 q) = (fun t => if t = 0 then a else q (t - 1)) := by
    funext t
    by_cases ht : t = 0
    · subst ht; simp [SPGT.RR.app]
    · simp [SPGT.RR.app, ht]
  rw [e] at h
  simpa using h
theorem ip_snoc {q : ℕ → V} {m : ℕ} (hq : SPGT.RR.IP G q m) {b : V} (hd : ∀ j ≤ m, q j ≠ b)
    (hc : ∀ j ≤ m, G.Adj (q j) b ↔ j = m) :
    SPGT.RR.IP G (fun t => if t ≤ m then q t else b) (m + 1) := by
  have h := SPGT.RR.IP.append hq (SPGT.RR.IP.single G b) (fun i j hi _ => hd i hi)
    (fun i j hi hj => by rw [hc i hi]; omega)
  have e : (SPGT.RR.app q m (fun _ => b)) = (fun t => if t ≤ m then q t else b) := by
    funext t; simp [SPGT.RR.app]
  rw [e] at h
  simpa using h
theorem rmap_head (r : ℕ → V) (ℓ : ℕ) : ((List.range (ℓ + 1)).map r).head? = some (r 0) := by
  rw [List.head?_eq_getElem?]; simp
theorem rmap_last (r : ℕ → V) (ℓ : ℕ) :
    ((List.range (ℓ + 1)).map r).getLast? = some (r ℓ) := by
  rw [List.getLast?_eq_getElem?]; simp
theorem rmap_mem {r : ℕ → V} {ℓ : ℕ} {x : V} :
    x ∈ (List.range (ℓ + 1)).map r ↔ ∃ t ≤ ℓ, r t = x := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
theorem long_prism {q : ℕ → V} {m : ℕ} (hq : SPGT.RR.IP G q m) (hm : 2 ≤ m)
    {x1 y1 x2 y2 : V} (hx1 : ∀ t ≤ m, G.Adj (q t) x1 ↔ t = 0)
    (hx2 : ∀ t ≤ m, G.Adj (q t) x2 ↔ t = 0) (hy1 : ∀ t ≤ m, G.Adj (q t) y1 ↔ t = m)
    (hy2 : ∀ t ≤ m, G.Adj (q t) y2 ↔ t = m)
    (hne : ∀ t ≤ m, q t ≠ x1 ∧ q t ≠ y1 ∧ q t ≠ x2 ∧ q t ≠ y2)
    (e1 : G.Adj x1 y1) (e2 : G.Adj x2 y2) (ex : G.Adj x1 x2) (ey : G.Adj y1 y2)
    (n12 : ¬ G.Adj x1 y2) (n21 : ¬ G.Adj x2 y1) : ContainsLongPrism G := by
  set L0 := (List.range (m + 1)).map q with hL0
  have hxy1 : x1 ≠ y2 := by
    intro e
    have h := (hx1 0 (by omega)).2 rfl
    rw [e, hy2 0 (by omega)] at h
    omega
  have hxy2 : x2 ≠ y1 := by
    intro e
    have h := (hx2 0 (by omega)).2 rfl
    rw [e, hy1 0 (by omega)] at h
    omega
  have hd0 : ∀ t ≤ m, L0.head? = some (q t) ↔ t = 0 := by
    intro t ht
    rw [hL0, rmap_head, Option.some.injEq]
    constructor
    · intro h; exact (hq.inj 0 t (by omega) ht h).symm
    · rintro rfl; rfl
  have hl0 : ∀ t ≤ m, L0.getLast? = some (q t) ↔ t = m := by
    intro t ht
    rw [hL0, rmap_last, Option.some.injEq]
    constructor
    · intro h; exact (hq.inj m t le_rfl ht h).symm
    · rintro rfl; rfl
  have hm0 : ∀ x, x ∈ L0 ↔ ∃ t ≤ m, q t = x := fun x => rmap_mem
  refine ⟨![L0, [x1, y1], [x2, y2]], ⟨?_, ?_, ?_⟩, 0, by simp [hL0]; omega⟩
  · intro i
    fin_cases i
    · exact ⟨SPGT.RR.isInducedPath_of_IP hq, by simp [hL0]; omega⟩
    · exact ⟨indp2 e1, by simp⟩
    · exact ⟨indp2 e2, by simp⟩
  · intro i j hij x hx hx'
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · obtain ⟨t, ht, rfl⟩ := (hm0 x).1 hx
      simp at hx'
      rcases hx' with h | h
      · exact (hne t ht).1 h
      · exact (hne t ht).2.1 h
    · obtain ⟨t, ht, rfl⟩ := (hm0 x).1 hx
      simp at hx'
      rcases hx' with h | h
      · exact (hne t ht).2.2.1 h
      · exact (hne t ht).2.2.2 h
    · obtain ⟨t, ht, rfl⟩ := (hm0 x).1 hx'
      simp at hx
      rcases hx with h | h
      · exact (hne t ht).1 h
      · exact (hne t ht).2.1 h
    · exact absurd rfl hij
    · simp at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h
      · exact ex.ne h
      · exact hxy1 h
      · exact hxy2 h.symm
      · exact ey.ne h
    · obtain ⟨t, ht, rfl⟩ := (hm0 x).1 hx'
      simp at hx
      rcases hx with h | h
      · exact (hne t ht).2.2.1 h
      · exact (hne t ht).2.2.2 h
    · simp at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h
      · exact ex.ne h.symm
      · exact hxy2 h
      · exact hxy1 h.symm
      · exact ey.ne h.symm
    · exact absurd rfl hij
  · have sw : ∀ P Q : List V, (∀ x ∈ P, ∀ y ∈ Q, G.Adj x y ↔
        (P.head? = some x ∧ Q.head? = some y) ∨ (P.getLast? = some x ∧ Q.getLast? = some y)) →
        ∀ x ∈ Q, ∀ y ∈ P, G.Adj x y ↔
        (Q.head? = some x ∧ P.head? = some y) ∨ (Q.getLast? = some x ∧ P.getLast? = some y) := by
      intro P Q h x hx y hy
      rw [G.adj_comm, h y hy x hx, and_comm, and_comm (a := P.getLast? = some y)]
    have c01 : ∀ x ∈ L0, ∀ y ∈ [x1, y1], G.Adj x y ↔ (L0.head? = some x ∧ [x1, y1].head? = some y)
        ∨ (L0.getLast? = some x ∧ [x1, y1].getLast? = some y) := by
      intro x hx y hy
      obtain ⟨t, ht, rfl⟩ := (hm0 x).1 hx
      rw [hd0 t ht, hl0 t ht]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · rw [hx1 t ht]; simp [e1.ne.symm]
      · rw [hy1 t ht]; simp [e1.ne]
    have c02 : ∀ x ∈ L0, ∀ y ∈ [x2, y2], G.Adj x y ↔ (L0.head? = some x ∧ [x2, y2].head? = some y)
        ∨ (L0.getLast? = some x ∧ [x2, y2].getLast? = some y) := by
      intro x hx y hy
      obtain ⟨t, ht, rfl⟩ := (hm0 x).1 hx
      rw [hd0 t ht, hl0 t ht]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · rw [hx2 t ht]; simp [e2.ne.symm]
      · rw [hy2 t ht]; simp [e2.ne]
    have c12 : ∀ x ∈ [x1, y1], ∀ y ∈ [x2, y2], G.Adj x y ↔
        ([x1, y1].head? = some x ∧ [x2, y2].head? = some y)
        ∨ ([x1, y1].getLast? = some x ∧ [x2, y2].getLast? = some y) := by
      intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      have n21' : ¬ G.Adj y1 x2 := fun h => n21 h.symm
      have n12' : ¬ G.Adj y2 x1 := fun h => n12 h.symm
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [ex, ey, n12, n21, n12', n21', e1.ne, e2.ne, e1.ne.symm, e2.ne.symm, hxy1, hxy1.symm, hxy2,
          hxy2.symm, ex.ne, ey.ne, ex.ne.symm, ey.ne.symm]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact c01
    · exact c02
    · exact sw _ _ c01
    · exact absurd rfl hij
    · exact c12
    · exact sw _ _ c02
    · exact sw _ _ c12
    · exact absurd rfl hij
end paths
end S14R
open StrongPerfectGraph.Main SPGT SPGT.S14
namespace S14R
variable {V : Type*}
theorem par {a b : ℕ} (h1 : Even a) (h2 : Even b) (h : b = a + 1) : False := by
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2; omega
structure PathCtx (G : SimpleGraph V) (A B C D : Set V) (q : ℕ → V) (m : ℕ) : Prop where
  ip : SPGT.RR.IP G q m
  m1 : 1 ≤ m
  out : ∀ t ≤ m, q t ∉ A ∧ q t ∉ B ∧ q t ∉ C ∧ q t ∉ D
  minor : ∀ t ≤ m, MinorShape G A B C D (Attach G A B C D {q t})
  a0 : ∃ a ∈ A, G.Adj (q 0) a
  dm : ∃ d ∈ D, G.Adj (q m) d
  onlyA : ∀ t ≤ m, 0 < t → ∀ a ∈ A, ¬ G.Adj (q t) a
  onlyD : ∀ t < m, ∀ d ∈ D, ¬ G.Adj (q t) d
section ctx
variable {G : SimpleGraph V} {A B C D : Set V} {q : ℕ → V} {m : ℕ}
theorem PathCtx.ne (h : PathCtx G A B C D q m) {t : ℕ} (ht : t ≤ m) {x : V}
    (hx : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) : q t ≠ x := by
  rintro rfl
  obtain ⟨h1, h2, h3, h4⟩ := h.out t ht
  rcases hx with h | h | h | h <;> contradiction
theorem PathCtx.adjA0 (h : PathCtx G A B C D q m) {a : V} (ha : a ∈ A) (h0 : G.Adj (q 0) a) :
    ∀ i ≤ m, G.Adj (q i) a ↔ i = 0 := fun i hi =>
  ⟨fun hh => by by_contra hne; exact h.onlyA i hi (by omega) a ha hh, fun e => e ▸ h0⟩
theorem PathCtx.nA (h : PathCtx G A B C D q m) {a : V} (ha : a ∈ A) (h0 : ¬ G.Adj (q 0) a) :
    ∀ i ≤ m, ¬ G.Adj (q i) a := fun i hi hh => by
  rcases Nat.eq_zero_or_pos i with rfl | hp
  · exact h0 hh
  · exact h.onlyA i hi hp a ha hh
theorem PathCtx.adjDm (h : PathCtx G A B C D q m) {d : V} (hd : d ∈ D) (h0 : G.Adj (q m) d) :
    ∀ i ≤ m, G.Adj (q i) d ↔ i = m := fun i hi =>
  ⟨fun hh => by by_contra hne; exact h.onlyD i (by omega) d hd hh, fun e => e ▸ h0⟩
theorem PathCtx.nD (h : PathCtx G A B C D q m) {d : V} (hd : d ∈ D) (h0 : ¬ G.Adj (q m) d) :
    ∀ i ≤ m, ¬ G.Adj (q i) d := fun i hi hh => by
  rcases Nat.lt_or_ge i m with hp | hp
  · exact h.onlyD i hp d hd hh
  · have : i = m := by omega
    subst this; exact h0 hh
theorem PathCtx.sub (h : PathCtx G A B C D q m) {i : ℕ} (hi : i ≤ m) : SPGT.RR.IP G q i := by
  simpa using h.ip.sub 0 i (by omega) hi
end ctx
section case1
variable {G : SimpleGraph V} {A B C D : Set V} {q : ℕ → V} {m : ℕ}
theorem case1 (hG : F5 G) (hK : IsMaximalCube G A B C D) (h : PathCtx G A B C D q m)
    (noC : ∀ t ≤ m, ∀ c ∈ C, ¬ G.Adj (q t) c) : False := by
  classical
  have hK1 := hK.1
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  have hB := noOdd hG.1.1
  have hm1 := h.m1
  obtain ⟨a, ha, hqa⟩ := h.a0
  obtain ⟨d, hd, hqd⟩ := h.dm
  obtain ⟨c, hc, hdc⟩ := D_hasC hK1 hd
  have hev : Even (m + 4) := hole3 hB h.ip (x0 := d) (x1 := c) (x2 := a) hdc (cAC a ha c hc).symm
    (fun e => aAD a ha d hd e.symm) (ne_of_disj dAD ha hd).symm
    (fun i hi => ⟨h.ne hi (Or.inr (Or.inr (Or.inr hd))), h.ne hi (Or.inr (Or.inr (Or.inl hc))),
      h.ne hi (Or.inl ha)⟩)
    (h.adjDm hd hqd) (fun i hi => noC i hi c hc) (h.adjA0 ha hqa)
  by_cases hAc : ∀ a' ∈ A, G.Adj (q 0) a'
  · have q0B : ∀ b ∈ B, ¬ G.Adj (q 0) b := fun b hb hh => by
      obtain ⟨a', ha', hn⟩ := B_nonA hK1 hb
      exact hn (minor_comp (h.minor 0 (by omega)) (Or.inl ha') (Or.inl hb) (hAc a' ha') hh).symm
    by_cases hBq : ∃ t, t ≤ m ∧ ∃ b ∈ B, G.Adj (q t) b
    · set i := Nat.find hBq with hi_def
      obtain ⟨him, b, hb, hqb⟩ := Nat.find_spec hBq
      have hmin : ∀ t < i, ∀ b' ∈ B, ¬ G.Adj (q t) b' := fun t ht b' hb' hh =>
        Nat.find_min hBq ht ⟨by omega, b', hb', hh⟩
      have hi0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · exact absurd (h0 ▸ hqb) (q0B b hb)
        · exact h0
      have hQ := h.sub him
      by_cases hcomp : ∀ b' ∈ B, G.Adj (q i) b'
      · obtain ⟨a1, b1, b2, a2, hs⟩ := sq_exists sAB
        obtain ⟨ha1, ha2, hb1, hb2, e1, e12, e2, e21, n1, n2⟩ := hs
        have hyB : ∀ b' ∈ B, ∀ t ≤ i, G.Adj (q t) b' ↔ t = i := fun b' hb' t ht =>
          ⟨fun hh => by by_contra hne; exact hmin t (by omega) b' hb' hh,
            fun e => e ▸ hcomp b' hb'⟩
        rcases Nat.lt_or_ge i 2 with hi2 | hi2
        · have hi1 : i = 1 := by omega
          have hm2 : 2 ≤ m := by obtain ⟨x, hx⟩ := hev; omega
          refine ext_free hK (h.out 0 (by omega)) (h.out 1 (by omega))
            ((h.ip.adj 0 1 (by omega) (by omega)).2 (Or.inl rfl)) hAc q0B
            (fun b' hb' => hi1 ▸ hcomp b' hb') (fun a' ha' => h.onlyA 1 (by omega) (by omega) a' ha')
            (noC 0 (by omega)) (h.onlyD 0 (by omega)) (noC 1 (by omega))
            (h.onlyD 1 (by omega))
        · exact hG.2.1 (long_prism hQ hi2 (x1 := a1) (y1 := b1) (x2 := a2) (y2 := b2)
            (fun t ht => h.adjA0 ha1 (hAc a1 ha1) t (by omega))
            (fun t ht => h.adjA0 ha2 (hAc a2 ha2) t (by omega))
            (hyB b1 hb1) (hyB b2 hb2)
            (fun t ht => ⟨h.ne (by omega) (Or.inl ha1), h.ne (by omega) (Or.inr (Or.inl hb1)),
              h.ne (by omega) (Or.inl ha2), h.ne (by omega) (Or.inr (Or.inl hb2))⟩)
            e1 e2.symm e21.symm e12 n1 (fun e => n2 e.symm))
      · push Not at hcomp
        obtain ⟨b', hb', hnb'⟩ := hcomp
        obtain ⟨a1, b1, b2, a2, hs, hb1X, hb2X⟩ := sq_partB sAB
          (X := {x | x ∈ B ∧ G.Adj (q i) x}) (fun x hx => hx.1) ⟨hb, hqb⟩ hb' (fun hh => hnb' hh.2)
        obtain ⟨ha1, ha2, hb1, hb2, e1, e12, e2, e21, n1, n2⟩ := hs
        have c0 : ∀ t ≤ i, G.Adj (q t) b1 ↔ t = i := fun t ht =>
          ⟨fun hh => by by_contra hne; exact hmin t (by omega) b1 hb1 hh, fun e => e ▸ hb1X.2⟩
        have h1 := hole2 hB hQ hi0 (x0 := b1) (x1 := a1) e1.symm
          (fun t ht => ⟨h.ne (by omega) (Or.inr (Or.inl hb1)), h.ne (by omega) (Or.inl ha1)⟩)
          c0 (fun t ht => h.adjA0 ha1 (hAc a1 ha1) t (by omega))
        have h2 := hole3 hB hQ (x0 := b1) (x1 := b2) (x2 := a2) e12 e2 n2
          (ne_of_disj dAB ha2 hb1).symm
          (fun t ht => ⟨h.ne (by omega) (Or.inr (Or.inl hb1)), h.ne (by omega) (Or.inr (Or.inl hb2)),
            h.ne (by omega) (Or.inl ha2)⟩)
          c0 (fun t ht hh => by
            rcases Nat.lt_or_ge t i with hlt | hge
            · exact hmin t hlt b2 hb2 hh
            · have : t = i := by omega
              subst this; exact hb2X ⟨hb2, hh⟩)
          (fun t ht => h.adjA0 ha2 (hAc a2 ha2) t (by omega))
        exact par h1 h2 (by omega)
    · push Not at hBq
      obtain ⟨a1, b1, b2, a2, hs⟩ := sq_exists sAB
      obtain ⟨ha1, ha2, hb1, hb2, e1, e12, e2, e21, n1, n2⟩ := hs
      have hdq : ∀ j ≤ m, q j ≠ d := fun j hj => h.ne hj (Or.inr (Or.inr (Or.inr hd)))
      have hP := ip_snoc h.ip hdq (h.adjDm hd hqd)
      have hxA : ∀ x ∈ A, ∀ t ≤ m + 1, G.Adj ((fun t => if t ≤ m then q t else d) t) x ↔ t = 0 := by
        intro x hx t ht
        by_cases htm : t ≤ m
        · simp only [htm, if_true]; exact h.adjA0 hx (hAc x hx) t htm
        · simp only [htm, if_false]
          constructor
          · intro hh; exact absurd hh.symm (aAD x hx d hd)
          · intro e; omega
      have hyB : ∀ x ∈ B, ∀ t ≤ m + 1, G.Adj ((fun t => if t ≤ m then q t else d) t) x ↔
          t = m + 1 := by
        intro x hx t ht
        by_cases htm : t ≤ m
        · simp only [htm, if_true]
          constructor
          · intro hh; exact absurd hh (hBq t htm x hx)
          · intro e; omega
        · simp only [htm, if_false]
          constructor
          · intro _; omega
          · intro _; exact (cBD x hx d hd).symm
      exact hG.2.1 (long_prism hP (by omega) (x1 := a1) (y1 := b1) (x2 := a2) (y2 := b2)
        (hxA a1 ha1) (hxA a2 ha2) (hyB b1 hb1) (hyB b2 hb2)
        (fun t ht => by
          by_cases htm : t ≤ m
          · simp only [htm, if_true]
            exact ⟨h.ne htm (Or.inl ha1), h.ne htm (Or.inr (Or.inl hb1)), h.ne htm (Or.inl ha2),
              h.ne htm (Or.inr (Or.inl hb2))⟩
          · simp only [htm, if_false]
            exact ⟨(ne_of_disj dAD ha1 hd).symm, (ne_of_disj dBD hb1 hd).symm,
              (ne_of_disj dAD ha2 hd).symm, (ne_of_disj dBD hb2 hd).symm⟩)
        e1 e2.symm e21.symm e12 n1 (fun e => n2 e.symm))
  · push Not at hAc
    obtain ⟨a', ha', hna'⟩ := hAc
    obtain ⟨a1, b1, b2, a2, hs, ha1X, ha2X⟩ := sq_partA sAB
      (X := {x | x ∈ A ∧ G.Adj (q 0) x}) (fun x hx => hx.1) ⟨ha, hqa⟩ ha' (fun hh => hna' hh.2)
    obtain ⟨ha1, ha2, hb1, hb2, e1, e12, e2, e21, n1, n2⟩ := hs
    have hq0a2 : ¬ G.Adj (q 0) a2 := fun hh => ha2X ⟨ha2, hh⟩
    have hb2q : ∃ t, t ≤ m ∧ G.Adj (q t) b2 := by
      by_contra hno
      push Not at hno
      have h2 := hole4 hB h.ip (x0 := d) (x1 := b2) (x2 := a2) (x3 := a1)
        (cBD b2 hb2 d hd).symm e2 e21 (fun e => aAD a2 ha2 d hd e.symm)
        (fun e => aAD a1 ha1 d hd e.symm) (fun e => n1 e.symm)
        (fun t ht => ⟨h.ne ht (Or.inr (Or.inr (Or.inr hd))), h.ne ht (Or.inr (Or.inl hb2)),
          h.ne ht (Or.inl ha2), h.ne ht (Or.inl ha1)⟩)
        (h.adjDm hd hqd) hno (h.nA ha2 hq0a2) (h.adjA0 ha1 ha1X.2)
      exact par hev h2 (by omega)
    set i := Nat.find hb2q with hi_def
    obtain ⟨him, hqb2⟩ := Nat.find_spec hb2q
    have hmin : ∀ t < i, ¬ G.Adj (q t) b2 := fun t ht hh => Nat.find_min hb2q ht ⟨by omega, hh⟩
    have c0 : ∀ t ≤ i, G.Adj (q t) b2 ↔ t = i := fun t ht =>
      ⟨fun hh => by by_contra hne; exact hmin t (by omega) hh, fun e => e ▸ hqb2⟩
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · exfalso
        rw [← hi_def, h0] at hqb2
        exact n1 (minor_comp (h.minor 0 (by omega)) (Or.inl ha1) (Or.inl hb2) ha1X.2 hqb2)
      · exact h0
    have hQ := h.sub him
    have key : ∀ c' ∈ C, ∀ d' ∈ D, G.Adj c' d' → ∃ t, t ≤ i ∧ G.Adj (q t) d' := by
      intro c' hc' d' hd' hcd'
      by_contra hno
      push Not at hno
      have h1 := hole3 hB hQ (x0 := b2) (x1 := a2) (x2 := a1) e2 e21 (fun e => n1 e.symm)
        (ne_of_disj dAB ha1 hb2).symm
        (fun t ht => ⟨h.ne (by omega) (Or.inr (Or.inl hb2)), h.ne (by omega) (Or.inl ha2),
          h.ne (by omega) (Or.inl ha1)⟩)
        c0 (fun t ht => h.nA ha2 hq0a2 t (by omega))
        (fun t ht => h.adjA0 ha1 ha1X.2 t (by omega))
      have h2 := hole4 hB hQ (x0 := b2) (x1 := d') (x2 := c') (x3 := a1)
        (cBD b2 hb2 d' hd') hcd'.symm (cAC a1 ha1 c' hc').symm (aBC b2 hb2 c' hc')
        (fun e => n1 e.symm) (fun e => aAD a1 ha1 d' hd' e.symm)
        (fun t ht => ⟨h.ne (by omega) (Or.inr (Or.inl hb2)),
          h.ne (by omega) (Or.inr (Or.inr (Or.inr hd'))), h.ne (by omega) (Or.inr (Or.inr (Or.inl hc'))),
          h.ne (by omega) (Or.inl ha1)⟩)
        c0 hno (fun t ht => noC t (by omega) c' hc') (fun t ht => h.adjA0 ha1 ha1X.2 t (by omega))
      exact par h1 h2 (by omega)
    have him' : i = m := by
      obtain ⟨t, ht, htd⟩ := key c hc d hd hdc.symm
      have := (h.adjDm hd hqd t (by omega)).1 htd
      omega
    have hmD : ∀ d' ∈ D, G.Adj (q m) d' := by
      intro d' hd'
      obtain ⟨c', hc', hdc'⟩ := D_hasC hK1 hd'
      obtain ⟨t, ht, htd⟩ := key c' hc' d' hd' hdc'.symm
      have : t = m := by
        by_contra hne
        exact h.onlyD t (by omega) d' hd' htd
      exact this ▸ htd
    have hP := ip_cons h.ip (a := a1) (fun j hj => (h.ne hj (Or.inl ha1)).symm)
      (fun j hj => by rw [G.adj_comm]; exact h.adjA0 ha1 ha1X.2 j hj)
    set p : ℕ → V := fun t => if t = 0 then a1 else q (t - 1) with hp
    have p0 : p 0 = a1 := by simp [hp]
    have ps : ∀ t, 0 < t → p t = q (t - 1) := fun t ht => by simp [hp, Nat.pos_iff_ne_zero.1 ht]
    have gen : ∀ x, ∀ (P : Prop), (G.Adj a1 x ↔ P) → (∀ t ≤ m, G.Adj (q t) x ↔ (t + 1 = 0 ∨ P) ∧ ¬ P ∨ ¬ P ∧ False) → True := fun _ _ _ _ => trivial
    clear gen
    refine hG.2.1 (long_prism hP (by omega) (x1 := a2) (y1 := b2) (x2 := c) (y2 := d) ?_ ?_ ?_ ?_ ?_
      e2.symm hdc.symm (cAC a2 ha2 c hc) (cBD b2 hb2 d hd) (aAD a2 ha2 d hd)
      (fun e => aBC b2 hb2 c hc e.symm))
    · intro t ht
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; rw [p0]; exact ⟨fun _ => rfl, fun _ => e21.symm⟩
      · rw [ps t h0]
        exact ⟨fun hh => absurd hh (h.nA ha2 hq0a2 (t - 1) (by omega)), fun e => by omega⟩
    · intro t ht
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; rw [p0]; exact ⟨fun _ => rfl, fun _ => cAC a1 ha1 c hc⟩
      · rw [ps t h0]
        exact ⟨fun hh => absurd hh (noC (t - 1) (by omega) c hc), fun e => by omega⟩
    · intro t ht
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; rw [p0]; exact ⟨fun hh => absurd hh n1, fun e => by omega⟩
      · rw [ps t h0, c0 (t - 1) (by omega)]; omega
    · intro t ht
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; rw [p0]; exact ⟨fun hh => absurd hh (aAD a1 ha1 d hd), fun e => by omega⟩
      · rw [ps t h0, h.adjDm hd hqd (t - 1) (by omega)]; omega
    · intro t ht
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; rw [p0]
        exact ⟨e21.ne.symm, ne_of_disj dAB ha1 hb2, ne_of_disj dAC ha1 hc, ne_of_disj dAD ha1 hd⟩
      · rw [ps t h0]
        exact ⟨h.ne (by omega) (Or.inl ha2), h.ne (by omega) (Or.inr (Or.inl hb2)),
          h.ne (by omega) (Or.inr (Or.inr (Or.inl hc))), h.ne (by omega) (Or.inr (Or.inr (Or.inr hd)))⟩
end case1
section cases
variable {G : SimpleGraph V} {A B C D : Set V} {q : ℕ → V} {m : ℕ}
theorem prism_snoc (hK : IsCube G A B C D) (h : PathCtx G A B C D q m) {d : V} (hd : d ∈ D)
    (hqd : G.Adj (q m) d) {x1 x2 y1 y2 : V} (hx1 : x1 ∈ A) (hx2 : x2 ∈ A) (h01 : G.Adj (q 0) x1)
    (h02 : G.Adj (q 0) x2) (hy1 : y1 ∈ B) (hy2 : y2 ∈ B)
    (nB : ∀ t ≤ m, ¬ G.Adj (q t) y1 ∧ ¬ G.Adj (q t) y2)
    (e1 : G.Adj x1 y1) (e2 : G.Adj x2 y2) (ex : G.Adj x1 x2) (ey : G.Adj y1 y2)
    (n12 : ¬ G.Adj x1 y2) (n21 : ¬ G.Adj x2 y1) : ContainsLongPrism G := by
  obtain ⟨nA, nB', nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK
  have hm1 := h.m1
  have hdq : ∀ j ≤ m, q j ≠ d := fun j hj => h.ne hj (Or.inr (Or.inr (Or.inr hd)))
  have hP := ip_snoc h.ip hdq (h.adjDm hd hqd)
  have hxA : ∀ x ∈ A, G.Adj (q 0) x → ∀ t ≤ m + 1,
      G.Adj ((fun t => if t ≤ m then q t else d) t) x ↔ t = 0 := by
    intro x hx h0 t ht
    by_cases htm : t ≤ m
    · simp only [htm, if_true]; exact h.adjA0 hx h0 t htm
    · simp only [htm, if_false]
      constructor
      · intro hh; exact absurd hh.symm (aAD x hx d hd)
      · intro e; omega
  have hyB : ∀ x ∈ B, (∀ t ≤ m, ¬ G.Adj (q t) x) → ∀ t ≤ m + 1,
      G.Adj ((fun t => if t ≤ m then q t else d) t) x ↔ t = m + 1 := by
    intro x hx hnx t ht
    by_cases htm : t ≤ m
    · simp only [htm, if_true]
      constructor
      · intro hh; exact absurd hh (hnx t htm)
      · intro e; omega
    · simp only [htm, if_false]
      constructor
      · intro _; omega
      · intro _; exact (cBD x hx d hd).symm
  exact long_prism hP (by omega) (hxA x1 hx1 h01) (hxA x2 hx2 h02)
    (hyB y1 hy1 (fun t ht => (nB t ht).1)) (hyB y2 hy2 (fun t ht => (nB t ht).2))
    (fun t ht => by
      by_cases htm : t ≤ m
      · simp only [htm, if_true]
        exact ⟨h.ne htm (Or.inl hx1), h.ne htm (Or.inr (Or.inl hy1)), h.ne htm (Or.inl hx2),
          h.ne htm (Or.inr (Or.inl hy2))⟩
      · simp only [htm, if_false]
        exact ⟨(ne_of_disj dAD hx1 hd).symm, (ne_of_disj dBD hy1 hd).symm,
          (ne_of_disj dAD hx2 hd).symm, (ne_of_disj dBD hy2 hd).symm⟩)
    e1 e2 ex ey n12 n21
theorem case2 (hG : F5 G) (hK : IsMaximalCube G A B C D) (h : PathCtx G A B C D q m)
    (noB : ∀ t ≤ m, ∀ b ∈ B, ¬ G.Adj (q t) b) : False := by
  have hK1 := hK.1
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  have hB := noOdd hG.1.1
  have hm1 := h.m1
  obtain ⟨a, ha, hqa⟩ := h.a0
  obtain ⟨d, hd, hqd⟩ := h.dm
  obtain ⟨b1, b2, a2, hs⟩ := sq_left sAB ha
  obtain ⟨-, ha2, hb1, hb2, e1, e12, e2, e21, n1, n2⟩ := hs
  by_cases h02 : G.Adj (q 0) a2
  · exact hG.2.1 (prism_snoc hK1 h hd hqd ha ha2 hqa h02 hb1 hb2
      (fun t ht => ⟨noB t ht b1 hb1, noB t ht b2 hb2⟩) e1 e2.symm e21.symm e12 n1
      (fun e => n2 e.symm))
  · have h1 := hole3 hB h.ip (x0 := d) (x1 := b1) (x2 := a) (cBD b1 hb1 d hd).symm e1.symm
      (fun e => aAD a ha d hd e.symm) (ne_of_disj dAD ha hd).symm
      (fun i hi => ⟨h.ne hi (Or.inr (Or.inr (Or.inr hd))), h.ne hi (Or.inr (Or.inl hb1)),
        h.ne hi (Or.inl ha)⟩)
      (h.adjDm hd hqd) (fun i hi => noB i hi b1 hb1) (h.adjA0 ha hqa)
    have h2 := hole4 hB h.ip (x0 := d) (x1 := b2) (x2 := a2) (x3 := a)
      (cBD b2 hb2 d hd).symm e2 e21 (fun e => aAD a2 ha2 d hd e.symm)
      (fun e => aAD a ha d hd e.symm) (fun e => n1 e.symm)
      (fun i hi => ⟨h.ne hi (Or.inr (Or.inr (Or.inr hd))), h.ne hi (Or.inr (Or.inl hb2)),
        h.ne hi (Or.inl ha2), h.ne hi (Or.inl ha)⟩)
      (h.adjDm hd hqd) (fun i hi => noB i hi b2 hb2) (h.nA ha2 h02) (h.adjA0 ha hqa)
    exact par h1 h2 (by omega)
theorem case3 (hG : F5 G) (hK : IsMaximalCube G A B C D) (h : PathCtx G A B C D q m)
    (hC1 : ∀ t < m, ∀ c ∈ C, ¬ G.Adj (q t) c)
    (hB2 : ∀ t ≤ m, 0 < t → ∀ b ∈ B, ¬ G.Adj (q t) b) : False := by
  have hK1 := hK.1
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  have hB := noOdd hG.1.1
  have hm1 := h.m1
  by_cases hcm : ∃ c ∈ C, G.Adj (q m) c
  swap
  · push Not at hcm
    refine case1 hG hK h (fun t ht c hc => ?_)
    rcases Nat.lt_or_ge t m with hlt | hge
    · exact hC1 t hlt c hc
    · have : t = m := by omega
      subst this; exact hcm c hc
  by_cases hb0 : ∃ b ∈ B, G.Adj (q 0) b
  swap
  · push Not at hb0
    refine case2 hG hK h (fun t ht b hb => ?_)
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; exact hb0 b hb
    · exact hB2 t ht h0 b hb
  obtain ⟨c1, hc1, hqc1⟩ := hcm
  obtain ⟨b0, hb0, hqb0⟩ := hb0
  obtain ⟨a, ha, hqa⟩ := h.a0
  obtain ⟨d, hd, hqd⟩ := h.dm
  have hpar := hole2 hB h.ip hm1 (x0 := c1) (x1 := a) (cAC a ha c1 hc1).symm
    (fun i hi => ⟨h.ne hi (Or.inr (Or.inr (Or.inl hc1))), h.ne hi (Or.inl ha)⟩)
    (fun i hi => ⟨fun hh => by by_contra hne; exact hC1 i (by omega) c1 hc1 hh,
      fun e => e ▸ hqc1⟩) (h.adjA0 ha hqa)
  obtain ⟨a', ha', hna'⟩ := B_nonA hK1 hb0
  have hq0a' : ¬ G.Adj (q 0) a' := fun hh =>
    hna' (minor_comp (h.minor 0 (by omega)) (Or.inl ha') (Or.inl hb0) hh hqb0).symm
  obtain ⟨a1, b1, b2, a2, hs, ha1X, ha2X⟩ := sq_partA sAB
    (X := {x | x ∈ A ∧ G.Adj (q 0) x}) (fun x hx => hx.1) ⟨ha, hqa⟩ ha' (fun hh => hq0a' hh.2)
  obtain ⟨ha1, ha2, hb1, hb2, e1, e12, e2, e21, n1, n2⟩ := hs
  obtain ⟨d', hd', hnd'⟩ := C_nonD hK1 hc1
  have hqmd' : ¬ G.Adj (q m) d' := fun hh =>
    hnd' (minor_comp (h.minor m le_rfl) (Or.inr hc1) (Or.inr hd') hqc1 hh)
  obtain ⟨c1', d1, d2, c2', hs', hd1X, hd2X⟩ := sq_partB sCD
    (X := {x | x ∈ D ∧ G.Adj (q m) x}) (fun x hx => hx.1) ⟨hd, hqd⟩ hd' (fun hh => hqmd' hh.2)
  obtain ⟨hc1', hc2', hd1, hd2, f1, f12, f2, f21, g1, g2⟩ := hs'
  have hq0b2 : ¬ G.Adj (q 0) b2 := fun hh =>
    n1 (minor_comp (h.minor 0 (by omega)) (Or.inl ha1) (Or.inl hb2) ha1X.2 hh)
  have hqmc1' : ¬ G.Adj (q m) c1' := fun hh =>
    nadj_of_cadj f1 (minor_comp (h.minor m le_rfl) (Or.inr hc1') (Or.inr hd1) hh hd1X.2)
  have hd2c1 : G.Adj d2 c1' := adj_of_ncadj (ne_of_disj dCD hc1' hd2).symm (fun e => g1 e.symm)
  have h2 := hole5 hB h.ip (x0 := d1) (x1 := b2) (x2 := d2) (x3 := c1') (x4 := a1)
    (cBD b2 hb2 d1 hd1).symm (cBD b2 hb2 d2 hd2) hd2c1 (cAC a1 ha1 c1' hc1').symm
    (nadj_of_cadj f12) (fun e => nadj_of_cadj f1 e.symm) (fun e => aAD a1 ha1 d1 hd1 e.symm)
    (aBC b2 hb2 c1' hc1') (fun e => n1 e.symm) (fun e => aAD a1 ha1 d2 hd2 e.symm)
    (fun i hi => ⟨h.ne hi (Or.inr (Or.inr (Or.inr hd1))), h.ne hi (Or.inr (Or.inl hb2)),
      h.ne hi (Or.inr (Or.inr (Or.inr hd2))), h.ne hi (Or.inr (Or.inr (Or.inl hc1'))),
      h.ne hi (Or.inl ha1)⟩)
    (h.adjDm hd1 hd1X.2)
    (fun i hi hh => by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; exact hq0b2 hh
      · exact hB2 i hi h0 b2 hb2 hh)
    (h.nD hd2 (fun hh => hd2X ⟨hd2, hh⟩))
    (fun i hi hh => by
      rcases Nat.lt_or_ge i m with hlt | hge
      · exact hC1 i hlt c1' hc1' hh
      · have : i = m := by omega
        subst this; exact hqmc1' hh)
    (h.adjA0 ha1 ha1X.2)
  obtain ⟨x, hx⟩ := hpar
  obtain ⟨y, hy⟩ := h2
  omega
theorem case4 (hG : F5 G) (hK : IsMaximalCube G A B C D) (h : PathCtx G A B C D q m)
    (hB1 : ∀ t < m, ∀ b ∈ B, ¬ G.Adj (q t) b)
    (hC2 : ∀ t ≤ m, 0 < t → ∀ c ∈ C, ¬ G.Adj (q t) c) : False := by
  have hK1 := hK.1
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  have hB := noOdd hG.1.1
  have hm1 := h.m1
  by_cases hc0 : ∃ c ∈ C, G.Adj (q 0) c
  swap
  · push Not at hc0
    refine case1 hG hK h (fun t ht c hc => ?_)
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; exact hc0 c hc
    · exact hC2 t ht h0 c hc
  by_cases hbm : ∃ b ∈ B, G.Adj (q m) b
  swap
  · push Not at hbm
    refine case2 hG hK h (fun t ht b hb => ?_)
    rcases Nat.lt_or_ge t m with hlt | hge
    · exact hB1 t hlt b hb
    · have : t = m := by omega
      subst this; exact hbm b hb
  obtain ⟨c0, hc0, hqc0⟩ := hc0
  obtain ⟨b0, hb0, hqb0⟩ := hbm
  obtain ⟨a, ha, hqa⟩ := h.a0
  obtain ⟨d, hd, hqd⟩ := h.dm
  have adjBm : ∀ y ∈ B, G.Adj (q m) y → ∀ i ≤ m, G.Adj (q i) y ↔ i = m := fun y hy hy0 i hi =>
    ⟨fun hh => by by_contra hne; exact hB1 i (by omega) y hy hh, fun e => e ▸ hy0⟩
  have nBm : ∀ y ∈ B, ¬ G.Adj (q m) y → ∀ i ≤ m, ¬ G.Adj (q i) y := fun y hy hy0 i hi hh => by
    rcases Nat.lt_or_ge i m with hlt | hge
    · exact hB1 i hlt y hy hh
    · have : i = m := by omega
      subst this; exact hy0 hh
  have adjC0 : ∀ x ∈ C, G.Adj (q 0) x → ∀ i ≤ m, G.Adj (q i) x ↔ i = 0 := fun x hx hx0 i hi =>
    ⟨fun hh => by by_contra hne; exact hC2 i hi (by omega) x hx hh, fun e => e ▸ hx0⟩
  have nC0 : ∀ x ∈ C, ¬ G.Adj (q 0) x → ∀ i ≤ m, ¬ G.Adj (q i) x := fun x hx hx0 i hi hh => by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; exact hx0 hh
    · exact hC2 i hi h0 x hx hh
  have neK : ∀ i ≤ m, ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → q i ≠ x := fun i hi x hx =>
    h.ne hi hx
  rcases Nat.even_or_odd m with hme | hmo
  · 
    have AB_anti : ∀ x ∈ A, G.Adj (q 0) x → ∀ y ∈ B, G.Adj (q m) y → ¬ G.Adj x y := by
      intro x hx hx0 y hy hy0 hxy
      have := hole2 hB h.ip hm1 (x0 := y) (x1 := x) hxy.symm
        (fun i hi => ⟨neK i hi y (Or.inr (Or.inl hy)), neK i hi x (Or.inl hx)⟩)
        (adjBm y hy hy0) (h.adjA0 hx hx0)
      obtain ⟨u, hu⟩ := hme; obtain ⟨w, hw⟩ := this; omega
    have CD_anti : ∀ x ∈ C, G.Adj (q 0) x → ∀ y ∈ D, G.Adj (q m) y → ¬ G.Adj x y := by
      intro x hx hx0 y hy hy0 hxy
      have := hole2 hB h.ip hm1 (x0 := y) (x1 := x) hxy.symm
        (fun i hi => ⟨neK i hi y (Or.inr (Or.inr (Or.inr hy))), neK i hi x (Or.inr (Or.inr (Or.inl hx)))⟩)
        (h.adjDm hy hy0) (adjC0 x hx hx0)
      obtain ⟨u, hu⟩ := hme; obtain ⟨w, hw⟩ := this; omega
    obtain ⟨a', ha', haa'⟩ := B_hasA hK1 hb0
    have hq0a' : ¬ G.Adj (q 0) a' := fun hh => AB_anti a' ha' hh b0 hb0 hqb0 haa'.symm
    obtain ⟨a1, b1, b2, a2, hs, ha1X, ha2X⟩ := sq_partA sAB
      (X := {x | x ∈ A ∧ G.Adj (q 0) x}) (fun x hx => hx.1) ⟨ha, hqa⟩ ha' (fun hh => hq0a' hh.2)
    obtain ⟨ha1, ha2, hb1, hb2, e1, e12, e2, e21, n1, n2⟩ := hs
    obtain ⟨d', hd', hcd'⟩ := C_hasD hK1 hc0
    have hqmd' : ¬ G.Adj (q m) d' := fun hh => CD_anti c0 hc0 hqc0 d' hd' hh hcd'
    obtain ⟨c1, d1, d2, c2, hs', hd1X, hd2X⟩ := sq_partB sCD
      (X := {x | x ∈ D ∧ G.Adj (q m) x}) (fun x hx => hx.1) ⟨hd, hqd⟩ hd' (fun hh => hqmd' hh.2)
    obtain ⟨hc1, hc2, hd1, hd2, f1, f12, f2, f21, g1, g2⟩ := hs'
    have hd1c2 : G.Adj d1 c2 := adj_of_ncadj (ne_of_disj dCD hc2 hd1).symm g2
    have hq0c2 : ¬ G.Adj (q 0) c2 := fun hh => CD_anti c2 hc2 hh d1 hd1 hd1X.2 hd1c2.symm
    have hqmb2 : G.Adj (q m) b2 := by
      by_contra hno
      have := hole4 hB h.ip (x0 := d1) (x1 := b2) (x2 := a2) (x3 := a1)
        (cBD b2 hb2 d1 hd1).symm e2 e21 (fun e => aAD a2 ha2 d1 hd1 e.symm)
        (fun e => aAD a1 ha1 d1 hd1 e.symm) (fun e => n1 e.symm)
        (fun i hi => ⟨neK i hi d1 (Or.inr (Or.inr (Or.inr hd1))), neK i hi b2 (Or.inr (Or.inl hb2)),
          neK i hi a2 (Or.inl ha2), neK i hi a1 (Or.inl ha1)⟩)
        (h.adjDm hd1 hd1X.2) (nBm b2 hb2 hno) (h.nA ha2 (fun hh => ha2X ⟨ha2, hh⟩))
        (h.adjA0 ha1 ha1X.2)
      obtain ⟨u, hu⟩ := hme; obtain ⟨w, hw⟩ := this; omega
    have hP := ip_cons h.ip (a := a1) (fun j hj => (neK j hj a1 (Or.inl ha1)).symm)
      (fun j hj => by rw [G.adj_comm]; exact h.adjA0 ha1 ha1X.2 j hj)
    set p : ℕ → V := fun t => if t = 0 then a1 else q (t - 1) with hp
    have p0 : p 0 = a1 := by simp [hp]
    have ps : ∀ t, 0 < t → p t = q (t - 1) := fun t ht => by simp [hp, Nat.pos_iff_ne_zero.1 ht]
    refine hG.2.1 (long_prism hP (by omega) (x1 := a2) (y1 := b2) (x2 := c2) (y2 := d1) ?_ ?_ ?_ ?_
      ?_ e2.symm (hd1c2.symm) (cAC a2 ha2 c2 hc2) (cBD b2 hb2 d1 hd1) (aAD a2 ha2 d1 hd1)
      (fun e => aBC b2 hb2 c2 hc2 e.symm))
    · intro t ht
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; rw [p0]; exact ⟨fun _ => rfl, fun _ => e21.symm⟩
      · rw [ps t h0]
        exact ⟨fun hh => absurd hh (h.nA ha2 (fun hh => ha2X ⟨ha2, hh⟩) (t - 1) (by omega)),
          fun e => by omega⟩
    · intro t ht
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; rw [p0]; exact ⟨fun _ => rfl, fun _ => cAC a1 ha1 c2 hc2⟩
      · rw [ps t h0]
        exact ⟨fun hh => absurd hh (nC0 c2 hc2 hq0c2 (t - 1) (by omega)), fun e => by omega⟩
    · intro t ht
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; rw [p0]; exact ⟨fun hh => absurd hh n1, fun e => by omega⟩
      · rw [ps t h0, adjBm b2 hb2 hqmb2 (t - 1) (by omega)]; omega
    · intro t ht
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; rw [p0]; exact ⟨fun hh => absurd hh (aAD a1 ha1 d1 hd1), fun e => by omega⟩
      · rw [ps t h0, h.adjDm hd1 hd1X.2 (t - 1) (by omega)]; omega
    · intro t ht
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; rw [p0]
        exact ⟨e21.ne.symm, ne_of_disj dAB ha1 hb2, ne_of_disj dAC ha1 hc2, ne_of_disj dAD ha1 hd1⟩
      · rw [ps t h0]
        exact ⟨neK _ (by omega) a2 (Or.inl ha2), neK _ (by omega) b2 (Or.inr (Or.inl hb2)),
          neK _ (by omega) c2 (Or.inr (Or.inr (Or.inl hc2))),
          neK _ (by omega) d1 (Or.inr (Or.inr (Or.inr hd1)))⟩
  · 
    have AB1 : ∀ x ∈ A, G.Adj (q 0) x → ∀ y ∈ B, ¬ G.Adj (q m) y → ¬ G.Adj x y := by
      intro x hx hx0 y hy hy0 hxy
      have := hole3 hB h.ip (x0 := d) (x1 := y) (x2 := x) (cBD y hy d hd).symm hxy.symm
        (fun e => aAD x hx d hd e.symm) (ne_of_disj dAD hx hd).symm
        (fun i hi => ⟨neK i hi d (Or.inr (Or.inr (Or.inr hd))), neK i hi y (Or.inr (Or.inl hy)),
          neK i hi x (Or.inl hx)⟩)
        (h.adjDm hd hqd) (nBm y hy hy0) (h.adjA0 hx hx0)
      obtain ⟨u, hu⟩ := hmo; obtain ⟨w, hw⟩ := this; omega
    have AB2 : ∀ x ∈ A, ¬ G.Adj (q 0) x → ∀ y ∈ B, G.Adj (q m) y → ¬ G.Adj x y := by
      intro x hx hx0 y hy hy0 hxy
      have := hole3 hB h.ip (x0 := y) (x1 := x) (x2 := c0) hxy.symm (cAC x hx c0 hc0)
        (aBC y hy c0 hc0) (ne_of_disj dBC hy hc0)
        (fun i hi => ⟨neK i hi y (Or.inr (Or.inl hy)), neK i hi x (Or.inl hx),
          neK i hi c0 (Or.inr (Or.inr (Or.inl hc0)))⟩)
        (adjBm y hy hy0) (h.nA hx hx0) (adjC0 c0 hc0 hqc0)
      obtain ⟨u, hu⟩ := hmo; obtain ⟨w, hw⟩ := this; omega
    have CD1 : ∀ x ∈ C, G.Adj (q 0) x → ∀ y ∈ D, ¬ G.Adj (q m) y → ¬ G.Adj x y := by
      intro x hx hx0 y hy hy0 hxy
      have := hole3 hB h.ip (x0 := b0) (x1 := y) (x2 := x) (cBD b0 hb0 y hy) hxy.symm
        (aBC b0 hb0 x hx) (ne_of_disj dBC hb0 hx)
        (fun i hi => ⟨neK i hi b0 (Or.inr (Or.inl hb0)), neK i hi y (Or.inr (Or.inr (Or.inr hy))),
          neK i hi x (Or.inr (Or.inr (Or.inl hx)))⟩)
        (adjBm b0 hb0 hqb0) (h.nD hy hy0) (adjC0 x hx hx0)
      obtain ⟨u, hu⟩ := hmo; obtain ⟨w, hw⟩ := this; omega
    have CD2 : ∀ x ∈ C, ¬ G.Adj (q 0) x → ∀ y ∈ D, G.Adj (q m) y → ¬ G.Adj x y := by
      intro x hx hx0 y hy hy0 hxy
      have := hole3 hB h.ip (x0 := y) (x1 := x) (x2 := a) hxy.symm (cAC a ha x hx).symm
        (fun e => aAD a ha y hy e.symm) (ne_of_disj dAD ha hy).symm
        (fun i hi => ⟨neK i hi y (Or.inr (Or.inr (Or.inr hy))),
          neK i hi x (Or.inr (Or.inr (Or.inl hx))), neK i hi a (Or.inl ha)⟩)
        (h.adjDm hy hy0) (nC0 x hx hx0) (h.adjA0 ha hqa)
      obtain ⟨u, hu⟩ := hmo; obtain ⟨w, hw⟩ := this; omega
    obtain ⟨b, hb, hab⟩ := A_hasB hK1 ha
    have hqmb : G.Adj (q m) b := by by_contra hh; exact AB1 a ha hqa b hb hh hab
    obtain ⟨dd, hdd, hcdd⟩ := C_hasD hK1 hc0
    have hqmdd : G.Adj (q m) dd := by by_contra hh; exact CD1 c0 hc0 hqc0 dd hdd hh hcdd
    have hm_eq : m = 1 := by
      by_contra hne
      have hm2 : 2 ≤ m := by omega
      exact hG.2.1 (long_prism h.ip hm2 (x1 := a) (y1 := b) (x2 := c0) (y2 := dd)
        (h.adjA0 ha hqa) (adjC0 c0 hc0 hqc0) (adjBm b hb hqmb) (h.adjDm hdd hqmdd)
        (fun t ht => ⟨neK t ht a (Or.inl ha), neK t ht b (Or.inr (Or.inl hb)),
          neK t ht c0 (Or.inr (Or.inr (Or.inl hc0))), neK t ht dd (Or.inr (Or.inr (Or.inr hdd)))⟩)
        hab hcdd (cAC a ha c0 hc0) (cBD b hb dd hdd) (aAD a ha dd hdd)
        (fun e => aBC b hb c0 hc0 e.symm))
    subst hm_eq
    have h01 : G.Adj (q 0) (q 1) := (h.ip.adj 0 1 (by omega) (by omega)).2 (Or.inl rfl)
    have hout0 := h.out 0 (by omega)
    have hout1 := h.out 1 le_rfl
    by_cases hCc : ∀ c ∈ C, G.Adj (q 0) c
    · have hDc : ∀ d' ∈ D, G.Adj (q 1) d' := by
        intro d' hd'
        obtain ⟨c', hc', hdc'⟩ := D_hasC hK1 hd'
        by_contra hh
        exact CD1 c' hc' (hCc c' hc') d' hd' hh hdc'.symm
      have hsq : IsSquare G (insert (q 1) B) (insert (q 0) A) (q 1) (q 0) a b :=
        ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ hb, Set.mem_insert _ _,
          Set.mem_insert_of_mem _ ha, h01.symm, hqa, hab, hqmb.symm,
          h.onlyA 1 le_rfl (by omega) a ha, hB1 0 (by omega) b hb⟩
      have hsq' : IsSquare Gᶜᶜ (insert (q 1) B) (insert (q 0) A) (q 1) (q 0) a b := by
        rw [compl_compl]; exact hsq
      exact ext_CD (G := Gᶜ) (maxcube_compl hK) (v := q 1) (w := q 0)
        ⟨hout1.2.2.1, hout1.2.2.2, hout1.2.1, hout1.1⟩ ⟨hout0.2.2.1, hout0.2.2.2, hout0.2.1, hout0.1⟩
        h01.ne.symm
        (fun c hc => cadj_of (neK 1 le_rfl c (Or.inr (Or.inr (Or.inl hc))))
          (hC2 1 le_rfl (by omega) c hc))
        (fun d' hd' => ncadj_of_adj (hDc d' hd'))
        (fun d' hd' => cadj_of (neK 0 (by omega) d' (Or.inr (Or.inr (Or.inr hd'))))
          (h.onlyD 0 (by omega) d' hd'))
        (fun c hc => ncadj_of_adj (hCc c hc))
        ⟨q 0, a, b, hsq', hb⟩ ⟨q 1, a, b, hsq', ha⟩
    · push Not at hCc
      obtain ⟨c', hc', hnc'⟩ := hCc
      obtain ⟨c1, d1, d2, c2, hs', hc1X, hc2X⟩ := sq_partA sCD
        (X := {x | x ∈ C ∧ G.Adj (q 0) x}) (fun x hx => hx.1) ⟨hc0, hqc0⟩ hc' (fun hh => hnc' hh.2)
      obtain ⟨hc1, hc2, hd1, hd2, f1, f12, f2, f21, g1, g2⟩ := hs'
      have hc1d2 : G.Adj c1 d2 := adj_of_ncadj (ne_of_disj dCD hc1 hd2) g1
      have hd1c2 : G.Adj d1 c2 := adj_of_ncadj (ne_of_disj dCD hc2 hd1).symm g2
      have hq1d2 : G.Adj (q 1) d2 := by
        by_contra hh; exact CD1 c1 hc1 hc1X.2 d2 hd2 hh hc1d2
      have hq0c2 : ¬ G.Adj (q 0) c2 := fun hh => hc2X ⟨hc2, hh⟩
      have hq1d1 : ¬ G.Adj (q 1) d1 := fun hh => CD2 c2 hc2 hq0c2 d1 hd1 hh hd1c2.symm
      by_cases hAc : ∀ a' ∈ A, G.Adj (q 0) a'
      · have hBc : ∀ b' ∈ B, G.Adj (q 1) b' := by
          intro b' hb'
          obtain ⟨a', ha', hba'⟩ := B_hasA hK1 hb'
          by_contra hh
          exact AB1 a' ha' (hAc a' ha') b' hb' hh hba'.symm
        have hsq : IsSquare Gᶜ (insert (q 0) C) (insert (q 1) D) (q 0) d1 (q 1) c2 :=
          ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ hc2, Set.mem_insert_of_mem _ hd1,
            Set.mem_insert _ _,
            cadj_of (neK 0 (by omega) d1 (Or.inr (Or.inr (Or.inr hd1)))) (h.onlyD 0 (by omega) d1 hd1),
            cadj_of (neK 1 le_rfl d1 (Or.inr (Or.inr (Or.inr hd1)))).symm (fun e => hq1d1 e.symm),
            cadj_of (neK 1 le_rfl c2 (Or.inr (Or.inr (Or.inl hc2)))) (hC2 1 le_rfl (by omega) c2 hc2),
            cadj_of (neK 0 (by omega) c2 (Or.inr (Or.inr (Or.inl hc2)))).symm (fun e => hq0c2 e.symm),
            ncadj_of_adj h01, ncadj_of_adj hd1c2⟩
        exact ext_CD hK hout0 hout1 h01.ne hAc (fun b' hb' => hB1 0 (by omega) b' hb') hBc
          (fun a' ha' => h.onlyA 1 le_rfl (by omega) a' ha') ⟨d1, q 1, c2, hsq, hc2⟩
          ⟨c2, d1, q 0, square_rev hsq, hd1⟩
      · push Not at hAc
        obtain ⟨a', ha', hna'⟩ := hAc
        obtain ⟨a1, b1, b2, a2, hs, ha1X, ha2X⟩ := sq_partA sAB
          (X := {x | x ∈ A ∧ G.Adj (q 0) x}) (fun x hx => hx.1) ⟨ha, hqa⟩ ha' (fun hh => hna' hh.2)
        obtain ⟨ha1, ha2, hb1, hb2, e1, e12, e2, e21, n1, n2⟩ := hs
        have hq1b2 : ¬ G.Adj (q 1) b2 := fun hh =>
          AB2 a2 ha2 (fun hh' => ha2X ⟨ha2, hh'⟩) b2 hb2 hh e2.symm
        have := hole5 hB h.ip (x0 := d2) (x1 := b2) (x2 := d1) (x3 := c2) (x4 := a1)
          (cBD b2 hb2 d2 hd2).symm (cBD b2 hb2 d1 hd1) hd1c2 (cAC a1 ha1 c2 hc2).symm
          (fun e => nadj_of_cadj f12 e.symm) (nadj_of_cadj f2) (fun e => aAD a1 ha1 d2 hd2 e.symm)
          (aBC b2 hb2 c2 hc2) (fun e => n1 e.symm) (fun e => aAD a1 ha1 d1 hd1 e.symm)
          (fun i hi => ⟨neK i hi d2 (Or.inr (Or.inr (Or.inr hd2))), neK i hi b2 (Or.inr (Or.inl hb2)),
            neK i hi d1 (Or.inr (Or.inr (Or.inr hd1))), neK i hi c2 (Or.inr (Or.inr (Or.inl hc2))),
            neK i hi a1 (Or.inl ha1)⟩)
          (h.adjDm hd2 hq1d2) (nBm b2 hb2 hq1b2) (h.nD hd1 hq1d1) (nC0 c2 hc2 hq0c2)
          (h.adjA0 ha1 ha1X.2)
        obtain ⟨u, hu⟩ := this
        omega
end cases
section conn
variable {G : SimpleGraph V}
theorem reach_adj {S : Set V} {u v : V} (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) :
    (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)
theorem hgraph_of_induce {H : SimpleGraph V} {S : Set V} {T : Finset V}
    (hST : ∀ x ∈ S, x ∈ T) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (h : (H.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩) : (SPGT.RR.Hgraph H T).Reachable a b := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  have key : ∀ w : S, Relation.ReflTransGen (H.induce S).Adj ⟨a, ha⟩ w →
      Relation.ReflTransGen (SPGT.RR.Hgraph H T).Adj a w.1 := by
    intro w hw
    induction hw with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y _ hxy ih => exact ih.tail ⟨hxy, hST _ x.2, hST _ y.2⟩
  exact key _ h
theorem ip_conn {q : ℕ → V} {m : ℕ} (hq : SPGT.RR.IP G q m) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ m) : IsConnectedSet G {x | ∃ t, i ≤ t ∧ t ≤ j ∧ q t = x} := by
  have hmem : ∀ t, i ≤ t → t ≤ j → q t ∈ {x | ∃ t, i ≤ t ∧ t ≤ j ∧ q t = x} :=
    fun t h1 h2 => ⟨t, h1, h2, rfl⟩
  have key : ∀ t (h1 : i ≤ t) (h2 : t ≤ j),
      (G.induce {x | ∃ t, i ≤ t ∧ t ≤ j ∧ q t = x}).Reachable ⟨q i, hmem i le_rfl hij⟩
        ⟨q t, hmem t h1 h2⟩ := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => intro _; exact SimpleGraph.Reachable.refl _
    | succ n hn ih =>
      intro h2
      exact (ih (by omega)).trans (reach_adj _ _
        ((hq.adj n (n + 1) (by omega) (by omega)).2 (Or.inl rfl)))
  intro u hu v hv
  obtain ⟨t1, a1, b1, rfl⟩ := hu
  obtain ⟨t2, a2, b2, rfl⟩ := hv
  exact (key t1 a1 b1).symm.trans (key t2 a2 b2)
end conn
def Shape (A B C D X : Set V) : Prop :=
  X ⊆ A ∪ B ∨ X ⊆ C ∪ D ∨ X ⊆ A ∪ C ∨ X ⊆ B ∪ D
section shape
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B C D : Set V}
theorem core_AD (hG : F5 G) (hK : IsMaximalCube G A B C D) (F : Set V)
    (hFc : IsConnectedSet G F)
    (hF : ∀ f ∈ F, (f ∉ A ∧ f ∉ B ∧ f ∉ C ∧ f ∉ D) ∧ MinorShape G A B C D (Attach G A B C D {f}))
    (hIH : ∀ S ⊆ F, S.ncard < F.ncard → IsConnectedSet G S → Shape A B C D (Attach G A B C D S))
    (hA : ∃ f ∈ F, ∃ a ∈ A, G.Adj f a) (hD : ∃ f ∈ F, ∃ d ∈ D, G.Adj f d) : False := by
  classical
  have hK1 := hK.1
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  obtain ⟨u, hu, a, ha, hua⟩ := hA
  obtain ⟨w, hw, d, hd, hwd⟩ := hD
  have hreach := hgraph_of_induce (T := F.toFinset) (fun x hx => Set.mem_toFinset.2 hx) hu hw
    (hFc u hu w hw)
  obtain ⟨ℓ, r, hr, hr0, hrl, hrT⟩ := SPGT.RR.exists_induced_path G F.toFinset
    (Set.mem_toFinset.2 hu) (Set.mem_toFinset.2 hw) hreach
  have hrF : ∀ t ≤ ℓ, r t ∈ F := fun t ht => Set.mem_toFinset.1 (hrT t ht)
  have hQex : ∃ j, j ≤ ℓ ∧ ∃ d ∈ D, G.Adj (r j) d := ⟨ℓ, le_rfl, d, hd, hrl ▸ hwd⟩
  set j0 := Nat.find hQex with hj0
  obtain ⟨hj0l, d0, hd0, hrd0⟩ := Nat.find_spec hQex
  have hjmin : ∀ t < j0, ∀ d ∈ D, ¬ G.Adj (r t) d := fun t ht d hd hh =>
    Nat.find_min hQex ht ⟨by omega, d, hd, hh⟩
  obtain ⟨i0, -, hi0j, ⟨a0, ha0, hra0⟩, himax⟩ := SPGT.RR.exists_max
    (P := fun t => ∃ a ∈ A, G.Adj (r t) a) (i := 0) (j := j0) ⟨0, le_rfl, by omega, a, ha, hr0 ▸ hua⟩
  have hij : i0 < j0 := by
    rcases Nat.lt_or_ge i0 j0 with h | h
    · exact h
    · have : i0 = j0 := by omega
      exfalso
      rw [this] at hra0
      exact minor_AD hK1 (hF _ (hrF j0 hj0l)).2 ha0 hd0 hra0 hrd0
  set q : ℕ → V := fun t => r (i0 + t) with hq
  set m := j0 - i0 with hm
  have hqF : ∀ t ≤ m, q t ∈ F := fun t ht => hrF _ (by omega)
  have hC : PathCtx G A B C D q m := by
    refine ⟨hr.sub i0 j0 hi0j hj0l, by omega, fun t ht => (hF _ (hqF t ht)).1,
      fun t ht => (hF _ (hqF t ht)).2, ⟨a0, ha0, by simpa [hq] using hra0⟩,
      ⟨d0, hd0, by simp only [hq]; rw [show i0 + m = j0 by omega]; exact hrd0⟩, ?_, ?_⟩
    · intro t ht h0 a' ha' hh
      exact himax (i0 + t) (by omega) (by omega) ⟨a', ha', hh⟩
    · intro t ht d' hd' hh
      exact hjmin (i0 + t) (by omega) d' hd' hh
  have hm1 := hC.m1
  set S1 := {x | ∃ t, 0 ≤ t ∧ t ≤ m - 1 ∧ q t = x} with hS1
  set S2 := {x | ∃ t, 1 ≤ t ∧ t ≤ m ∧ q t = x} with hS2
  have hS1F : S1 ⊆ F := fun x ⟨t, _, ht, hx⟩ => hx ▸ hqF t (by omega)
  have hS2F : S2 ⊆ F := fun x ⟨t, _, ht, hx⟩ => hx ▸ hqF t ht
  have hS1lt : S1.ncard < F.ncard := by
    refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hS1F).2 ⟨q m, hqF m le_rfl, ?_⟩)
    rintro ⟨t, _, ht, he⟩
    have := hC.ip.inj t m (by omega) le_rfl he
    omega
  have hS2lt : S2.ncard < F.ncard := by
    refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hS2F).2 ⟨q 0, hqF 0 (by omega), ?_⟩)
    rintro ⟨t, ht1, ht, he⟩
    have := hC.ip.inj t 0 (by omega) (by omega) he
    omega
  have sh1 := hIH S1 hS1F hS1lt (ip_conn hC.ip (Nat.zero_le _) (by omega))
  have sh2 := hIH S2 hS2F hS2lt (ip_conn hC.ip (by omega) le_rfl)
  obtain ⟨a', ha', hqa'⟩ := hC.a0
  obtain ⟨d', hd', hqd'⟩ := hC.dm
  have haX1 : a' ∈ Attach G A B C D S1 := ⟨Or.inl ha', q 0, ⟨0, le_rfl, by omega, rfl⟩, hqa'⟩
  have hdX2 : d' ∈ Attach G A B C D S2 :=
    ⟨Or.inr (Or.inr (Or.inr hd')), q m, ⟨m, by omega, le_rfl, rfl⟩, hqd'⟩
  obtain ⟨ea1, ea2, ea3, -, -, -⟩ := disj6 hK1 a'
  obtain ⟨-, -, ed3, -, ed5, ed6⟩ := disj6 hK1 d'
  have m1 : ∀ t < m, ∀ x, G.Adj (q t) x → (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) →
      x ∈ Attach G A B C D S1 := fun t ht x hx hK' => ⟨hK', q t, ⟨t, Nat.zero_le _, by omega, rfl⟩, hx⟩
  have m2 : ∀ t ≤ m, 0 < t → ∀ x, G.Adj (q t) x → (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) →
      x ∈ Attach G A B C D S2 := fun t ht h0 x hx hK' => ⟨hK', q t, ⟨t, h0, ht, rfl⟩, hx⟩
  have X1 : (∀ t < m, ∀ c ∈ C, ¬ G.Adj (q t) c) ∨ (∀ t < m, ∀ b ∈ B, ¬ G.Adj (q t) b) := by
    rcases sh1 with h | h | h | h
    · left; intro t ht c hc hh
      obtain ⟨-, ec2, -, ec4, -, -⟩ := disj6 hK1 c
      rcases h (m1 t ht c hh (Or.inr (Or.inr (Or.inl hc)))) with h' | h'
      · exact ec2 h' hc
      · exact ec4 h' hc
    · exfalso; rcases h haX1 with h' | h'
      · exact ea2 ha' h'
      · exact ea3 ha' h'
    · right; intro t ht b hb hh
      obtain ⟨eb1, -, -, eb4, -, -⟩ := disj6 hK1 b
      rcases h (m1 t ht b hh (Or.inr (Or.inl hb))) with h' | h'
      · exact eb1 h' hb
      · exact eb4 hb h'
    · exfalso; rcases h haX1 with h' | h'
      · exact ea1 ha' h'
      · exact ea3 ha' h'
  have X2 : (∀ t ≤ m, 0 < t → ∀ b ∈ B, ¬ G.Adj (q t) b) ∨
      (∀ t ≤ m, 0 < t → ∀ c ∈ C, ¬ G.Adj (q t) c) := by
    rcases sh2 with h | h | h | h
    · exfalso; rcases h hdX2 with h' | h'
      · exact ed3 h' hd'
      · exact ed5 h' hd'
    · left; intro t ht h0 b hb hh
      obtain ⟨-, -, -, eb4, eb5, -⟩ := disj6 hK1 b
      rcases h (m2 t ht h0 b hh (Or.inr (Or.inl hb))) with h' | h'
      · exact eb4 hb h'
      · exact eb5 hb h'
    · exfalso; rcases h hdX2 with h' | h'
      · exact ed3 h' hd'
      · exact ed6 h' hd'
    · right; intro t ht h0 c hc hh
      obtain ⟨-, -, -, ec4, -, ec6⟩ := disj6 hK1 c
      rcases h (m2 t ht h0 c hh (Or.inr (Or.inr (Or.inl hc)))) with h' | h'
      · exact ec4 h' hc
      · exact ec6 hc h'
  rcases X1 with h1 | h1 <;> rcases X2 with h2 | h2
  · exact case3 hG hK hC h1 h2
  · refine case1 hG hK hC (fun t ht c hc => ?_)
    rcases Nat.lt_or_ge t m with hlt | hge
    · exact h1 t hlt c hc
    · exact h2 t ht (by omega) c hc
  · refine case2 hG hK hC (fun t ht b hb => ?_)
    rcases Nat.lt_or_ge t m with hlt | hge
    · exact h1 t hlt b hb
    · exact h2 t ht (by omega) b hb
  · exact case4 hG hK hC h1 h2
theorem attach_swap' (S : Set V) : Attach G B A D C S = Attach G A B C D S := by
  ext x
  simp only [Attach, Set.mem_setOf_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by tauto, h2⟩
theorem minor_swap' {X : Set V} (h : MinorShape G A B C D X) : MinorShape G B A D C X := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun x hx y hy => (h2 y hy x hx).symm⟩
  rcases h1 with h | h | h | h
  · left; rw [Set.union_comm]; exact h
  · right; left; rw [Set.union_comm]; exact h
  · right; right; right; exact h
  · right; right; left; exact h
theorem shape_swap {X : Set V} (h : Shape A B C D X) : Shape B A D C X := by
  rcases h with h | h | h | h
  · left; rw [Set.union_comm]; exact h
  · right; left; rw [Set.union_comm]; exact h
  · right; right; right; exact h
  · right; right; left; exact h
theorem shape_main (hG : F5 G) (hK : IsMaximalCube G A B C D) : ∀ n : ℕ, ∀ F : Set V,
    F.ncard = n → IsConnectedSet G F →
    (∀ f ∈ F, (f ∉ A ∧ f ∉ B ∧ f ∉ C ∧ f ∉ D) ∧ MinorShape G A B C D (Attach G A B C D {f})) →
    Shape A B C D (Attach G A B C D F) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hn hFc hF
  have hIH : ∀ S ⊆ F, S.ncard < F.ncard → IsConnectedSet G S →
      Shape A B C D (Attach G A B C D S) := fun S hS hlt hSc =>
    ih S.ncard (hn ▸ hlt) S rfl hSc (fun f hf => hF f (hS hf))
  by_contra hns
  have hns' : ¬ Attach G A B C D F ⊆ A ∪ B ∧ ¬ Attach G A B C D F ⊆ C ∪ D ∧
      ¬ Attach G A B C D F ⊆ A ∪ C ∧ ¬ Attach G A B C D F ⊆ B ∪ D := by
    unfold Shape at hns; tauto
  obtain ⟨n1, n2, n3, n4⟩ := hns'
  have ex : ∀ Y : Set V, ¬ Attach G A B C D F ⊆ Y → ∃ x ∈ Attach G A B C D F, x ∉ Y := by
    intro Y hY; by_contra hh; push Not at hh; exact hY hh
  obtain ⟨x1, hx1, hx1'⟩ := ex _ n1
  obtain ⟨x2, hx2, hx2'⟩ := ex _ n2
  obtain ⟨x3, hx3, hx3'⟩ := ex _ n3
  obtain ⟨x4, hx4, hx4'⟩ := ex _ n4
  set X := Attach G A B C D F with hX
  have k1 := hx1.1; have k2 := hx2.1; have k3 := hx3.1; have k4 := hx4.1
  simp only [Set.mem_union, not_or] at hx1' hx2' hx3' hx4'
  have p1 : (∃ c ∈ C, c ∈ X) ∨ (∃ d ∈ D, d ∈ X) := by
    rcases k1 with h | h | h | h
    · exact absurd h hx1'.1
    · exact absurd h hx1'.2
    · exact Or.inl ⟨x1, h, hx1⟩
    · exact Or.inr ⟨x1, h, hx1⟩
  have p2 : (∃ a ∈ A, a ∈ X) ∨ (∃ b ∈ B, b ∈ X) := by
    rcases k2 with h | h | h | h
    · exact Or.inl ⟨x2, h, hx2⟩
    · exact Or.inr ⟨x2, h, hx2⟩
    · exact absurd h hx2'.1
    · exact absurd h hx2'.2
  have p3 : (∃ b ∈ B, b ∈ X) ∨ (∃ d ∈ D, d ∈ X) := by
    rcases k3 with h | h | h | h
    · exact absurd h hx3'.1
    · exact Or.inl ⟨x3, h, hx3⟩
    · exact absurd h hx3'.2
    · exact Or.inr ⟨x3, h, hx3⟩
  have p4 : (∃ a ∈ A, a ∈ X) ∨ (∃ c ∈ C, c ∈ X) := by
    rcases k4 with h | h | h | h
    · exact Or.inl ⟨x4, h, hx4⟩
    · exact absurd h hx4'.1
    · exact Or.inr ⟨x4, h, hx4⟩
    · exact absurd h hx4'.2
  have key : ((∃ a ∈ A, a ∈ X) ∧ (∃ d ∈ D, d ∈ X)) ∨
      ((∃ b ∈ B, b ∈ X) ∧ (∃ c ∈ C, c ∈ X)) := by
    rcases p2 with hA | hB
    · rcases p1 with hC | hD
      · rcases p3 with hB | hD
        · exact Or.inr ⟨hB, hC⟩
        · exact Or.inl ⟨hA, hD⟩
      · exact Or.inl ⟨hA, hD⟩
    · rcases p4 with hA | hC
      · rcases p1 with hC | hD
        · exact Or.inr ⟨hB, hC⟩
        · exact Or.inl ⟨hA, hD⟩
      · exact Or.inr ⟨hB, hC⟩
  have att : ∀ {x : V}, x ∈ X → ∃ f ∈ F, G.Adj f x := fun hx => hx.2
  rcases key with ⟨⟨a, ha, hax⟩, ⟨d, hd, hdx⟩⟩ | ⟨⟨b, hb, hbx⟩, ⟨c, hc, hcx⟩⟩
  · obtain ⟨f1, hf1, h1⟩ := att hax
    obtain ⟨f2, hf2, h2⟩ := att hdx
    exact core_AD hG hK F hFc hF hIH ⟨f1, hf1, a, ha, h1⟩ ⟨f2, hf2, d, hd, h2⟩
  · obtain ⟨f1, hf1, h1⟩ := att hbx
    obtain ⟨f2, hf2, h2⟩ := att hcx
    refine core_AD hG (maxcube_swap hK) F hFc
      (fun f hf => ⟨by obtain ⟨e1, e2, e3, e4⟩ := (hF f hf).1; exact ⟨e2, e1, e4, e3⟩, by
        rw [attach_swap']; exact minor_swap' (hF f hf).2⟩)
      (fun S hS hlt hSc => by rw [attach_swap']; exact shape_swap (hIH S hS hlt hSc))
      ⟨f1, hf1, b, hb, h1⟩ ⟨f2, hf2, c, hc, h2⟩
end shape
end S14R
open StrongPerfectGraph.Main SPGT SPGT.S14
namespace S14R
variable {V : Type*}
theorem ip_rev_list {G : SimpleGraph V} {p : List V} (h : IsInducedPath G p) :
    IsInducedPath G p.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨p.length - 1 - i, by omega⟩ ⟨p.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  omega
theorem indp1 {G : SimpleGraph V} (x : V) : IsInducedPath G [x] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
def pairOK (G : SimpleGraph V) (P Q : List V) : Prop :=
  ∀ y ∈ P, ∀ z ∈ Q, G.Adj y z ↔ P.head? = some y ∧ Q.head? = some z
theorem pairOK_symm {G : SimpleGraph V} {P Q : List V} (h : pairOK G P Q) : pairOK G Q P := by
  intro y hy z hz
  rw [G.adj_comm, h z hz y hy, and_comm]
theorem twisted_K4 [Fintype V] [DecidableEq V] {G : SimpleGraph V} {q : ℕ → V} {m : ℕ}
    (hq : SPGT.RR.IP G q m) (hm : Odd m) {a1 a2 b1 b2 c d : V}
    (qa1 : ∀ t ≤ m, G.Adj (q t) a1 ↔ t = 0) (qb1 : ∀ t ≤ m, G.Adj (q t) b1 ↔ t = 0)
    (qa2 : ∀ t ≤ m, G.Adj (q t) a2 ↔ t = m) (qb2 : ∀ t ≤ m, G.Adj (q t) b2 ↔ t = m)
    (qc : ∀ t ≤ m, ¬ G.Adj (q t) c) (qd : ∀ t ≤ m, ¬ G.Adj (q t) d)
    (hne : ∀ t ≤ m, q t ≠ a1 ∧ q t ≠ a2 ∧ q t ≠ b1 ∧ q t ≠ b2 ∧ q t ≠ c ∧ q t ≠ d)
    (eaa : G.Adj a1 a2) (eab1 : G.Adj a1 b1) (ebb : G.Adj b1 b2) (eab2 : G.Adj a2 b2)
    (nab : ¬ G.Adj a1 b2) (nba : ¬ G.Adj b1 a2) (eca1 : G.Adj c a1) (eca2 : G.Adj c a2)
    (edb1 : G.Adj d b1) (edb2 : G.Adj d b2) (ecd : G.Adj c d) (ncb1 : ¬ G.Adj c b1)
    (ncb2 : ¬ G.Adj c b2) (nda1 : ¬ G.Adj d a1) (nda2 : ¬ G.Adj d a2) : AppearsK4 G := by
  obtain ⟨k, hk⟩ := hm
  have hm1 : 1 ≤ m := by omega
  have qa1_0 := (qa1 0 (by omega)).2 rfl
  have qb1_0 := (qb1 0 (by omega)).2 rfl
  have qa2_m := (qa2 m le_rfl).2 rfl
  have qb2_m := (qb2 m le_rfl).2 rfl
  have d_a1b2 : a1 ≠ b2 := fun e => by
    have := (qb2 0 (by omega)).1 (e ▸ qa1_0); omega
  have d_a1d : a1 ≠ d := fun e => qd 0 (by omega) (e ▸ qa1_0)
  have d_a2b1 : a2 ≠ b1 := fun e => by
    have := (qa2 0 (by omega)).1 (e ▸ qb1_0); omega
  have d_a2d : a2 ≠ d := fun e => qd m le_rfl (e ▸ qa2_m)
  have d_b1c : b1 ≠ c := fun e => qc 0 (by omega) (e ▸ qb1_0)
  have d_b2c : b2 ≠ c := fun e => qc m le_rfl (e ▸ qb2_m)
  have d_a1a2 := eaa.ne
  have d_a1b1 := eab1.ne
  have d_b1b2 := ebb.ne
  have d_a2b2 := eab2.ne
  have d_ca1 := eca1.ne
  have d_ca2 := eca2.ne
  have d_db1 := edb1.ne
  have d_db2 := edb2.ne
  have d_cd := ecd.ne
  set L := (List.range (m + 1)).map q with hL
  have memL : ∀ y, y ∈ L ↔ ∃ t ≤ m, q t = y := fun y => rmap_mem
  have hd0 : ∀ t ≤ m, L.head? = some (q t) ↔ t = 0 := by
    intro t ht
    rw [hL, rmap_head, Option.some.injEq]
    exact ⟨fun h => (hq.inj 0 t (by omega) ht h).symm, fun h => h ▸ rfl⟩
  have hdm : ∀ t ≤ m, L.reverse.head? = some (q t) ↔ t = m := by
    intro t ht
    rw [List.head?_reverse, hL, rmap_last, Option.some.injEq]
    exact ⟨fun h => (hq.inj m t le_rfl ht h).symm, fun h => h ▸ rfl⟩
  set R : Fin 4 → Fin 4 → List V :=
    ![![[], L, [a1], [b1]], ![L.reverse, [], [a2], [b2]], ![[a1], [a2], [], [c, d]],
      ![[b1], [b2], [d, c], []]] with hR
  let lab : V → Sym2 (Fin 4) := fun y =>
    if y = a1 then s(0, 2) else if y = b1 then s(0, 3) else if y = a2 then s(1, 2)
    else if y = b2 then s(1, 3) else if y = c then s(2, 3) else if y = d then s(2, 3)
    else s(0, 1)
  have l_a1 : lab a1 = s(0, 2) := by simp [lab]
  have l_b1 : lab b1 = s(0, 3) := by simp [lab, d_a1b1.symm]
  have l_a2 : lab a2 = s(1, 2) := by simp [lab, d_a1a2.symm, d_a2b1]
  have l_b2 : lab b2 = s(1, 3) := by simp [lab, d_a1b2.symm, d_b1b2.symm, d_a2b2.symm]
  have l_c : lab c = s(2, 3) := by simp [lab, d_ca1, d_b1c.symm, d_ca2, d_b2c.symm]
  have l_d : lab d = s(2, 3) := by
    simp [lab, d_a1d.symm, d_db1, d_a2d.symm, d_db2, d_cd.symm]
  have l_q : ∀ t ≤ m, lab (q t) = s(0, 1) := by
    intro t ht
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne t ht
    simp [lab, n1, n2, n3, n4, n5, n6]
  have lab_mem : ∀ u v : Fin 4, u ≠ v → ∀ y ∈ R u v, lab y = s(u, v) := by
    intro u v huv y hy
    fin_cases u <;> fin_cases v <;> simp [hR] at huv hy
    · obtain ⟨t, ht, rfl⟩ := (memL y).1 hy; rw [l_q t (by omega)]; rfl
    · subst hy; rw [l_a1]; rfl
    · subst hy; rw [l_b1]; rfl
    · obtain ⟨t, ht, rfl⟩ := (memL y).1 hy; rw [l_q t (by omega)]; exact Sym2.eq_swap
    · subst hy; rw [l_a2]; rfl
    · subst hy; rw [l_b2]; rfl
    · subst hy; rw [l_a1]; exact Sym2.eq_swap
    · subst hy; rw [l_a2]; exact Sym2.eq_swap
    · rcases hy with rfl | rfl
      · rw [l_c]; rfl
      · rw [l_d]; rfl
    · subst hy; rw [l_b1]; exact Sym2.eq_swap
    · subst hy; rw [l_b2]; exact Sym2.eq_swap
    · rcases hy with rfl | rfl
      · rw [l_d]; exact Sym2.eq_swap
      · rw [l_c]; exact Sym2.eq_swap
  have allV : ∀ u v : Fin 4, ∀ y ∈ R u v, (∃ t ≤ m, q t = y) ∨ y = a1 ∨ y = a2 ∨ y = b1 ∨
      y = b2 ∨ y = c ∨ y = d := by
    intro u v y hy
    fin_cases u <;> fin_cases v <;> simp [hR] at hy
    all_goals first
      | exact Or.inl ((memL y).1 hy)
      | (subst hy; simp)
      | (rcases hy with rfl | rfl <;> simp)
  have adj_inc : ∀ y z, ((∃ t ≤ m, q t = y) ∨ y = a1 ∨ y = a2 ∨ y = b1 ∨ y = b2 ∨ y = c ∨ y = d) →
      ((∃ t ≤ m, q t = z) ∨ z = a1 ∨ z = a2 ∨ z = b1 ∨ z = b2 ∨ z = c ∨ z = d) →
      G.Adj y z → ∃ i, i ∈ lab y ∧ i ∈ lab z := by
    intro y z hy hz hadj
    rcases hy with ⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with ⟨t', ht', rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := assumption) only [l_q, l_a1, l_a2, l_b1, l_b2, l_c, l_d] <;>
    first
      | (refine ⟨0, ?_, ?_⟩ <;> simp <;> done)
      | (refine ⟨1, ?_, ?_⟩ <;> simp <;> done)
      | (refine ⟨2, ?_, ?_⟩ <;> simp <;> done)
      | (refine ⟨3, ?_, ?_⟩ <;> simp <;> done)
      | exact absurd hadj (qc _ ‹_›)
      | exact absurd hadj.symm (qc _ ‹_›)
      | exact absurd hadj (qd _ ‹_›)
      | exact absurd hadj.symm (qd _ ‹_›)
      | exact absurd hadj nab
      | exact absurd hadj.symm nab
      | exact absurd hadj nba
      | exact absurd hadj.symm nba
  have p01_02 : pairOK G L [a1] := by
    intro y hy z hz
    obtain ⟨t, ht, rfl⟩ := (memL y).1 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    rw [qa1 t ht, hd0 t ht]; simp
  have p01_03 : pairOK G L [b1] := by
    intro y hy z hz
    obtain ⟨t, ht, rfl⟩ := (memL y).1 hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    rw [qb1 t ht, hd0 t ht]; simp
  have p02_03 : pairOK G [a1] [b1] := by
    intro y hy z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hz
    subst hy; subst hz; simp [eab1]
  have p10_12 : pairOK G L.reverse [a2] := by
    intro y hy z hz
    obtain ⟨t, ht, rfl⟩ := (memL y).1 (List.mem_reverse.1 hy)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    rw [qa2 t ht, hdm t ht]; simp
  have p10_13 : pairOK G L.reverse [b2] := by
    intro y hy z hz
    obtain ⟨t, ht, rfl⟩ := (memL y).1 (List.mem_reverse.1 hy)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    rw [qb2 t ht, hdm t ht]; simp
  have p12_13 : pairOK G [a2] [b2] := by
    intro y hy z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hz
    subst hy; subst hz; simp [eab2]
  have p20_21 : pairOK G [a1] [a2] := by
    intro y hy z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hz
    subst hy; subst hz; simp [eaa]
  have p20_23 : pairOK G [a1] [c, d] := by
    intro y hy z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hz
    subst hy
    rcases hz with rfl | rfl
    · simp [eca1.symm]
    · simp [d_cd]; exact fun h => nda1 h.symm
  have p21_23 : pairOK G [a2] [c, d] := by
    intro y hy z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hz
    subst hy
    rcases hz with rfl | rfl
    · simp [eca2.symm]
    · simp [d_cd]; exact fun h => nda2 h.symm
  have p30_31 : pairOK G [b1] [b2] := by
    intro y hy z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hz
    subst hy; subst hz; simp [ebb]
  have p30_32 : pairOK G [b1] [d, c] := by
    intro y hy z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hz
    subst hy
    rcases hz with rfl | rfl
    · simp [edb1.symm]
    · simp [d_cd.symm]; exact fun h => ncb1 h.symm
  have p31_32 : pairOK G [b2] [d, c] := by
    intro y hy z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy hz
    subst hy
    rcases hz with rfl | rfl
    · simp [edb2.symm]
    · simp [d_cd.symm]; exact fun h => ncb2 h.symm
  have hApp : IsAppearance (⊤ : SimpleGraph (Fin 4)) G R := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v huv
      fin_cases u <;> fin_cases v <;> simp at huv
      · exact ⟨SPGT.RR.isInducedPath_of_IP hq, rfl⟩
      · exact ⟨indp1 a1, rfl⟩
      · exact ⟨indp1 b1, rfl⟩
      · exact ⟨ip_rev_list (SPGT.RR.isInducedPath_of_IP hq), by simp [hR]⟩
      · exact ⟨indp1 a2, rfl⟩
      · exact ⟨indp1 b2, rfl⟩
      · exact ⟨indp1 a1, rfl⟩
      · exact ⟨indp1 a2, rfl⟩
      · exact ⟨indp2 ecd, rfl⟩
      · exact ⟨indp1 b1, rfl⟩
      · exact ⟨indp1 b2, rfl⟩
      · exact ⟨indp2 ecd.symm, rfl⟩
    · intro u v w x huv hwx hne y hy hy'
      rw [SimpleGraph.top_adj] at huv hwx
      exact hne ((lab_mem u v huv y hy).symm.trans (lab_mem w x hwx y hy'))
    · intro u v w x huv hwx h1 h2 h3 h4 y hy z hz hadj
      rw [SimpleGraph.top_adj] at huv hwx
      obtain ⟨i, hi1, hi2⟩ := adj_inc y z (allV u v y hy) (allV w x z hz) hadj
      rw [lab_mem u v huv y hy, Sym2.mem_iff] at hi1
      rw [lab_mem w x hwx z hz, Sym2.mem_iff] at hi2
      rcases hi1 with rfl | rfl <;> rcases hi2 with h | h
      · exact h1 h
      · exact h2 h
      · exact h3 h
      · exact h4 h
    · intro u v w huv huw hvw
      rw [SimpleGraph.top_adj] at huv huw
      fin_cases u <;> fin_cases v <;> fin_cases w <;> simp at huv huw hvw
      · exact p01_02
      · exact p01_03
      · exact pairOK_symm p01_02
      · exact p02_03
      · exact pairOK_symm p01_03
      · exact pairOK_symm p02_03
      · exact p10_12
      · exact p10_13
      · exact pairOK_symm p10_12
      · exact p12_13
      · exact pairOK_symm p10_13
      · exact pairOK_symm p12_13
      · exact p20_21
      · exact p20_23
      · exact pairOK_symm p20_21
      · exact p21_23
      · exact pairOK_symm p20_23
      · exact pairOK_symm p21_23
      · exact p30_31
      · exact p30_32
      · exact pairOK_symm p30_31
      · exact p31_32
      · exact pairOK_symm p30_32
      · exact pairOK_symm p31_32
    · refine ⟨![0, 0, 1, 1], ?_⟩
      intro u v huv
      rw [SimpleGraph.top_adj] at huv
      have hev : ((m + 1 : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).2 ⟨k + 1, by omega⟩
      have hLl : L.length = m + 1 := by simp [hL]
      fin_cases u <;> fin_cases v <;> simp [hR] at huv ⊢
      all_goals first | exact hev.symm | decide | (push_cast at hev ⊢; exact hev.symm) | rfl | (rw [hLl]; exact hev.symm)
  exact (SPGT.S10.appears_of_appearance G R hApp).1
end S14R
open StrongPerfectGraph.Main SPGT SPGT.S14
namespace S14R
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B C D : Set V}
  {q : ℕ → V} {m : ℕ}
structure ABCtx (G : SimpleGraph V) (A B C D : Set V) (q : ℕ → V) (m : ℕ) : Prop where
  ip : SPGT.RR.IP G q m
  odd : Odd m
  out : ∀ t ≤ m, q t ∉ A ∧ q t ∉ B ∧ q t ∉ C ∧ q t ∉ D
  noC : ∀ t ≤ m, ∀ c ∈ C, ¬ G.Adj (q t) c
  noD : ∀ t ≤ m, ∀ d ∈ D, ¬ G.Adj (q t) d
  hmin : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b → ∀ i ≤ m, ∀ j ≤ m, G.Adj (q i) a → G.Adj (q j) b →
    (i = 0 ∧ j = m) ∨ (i = m ∧ j = 0)
theorem ABCtx.m1 (h : ABCtx G A B C D q m) : 1 ≤ m := by
  obtain ⟨k, hk⟩ := h.odd; omega
theorem ABCtx.ne (h : ABCtx G A B C D q m) {t : ℕ} (ht : t ≤ m) {x : V}
    (hx : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) : q t ≠ x := by
  intro e
  obtain ⟨h1, h2, h3, h4⟩ := h.out t ht
  rw [e] at h1 h2 h3 h4
  tauto
theorem ABCtx.onlyA (h : ABCtx G A B C D q m) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (nab : ¬ G.Adj a b) (ha0 : G.Adj (q 0) a) (hbm : G.Adj (q m) b) :
    ∀ t ≤ m, G.Adj (q t) a ↔ t = 0 := by
  have := h.m1
  intro t ht
  refine ⟨fun e => ?_, fun e => e ▸ ha0⟩
  rcases h.hmin a ha b hb nab t ht m le_rfl e hbm with ⟨h1, -⟩ | ⟨-, h2⟩ <;> omega
theorem ABCtx.onlyB (h : ABCtx G A B C D q m) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (nab : ¬ G.Adj a b) (ha0 : G.Adj (q 0) a) (hbm : G.Adj (q m) b) :
    ∀ t ≤ m, G.Adj (q t) b ↔ t = m := by
  have := h.m1
  intro t ht
  refine ⟨fun e => ?_, fun e => e ▸ hbm⟩
  rcases h.hmin a ha b hb nab 0 (by omega) t ht ha0 e with ⟨-, h1⟩ | ⟨h2, -⟩ <;> omega
theorem ABCtx.swap (h : ABCtx G A B C D q m) : ABCtx G B A D C (fun t => q (m - t)) m := by
  refine ⟨h.ip.rev, h.odd, fun t ht => ?_, fun t ht c hc => h.noD _ (by omega) c hc,
    fun t ht d hd => h.noC _ (by omega) d hd, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.out (m - t) (by omega)
    exact ⟨h2, h1, h4, h3⟩
  · intro a ha b hb nab i hi j hj e1 e2
    rcases h.hmin b hb a ha (fun e => nab e.symm) (m - j) (by omega) (m - i) (by omega) e2 e1 with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
theorem nev {m : ℕ} (h : Odd m) {n : ℕ} (hn : Even n) (k : ℕ) (hk : n = m + 2 * k) : False := by
  obtain ⟨r, hr⟩ := h; obtain ⟨s, hs⟩ := hn; omega
theorem ab_step1 (hG : F5 G) (hK : IsMaximalCube G A B C D) (h : ABCtx G A B C D q m)
    (hA : ∀ x ∈ A, G.Adj (q 0) x ∧ ∃ y ∈ B, ¬ G.Adj x y ∧ G.Adj (q m) y)
    (hB : ∀ y ∈ B, G.Adj (q m) y ∧ ∃ x ∈ A, ¬ G.Adj x y ∧ G.Adj (q 0) x) : False := by
  have hm1 := h.m1
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  have q0B : ∀ y ∈ B, ¬ G.Adj (q 0) y := by
    intro y hy e
    obtain ⟨-, x, hx, nxy, hx0⟩ := hB y hy
    rcases h.hmin x hx y hy nxy 0 (by omega) 0 (by omega) hx0 e with ⟨-, h2⟩ | ⟨h1, -⟩ <;> omega
  have qmA : ∀ x ∈ A, ¬ G.Adj (q m) x := by
    intro x hx e
    obtain ⟨-, y, hy, nxy, hym⟩ := hA x hx
    rcases h.hmin x hx y hy nxy m le_rfl m le_rfl e hym with ⟨h1, -⟩ | ⟨-, h2⟩ <;> omega
  have qA : ∀ x ∈ A, ∀ t ≤ m, G.Adj (q t) x ↔ t = 0 := by
    intro x hx
    obtain ⟨h0, y, hy, nxy, hym⟩ := hA x hx
    exact h.onlyA hx hy nxy h0 hym
  have qB : ∀ y ∈ B, ∀ t ≤ m, G.Adj (q t) y ↔ t = m := by
    intro y hy
    obtain ⟨hm, x, hx, nxy, hx0⟩ := hB y hy
    exact h.onlyB hx hy nxy hx0 hm
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain rfl : m = 1 := by omega
    have e01 : G.Adj (q 0) (q 1) := (h.ip.adj 0 1 (by omega) le_rfl).2 (Or.inl rfl)
    exact ext_free hK (h.out 0 (by omega)) (h.out 1 le_rfl) e01
      (fun a ha => (qA a ha 0 (by omega)).2 rfl) q0B
      (fun b hb => (qB b hb 1 le_rfl).2 rfl) qmA
      (h.noC 0 (by omega)) (h.noD 0 (by omega)) (h.noC 1 le_rfl) (h.noD 1 le_rfl)
  · obtain ⟨a1, b1, b2, a2, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := sq_exists sAB
    refine hG.2.1 (long_prism h.ip hm2 (qA a1 s1) (qA a2 s2) (qB b1 s3) (qB b2 s4)
      (fun t ht => ⟨h.ne ht (Or.inl s1), h.ne ht (Or.inr (Or.inl s3)), h.ne ht (Or.inl s2),
        h.ne ht (Or.inr (Or.inl s4))⟩) s5 s7.symm s8.symm s6 s9 (fun e => s10 e.symm))
theorem ab_core (hG : F5 G) (hK : IsMaximalCube G A B C D) (h : ABCtx G A B C D q m)
    {a : V} (ha : a ∈ A) (ha0 : G.Adj (q 0) a) (hab : ∃ y ∈ B, ¬ G.Adj a y ∧ G.Adj (q m) y)
    {x : V} (hx : x ∈ A) (hxA : ¬ (G.Adj (q 0) x ∧ ∃ y ∈ B, ¬ G.Adj x y ∧ G.Adj (q m) y)) :
    False := by
  have hm1 := h.m1
  have hB := noOdd hG.1.1
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  set A' := {x | x ∈ A ∧ G.Adj (q 0) x ∧ ∃ y ∈ B, ¬ G.Adj x y ∧ G.Adj (q m) y} with hA'
  obtain ⟨a1, b1, b2, a2, hsq, ha1, ha2⟩ := sq_partA sAB (X := A') (fun z hz => hz.1)
    (x := a) ⟨ha, ha0, hab⟩ hx (fun hz => hxA hz.2)
  obtain ⟨s1, s2, s3, s4, e_a1b1, e_b1b2, e_b2a2, e_a2a1, n_a1b2, n_b1a2⟩ := hsq
  obtain ⟨-, h_a1q0, b, hb, n_a1b, h_bqm⟩ := ha1
  have qa1 := h.onlyA s1 hb n_a1b h_a1q0 h_bqm
  have qb := h.onlyB s1 hb n_a1b h_a1q0 h_bqm
  obtain ⟨c, hc, d, hd, ecd⟩ := adj_CD hK.1
  have eca1 : G.Adj c a1 := (cAC a1 s1 c hc).symm
  have eca2 : G.Adj c a2 := (cAC a2 s2 c hc).symm
  have edb1 : G.Adj d b1 := (cBD b1 s3 d hd).symm
  have edb2 : G.Adj d b2 := (cBD b2 s4 d hd).symm
  have edb : G.Adj d b := (cBD b hb d hd).symm
  have ncb1 : ¬ G.Adj c b1 := fun e => aBC b1 s3 c hc e.symm
  have ncb2 : ¬ G.Adj c b2 := fun e => aBC b2 s4 c hc e.symm
  have ncb : ¬ G.Adj c b := fun e => aBC b hb c hc e.symm
  have nda1 : ¬ G.Adj d a1 := fun e => aAD a1 s1 d hd e.symm
  have nda2 : ¬ G.Adj d a2 := fun e => aAD a2 s2 d hd e.symm
  have qc : ∀ t ≤ m, ¬ G.Adj (q t) c := fun t ht => h.noC t ht c hc
  have qd : ∀ t ≤ m, ¬ G.Adj (q t) d := fun t ht => h.noD t ht d hd
  have nA : ∀ {y}, y ∈ A → ∀ t ≤ m, q t ≠ y := fun hy t ht => h.ne ht (Or.inl hy)
  have nB : ∀ {y}, y ∈ B → ∀ t ≤ m, q t ≠ y := fun hy t ht => h.ne ht (Or.inr (Or.inl hy))
  have nC : ∀ t ≤ m, q t ≠ c := fun t ht => h.ne ht (Or.inr (Or.inr (Or.inl hc)))
  have nD : ∀ t ≤ m, q t ≠ d := fun t ht => h.ne ht (Or.inr (Or.inr (Or.inr hd)))
  have dAB' : ∀ {y z}, y ∈ A → z ∈ B → y ≠ z := fun hy hz => ne_of_disj dAB hy hz
  have hodd := h.odd
  by_cases hb2 : G.Adj (q m) b2
  · have qb2 := h.onlyB s1 s4 n_a1b2 h_a1q0 hb2
    have ex_a2 : ∃ i ≤ m, G.Adj (q i) a2 := by
      by_contra hn
      push_neg at hn
      exact nev hodd (hole3 hB h.ip e_b2a2 e_a2a1 (fun e => n_a1b2 e.symm)
        (dAB' s1 s4).symm (fun t ht => ⟨nB s4 t ht, nA s2 t ht, nA s1 t ht⟩) qb2 hn qa1) 2 (by omega)
    have ex_b1 : ∃ j ≤ m, G.Adj (q j) b1 := by
      by_contra hn
      push_neg at hn
      exact nev hodd (hole3 hB h.ip e_b1b2.symm e_a1b1.symm (fun e => n_a1b2 e.symm)
        (dAB' s1 s4).symm (fun t ht => ⟨nB s4 t ht, nB s3 t ht, nA s1 t ht⟩) qb2 hn qa1) 2 (by omega)
    obtain ⟨i, hi, h_a2i⟩ := ex_a2
    obtain ⟨j, hj, h_b1j⟩ := ex_b1
    have nab21 : ¬ G.Adj a2 b1 := fun e => n_b1a2 e.symm
    rcases h.hmin a2 s2 b1 s3 nab21 i hi j hj h_a2i h_b1j with ⟨hi0, hjm⟩ | ⟨him, hj0⟩
    · exact ha2 ⟨s2, hi0 ▸ h_a2i, b1, s3, nab21, hjm ▸ h_b1j⟩
    · have qa2 : ∀ t ≤ m, G.Adj (q t) a2 ↔ t = m := by
        intro t ht
        refine ⟨fun e => ?_, fun e => by rw [e, ← him]; exact h_a2i⟩
        rcases h.hmin a2 s2 b1 s3 nab21 t ht j hj e h_b1j with ⟨-, h2⟩ | ⟨h1, -⟩ <;> omega
      have qb1 : ∀ t ≤ m, G.Adj (q t) b1 ↔ t = 0 := by
        intro t ht
        refine ⟨fun e => ?_, fun e => by rw [e, ← hj0]; exact h_b1j⟩
        rcases h.hmin a2 s2 b1 s3 nab21 i hi t ht h_a2i e with ⟨h1, -⟩ | ⟨-, h2⟩ <;> omega
      exact hG.1.2.1 (twisted_K4 h.ip hodd qa1 qb1 qa2 qb2 qc qd
        (fun t ht => ⟨nA s1 t ht, nA s2 t ht, nB s3 t ht, nB s4 t ht, nC t ht, nD t ht⟩)
        e_a2a1.symm e_a1b1 e_b1b2 e_b2a2.symm n_a1b2 n_b1a2 eca1 eca2 edb1 edb2 ecd ncb1 ncb2
        nda1 nda2)
  · have nb2 : ∀ t ≤ m, ¬ G.Adj (q t) b2 := by
      intro t ht e
      rcases h.hmin a1 s1 b2 s4 n_a1b2 0 (by omega) t ht h_a1q0 e with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hb2 (h2 ▸ e)
      · omega
    have hbb2 : b ≠ b2 := fun e => hb2 (e ▸ h_bqm)
    have hba1 : b ≠ a1 := (dAB' s1 hb).symm
    have nba1 : ¬ G.Adj b a1 := fun e => n_a1b e.symm
    by_cases ha2q : ∃ i ≤ m, G.Adj (q i) a2
    · obtain ⟨i, hi, h_a2i⟩ := ha2q
      have nab21 : ¬ G.Adj a2 b1 := fun e => n_b1a2 e.symm
      have nb1 : ∀ t ≤ m, ¬ G.Adj (q t) b1 := by
        intro t ht e
        rcases h.hmin a2 s2 b1 s3 nab21 i hi t ht h_a2i e with ⟨hi0, htm⟩ | ⟨him, ht0⟩
        · exact ha2 ⟨s2, hi0 ▸ h_a2i, b1, s3, nab21, htm ▸ e⟩
        · have qa2 : ∀ s ≤ m, G.Adj (q s) a2 ↔ s = m := by
            intro s hs
            refine ⟨fun e' => ?_, fun e' => by rw [e', ← him]; exact h_a2i⟩
            rcases h.hmin a2 s2 b1 s3 nab21 s hs t ht e' e with ⟨-, h2⟩ | ⟨h1, -⟩ <;> omega
          have qb1 : ∀ s ≤ m, G.Adj (q s) b1 ↔ s = 0 := by
            intro s hs
            refine ⟨fun e' => ?_, fun e' => by rw [e', ← ht0]; exact e⟩
            rcases h.hmin a2 s2 b1 s3 nab21 i hi s hs h_a2i e' with ⟨h1, -⟩ | ⟨-, h2⟩ <;> omega
          exact nev hodd (hole3 hB h.ip e_b2a2.symm e_b1b2.symm nab21 (dAB' s2 s3)
            (fun s hs => ⟨nA s2 s hs, nB s4 s hs, nB s3 s hs⟩) qa2 nb2 qb1) 2 (by omega)
      have nbb1 : ¬ G.Adj b b1 := by
        intro e
        exact nev hodd (hole3 hB h.ip e e_a1b1.symm nba1 hba1
          (fun s hs => ⟨nB hb s hs, nB s3 s hs, nA s1 s hs⟩) qb nb1 qa1) 2 (by omega)
      have hbb1 : b ≠ b1 := fun e => n_a1b (e ▸ e_a1b1)
      by_cases hba2 : G.Adj b a2
      · have := hole4 hB (SPGT.RR.IP.single G b) e_a2a1 e_a1b1 edb1.symm nab21
          (fun e => nda2 e.symm) (fun e => nda1 e.symm)
          (fun s hs => ⟨(dAB' s2 hb).symm, hba1, hbb1, ne_of_disj dBD hb hd⟩)
          (fun s hs => ⟨fun _ => by omega, fun _ => hba2⟩) (fun s hs => nba1)
          (fun s hs => nbb1) (fun s hs => ⟨fun _ => by omega, fun _ => edb.symm⟩)
        exact absurd this (by decide)
      · obtain ⟨j, -, hjm, h_a2j, hjmax⟩ := SPGT.RR.exists_max (P := fun t => G.Adj (q t) a2)
          (i := 0) (j := m) ⟨i, Nat.zero_le _, hi, h_a2i⟩
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · exact ha2 ⟨s2, hj0 ▸ h_a2j, b, hb, fun e => hba2 e.symm, h_bqm⟩
        · have hr := h.ip.sub j m hjm le_rfl
          have c0 : ∀ t ≤ m - j, G.Adj (q (j + t)) b ↔ t = m - j := by
            intro t ht; rw [qb (j + t) (by omega)]; omega
          have c4 : ∀ t ≤ m - j, G.Adj (q (j + t)) a2 ↔ t = 0 := by
            intro t ht
            refine ⟨fun e => ?_, fun e => by rw [e, Nat.add_zero]; exact h_a2j⟩
            by_contra hne
            exact hjmax (j + t) (by omega) (by omega) e
          have e1 := hole4 hB hr edb.symm ecd.symm eca2 (fun e => ncb e.symm) hba2
            (fun e => nda2 e)
            (fun t ht => ⟨nB hb _ (by omega), nD _ (by omega), nC _ (by omega), nA s2 _ (by omega)⟩)
            c0 (fun t ht => qd _ (by omega)) (fun t ht => qc _ (by omega)) c4
          have e2 := hole5 hB hr edb.symm edb1 e_a1b1.symm e_a2a1.symm nbb1 nba1 hba2
            (fun e => nda1 e) (fun e => nda2 e) n_b1a2
            (fun t ht => ⟨nB hb _ (by omega), nD _ (by omega), nB s3 _ (by omega),
              nA s1 _ (by omega), nA s2 _ (by omega)⟩)
            c0 (fun t ht => qd _ (by omega)) (fun t ht => nb1 _ (by omega))
            (fun t ht e => by have := (qa1 (j + t) (by omega)).1 e; omega) c4
          exact par e1 e2 (by omega)
    · push_neg at ha2q
      by_cases hba2 : G.Adj b a2
      · exact nev hodd (hole3 hB h.ip hba2 e_a2a1 nba1 hba1
          (fun s hs => ⟨nB hb s hs, nA s2 s hs, nA s1 s hs⟩) qb ha2q qa1) 2 (by omega)
      · by_cases hbb2' : G.Adj b b2
        · have nbc : ¬ G.Adj b c := fun e => ncb e.symm
          have na1d : ¬ G.Adj a1 d := fun e => nda1 e.symm
          set p : ℕ → V := fun t => if t ≤ m + 1 then (if t = 0 then a1 else q (t - 1)) else b
            with hp
          have hp1 := ip_cons h.ip (a := a1) (fun j hj => (nA s1 j hj).symm)
            (fun j hj => by rw [G.adj_comm]; exact qa1 j hj)
          have hp2 := ip_snoc hp1 (b := b) (fun j hj => by
              by_cases h0 : j = 0
              · rw [if_pos h0]; exact hba1.symm
              · rw [if_neg h0]; exact nB hb _ (by omega))
            (fun j hj => by
              by_cases h0 : j = 0
              · rw [if_pos h0]; subst h0
                exact ⟨fun e => absurd e.symm nba1, fun e => by omega⟩
              · rw [if_neg h0, qb _ (by omega)]; omega)
          have pc : ∀ t ≤ m + 2, (t = 0 ∧ p t = a1) ∨ (1 ≤ t ∧ t ≤ m + 1 ∧ p t = q (t - 1)) ∨
              (t = m + 2 ∧ p t = b) := by
            intro t ht
            by_cases h0 : t = 0
            · left; exact ⟨h0, by simp [hp, h0]⟩
            · by_cases h1 : t ≤ m + 1
              · right; left; exact ⟨by omega, h1, by simp [hp, h0, h1]⟩
              · right; right; exact ⟨by omega, by simp [hp, h1]⟩
          have hp2' : SPGT.RR.IP G p (m + 1 + 1) := hp2
          refine hG.2.1 (long_prism (x1 := a2) (x2 := c) (y1 := b2) (y2 := d) hp2' (by omega)
            ?_ ?_ ?_ ?_ ?_ e_b2a2.symm ecd eca2.symm edb2.symm (fun e => nda2 e.symm) ncb2)
          · intro t ht
            rcases pc t ht with ⟨h0, he⟩ | ⟨h0, h1, he⟩ | ⟨h0, he⟩ <;> rw [he]
            · simp [h0, e_a2a1.symm]
            · simp only [ha2q (t - 1) (by omega), false_iff]; omega
            · simp only [hba2, false_iff]; omega
          · intro t ht
            rcases pc t ht with ⟨h0, he⟩ | ⟨h0, h1, he⟩ | ⟨h0, he⟩ <;> rw [he]
            · simp [h0, eca1.symm]
            · simp only [qc (t - 1) (by omega), false_iff]; omega
            · simp only [nbc, false_iff]; omega
          · intro t ht
            rcases pc t ht with ⟨h0, he⟩ | ⟨h0, h1, he⟩ | ⟨h0, he⟩ <;> rw [he]
            · simp only [n_a1b2, false_iff]; omega
            · simp only [nb2 (t - 1) (by omega), false_iff]; omega
            · simp [h0, hbb2']
          · intro t ht
            rcases pc t ht with ⟨h0, he⟩ | ⟨h0, h1, he⟩ | ⟨h0, he⟩ <;> rw [he]
            · simp only [na1d, false_iff]; omega
            · simp only [qd (t - 1) (by omega), false_iff]; omega
            · simp [h0, edb.symm]
          · intro t ht
            rcases pc t ht with ⟨h0, he⟩ | ⟨h0, h1, he⟩ | ⟨h0, he⟩ <;> rw [he]
            · exact ⟨e_a2a1.ne.symm, dAB' s1 s4, ne_of_disj dAC s1 hc, ne_of_disj dAD s1 hd⟩
            · exact ⟨nA s2 _ (by omega), nB s4 _ (by omega), nC _ (by omega), nD _ (by omega)⟩
            · exact ⟨(dAB' s2 hb).symm, hbb2, (ne_of_disj dBC hb hc), (ne_of_disj dBD hb hd)⟩
        · exact nev hodd (hole5 hB h.ip edb.symm edb2 e_b2a2 e_a2a1 hbb2' hba2 nba1
            (fun e => nda2 e) (fun e => nda1 e) (fun e => n_a1b2 e.symm)
            (fun s hs => ⟨nB hb s hs, nD s hs, nB s4 s hs, nA s2 s hs, nA s1 s hs⟩)
            qb qd nb2 ha2q qa1) 3 (by omega)
theorem ab_main (hG : F5 G) (hK : IsMaximalCube G A B C D) (F : Set V)
    (hFc : IsConnectedSet G F)
    (hF : ∀ f ∈ F, (f ∉ A ∧ f ∉ B ∧ f ∉ C ∧ f ∉ D) ∧ MinorShape G A B C D (Attach G A B C D {f}))
    (hX : Attach G A B C D F ⊆ A ∪ B) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hfa : ∃ f ∈ F, G.Adj f a) (hfb : ∃ f ∈ F, G.Adj f b) : G.Adj a b := by
  classical
  by_contra nab
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  have hB := noOdd hG.1.1
  let P : ℕ → Prop := fun n => ∃ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b ∧ ∃ q : ℕ → V,
    SPGT.RR.IP G q n ∧ (∀ t ≤ n, q t ∈ F) ∧ G.Adj (q 0) a ∧ G.Adj (q n) b
  have hex : ∃ n, P n := by
    obtain ⟨u, hu, hua⟩ := hfa
    obtain ⟨w, hw, hwb⟩ := hfb
    have hreach := hgraph_of_induce (T := F.toFinset) (fun x hx => Set.mem_toFinset.2 hx) hu hw
      (hFc u hu w hw)
    obtain ⟨ℓ, r, hr, hr0, hrl, hrT⟩ := SPGT.RR.exists_induced_path G F.toFinset
      (Set.mem_toFinset.2 hu) (Set.mem_toFinset.2 hw) hreach
    exact ⟨ℓ, a, ha, b, hb, nab, r, hr, fun t ht => Set.mem_toFinset.1 (hrT t ht),
      by rw [hr0]; exact hua, by rw [hrl]; exact hwb⟩
  obtain ⟨a0, ha0, b0, hb0, nab0, q, hq, hqF, hqa, hqb⟩ := Nat.find_spec hex
  set m := Nat.find hex with hm
  have hmin' : ∀ n < m, ¬ P n := fun n hn => Nat.find_min hex hn
  have noCD : ∀ t ≤ m, ∀ x, x ∈ C ∨ x ∈ D → ¬ G.Adj (q t) x := by
    intro t ht x hx e
    have : x ∈ A ∪ B := hX ⟨Or.inr (Or.inr hx), q t, hqF t ht, e⟩
    rcases hx with hx | hx <;> rcases this with h' | h'
    · exact Set.disjoint_left.1 dAC h' hx
    · exact Set.disjoint_left.1 dBC h' hx
    · exact Set.disjoint_left.1 dAD h' hx
    · exact Set.disjoint_left.1 dBD h' hx
  have hmn : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b → ∀ i ≤ m, ∀ j ≤ m, G.Adj (q i) a →
      G.Adj (q j) b → (i = 0 ∧ j = m) ∨ (i = m ∧ j = 0) := by
    intro a' ha' b' hb' nab' i hi j hj ei ej
    rcases le_or_gt i j with hij | hij
    · have : ¬ (j - i < m) := fun hl => hmin' (j - i) hl ⟨a', ha', b', hb', nab',
        fun t => q (i + t), hq.sub i j hij hj, fun t ht => hqF _ (by omega),
        by simpa using ei, by
          show G.Adj (q (i + (j - i))) b'
          rw [show i + (j - i) = j by omega]; exact ej⟩
      left; omega
    · have : ¬ (i - j < m) := fun hl => hmin' (i - j) hl ⟨a', ha', b', hb', nab',
        fun t => q (j + (i - j - t)), (hq.sub j i hij.le hi).rev,
        fun t ht => hqF _ (by omega), by
          show G.Adj (q (j + (i - j - 0))) a'
          rw [show j + (i - j - 0) = i by omega]; exact ei, by
          show G.Adj (q (j + (i - j - (i - j)))) b'
          rw [show j + (i - j - (i - j)) = j by omega]; exact ej⟩
      right; omega
  have qa : ∀ t ≤ m, G.Adj (q t) a0 ↔ t = 0 := fun t ht =>
    ⟨fun e => by
      rcases hmn a0 ha0 b0 hb0 nab0 t ht m le_rfl e hqb with ⟨h1, -⟩ | ⟨h1, h2⟩ <;> omega,
     fun e => e ▸ hqa⟩
  have qb : ∀ t ≤ m, G.Adj (q t) b0 ↔ t = m := fun t ht =>
    ⟨fun e => by
      rcases hmn a0 ha0 b0 hb0 nab0 0 (Nat.zero_le _) t ht hqa e with ⟨-, h1⟩ | ⟨h1, h2⟩ <;>
        omega,
     fun e => e ▸ hqb⟩
  obtain ⟨c, hc, d, hd, ecd⟩ := adj_CD hK.1
  have hne : ∀ t ≤ m, ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → q t ≠ x := by
    intro t ht x hx e
    obtain ⟨h1, h2, h3, h4⟩ := (hF _ (hqF t ht)).1
    rw [e] at h1 h2 h3 h4
    tauto
  have h5 := hole4 hB hq (cBD b0 hb0 d hd) ecd.symm (cAC a0 ha0 c hc).symm (aBC b0 hb0 c hc)
    (fun e => nab0 e.symm) (fun e => aAD a0 ha0 d hd e.symm)
    (fun t ht => ⟨hne t ht b0 (Or.inr (Or.inl hb0)), hne t ht d (Or.inr (Or.inr (Or.inr hd))),
      hne t ht c (Or.inr (Or.inr (Or.inl hc))), hne t ht a0 (Or.inl ha0)⟩)
    qb (fun t ht => noCD t ht d (Or.inr hd)) (fun t ht => noCD t ht c (Or.inl hc)) qa
  have hodd : Odd m := by obtain ⟨r, hr⟩ := h5; exact ⟨r - 3, by omega⟩
  have hctx : ABCtx G A B C D q m := ⟨hq, hodd, fun t ht => (hF _ (hqF t ht)).1,
    fun t ht c hc => noCD t ht c (Or.inl hc), fun t ht d hd => noCD t ht d (Or.inr hd), hmn⟩
  by_cases hAall : ∀ x ∈ A, G.Adj (q 0) x ∧ ∃ y ∈ B, ¬ G.Adj x y ∧ G.Adj (q m) y
  · by_cases hBall : ∀ y ∈ B, G.Adj (q m) y ∧ ∃ x ∈ A, ¬ G.Adj x y ∧ G.Adj (q 0) x
    · exact ab_step1 hG hK hctx hAall hBall
    · obtain ⟨y, hy⟩ := not_forall.1 hBall
      obtain ⟨hy, hny⟩ := _root_.not_imp.1 hy
      exact ab_core hG (maxcube_swap hK) hctx.swap (a := b0) hb0 (by simpa using hqb)
        ⟨a0, ha0, fun e => nab0 e.symm, by simpa using hqa⟩ (x := y) hy
        (fun ⟨h1, x, hx, h2, h3⟩ => hny ⟨by simpa using h1, x, hx, fun e => h2 e.symm,
          by simpa using h3⟩)
  · obtain ⟨x, hx⟩ := not_forall.1 hAall
    obtain ⟨hx, hnx⟩ := _root_.not_imp.1 hx
    exact ab_core hG hK hctx ha0 hqa ⟨b0, hb0, nab0, hqb⟩ hx hnx
theorem cd_main (hG : F5 G) (hK : IsMaximalCube G A B C D) (F : Set V)
    (hFc : IsConnectedSet G F)
    (hF : ∀ f ∈ F, (f ∉ A ∧ f ∉ B ∧ f ∉ C ∧ f ∉ D) ∧ MinorShape G A B C D (Attach G A B C D {f}))
    (hX : Attach G A B C D F ⊆ C ∪ D) {c d : V} (hc : c ∈ C) (hd : d ∈ D)
    (hfc : ∃ f ∈ F, G.Adj f c) (hfd : ∃ f ∈ F, G.Adj f d) : G.Adj c d := by
  classical
  by_contra ncd
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  let P : ℕ → Prop := fun n => ∃ q : ℕ → V,
    SPGT.RR.IP G q n ∧ (∀ t ≤ n, q t ∈ F) ∧ G.Adj (q 0) c ∧ G.Adj (q n) d
  have hex : ∃ n, P n := by
    obtain ⟨u, hu, hua⟩ := hfc
    obtain ⟨w, hw, hwb⟩ := hfd
    have hreach := hgraph_of_induce (T := F.toFinset) (fun x hx => Set.mem_toFinset.2 hx) hu hw
      (hFc u hu w hw)
    obtain ⟨ℓ, r, hr, hr0, hrl, hrT⟩ := SPGT.RR.exists_induced_path G F.toFinset
      (Set.mem_toFinset.2 hu) (Set.mem_toFinset.2 hw) hreach
    exact ⟨ℓ, r, hr, fun t ht => Set.mem_toFinset.1 (hrT t ht),
      by rw [hr0]; exact hua, by rw [hrl]; exact hwb⟩
  obtain ⟨q, hq, hqF, hqc, hqd⟩ := Nat.find_spec hex
  set m := Nat.find hex with hm
  have hmin' : ∀ n < m, ¬ P n := fun n hn => Nat.find_min hex hn
  have noAB : ∀ t ≤ m, ∀ x, x ∈ A ∨ x ∈ B → ¬ G.Adj (q t) x := by
    intro t ht x hx e
    have : x ∈ C ∪ D := hX ⟨hx.elim Or.inl (fun h => Or.inr (Or.inl h)),
      q t, hqF t ht, e⟩
    rcases hx with hx | hx <;> rcases this with h' | h'
    · exact Set.disjoint_left.1 dAC hx h'
    · exact Set.disjoint_left.1 dAD hx h'
    · exact Set.disjoint_left.1 dBC hx h'
    · exact Set.disjoint_left.1 dBD hx h'
  have qc : ∀ t ≤ m, G.Adj (q t) c ↔ t = 0 := by
    intro t ht
    refine ⟨fun e => ?_, fun e => e ▸ hqc⟩
    by_contra h0
    exact hmin' (m - t) (by omega) ⟨fun s => q (t + s), hq.sub t m ht le_rfl,
      fun s hs => hqF _ (by omega), by simpa using e, by
        show G.Adj (q (t + (m - t))) d
        rw [show t + (m - t) = m by omega]; exact hqd⟩
  have qd : ∀ t ≤ m, G.Adj (q t) d ↔ t = m := by
    intro t ht
    refine ⟨fun e => ?_, fun e => e ▸ hqd⟩
    by_contra h0
    exact hmin' t (by omega) ⟨q, hq.sub 0 t (Nat.zero_le _) ht |> fun h => by simpa using h,
      fun s hs => hqF _ (by omega), hqc, e⟩
  have hne : ∀ t ≤ m, ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → q t ≠ x := by
    intro t ht x hx e
    obtain ⟨h1, h2, h3, h4⟩ := (hF _ (hqF t ht)).1
    rw [e] at h1 h2 h3 h4
    tauto
  obtain ⟨a1, b1, b2, a2, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := sq_exists sAB
  have hcd : c ≠ d := ne_of_disj dCD hc hd
  set p : ℕ → V := fun t => if t ≤ m + 1 then (if t = 0 then c else q (t - 1)) else d with hp
  have hp1 := ip_cons hq (a := c) (fun j hj => (hne j hj c (Or.inr (Or.inr (Or.inl hc)))).symm)
    (fun j hj => by rw [G.adj_comm]; exact qc j hj)
  have hp2 := ip_snoc hp1 (b := d) (fun j hj => by
      by_cases h0 : j = 0
      · rw [if_pos h0]; exact hcd
      · rw [if_neg h0]; exact hne _ (by omega) d (Or.inr (Or.inr (Or.inr hd))))
    (fun j hj => by
      by_cases h0 : j = 0
      · rw [if_pos h0]; subst h0
        exact ⟨fun e => absurd e ncd, fun e => by omega⟩
      · rw [if_neg h0, qd _ (by omega)]; omega)
  have pc : ∀ t ≤ m + 2, (t = 0 ∧ p t = c) ∨ (1 ≤ t ∧ t ≤ m + 1 ∧ p t = q (t - 1)) ∨
      (t = m + 2 ∧ p t = d) := by
    intro t ht
    by_cases h0 : t = 0
    · left; exact ⟨h0, by simp [hp, h0]⟩
    · by_cases h1 : t ≤ m + 1
      · right; left; exact ⟨by omega, h1, by simp [hp, h0, h1]⟩
      · right; right; exact ⟨by omega, by simp [hp, h1]⟩
  have hp2' : SPGT.RR.IP G p (m + 1 + 1) := hp2
  have xs : ∀ x ∈ A, ∀ t ≤ m + 2, G.Adj (p t) x ↔ t = 0 := by
    intro x hx t ht
    rcases pc t ht with ⟨h0, he⟩ | ⟨h0, h1, he⟩ | ⟨h0, he⟩ <;> rw [he]
    · simp [h0, (cAC x hx c hc).symm]
    · simp only [noAB (t - 1) (by omega) x (Or.inl hx), false_iff]; omega
    · have : ¬ G.Adj d x := fun e => aAD x hx d hd e.symm
      simp only [this, false_iff]; omega
  have ys : ∀ y ∈ B, ∀ t ≤ m + 2, G.Adj (p t) y ↔ t = m + 1 + 1 := by
    intro y hy t ht
    rcases pc t ht with ⟨h0, he⟩ | ⟨h0, h1, he⟩ | ⟨h0, he⟩ <;> rw [he]
    · have : ¬ G.Adj c y := fun e => aBC y hy c hc e.symm
      simp only [this, false_iff]; omega
    · simp only [noAB (t - 1) (by omega) y (Or.inr hy), false_iff]; omega
    · simp [h0, (cBD y hy d hd).symm]
  have pne : ∀ x, (x ∈ A ∨ x ∈ B) → ∀ t ≤ m + 2, p t ≠ x := by
    intro x hx t ht
    rcases pc t ht with ⟨h0, he⟩ | ⟨h0, h1, he⟩ | ⟨h0, he⟩ <;> rw [he]
    · rcases hx with hx | hx
      · exact ne_of_disj dAC hx hc |>.symm
      · exact ne_of_disj dBC hx hc |>.symm
    · exact hne _ (by omega) x (by tauto)
    · rcases hx with hx | hx
      · exact ne_of_disj dAD hx hd |>.symm
      · exact ne_of_disj dBD hx hd |>.symm
  exact hG.2.1 (long_prism hp2' (by omega) (xs a1 s1) (xs a2 s2) (ys b1 s3) (ys b2 s4)
    (fun t ht => ⟨pne a1 (Or.inl s1) t ht, pne b1 (Or.inr s3) t ht, pne a2 (Or.inl s2) t ht,
      pne b2 (Or.inr s4) t ht⟩) s5 s7.symm s8.symm s6 s9 (fun e => s10 e.symm))
end S14R
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F5 G) (A B C D : Set V) (hK : IsMaximalCube G A B C D) (F : Set V)
    (hFc : IsConnectedSet G F)
    (hF : ∀ f ∈ F, (f ∉ A ∧ f ∉ B ∧ f ∉ C ∧ f ∉ D) ∧ MinorShape G A B C D (Attach G A B C D {f})) :
    MinorShape G A B C D (Attach G A B C D F) := by
  classical
  have hsh := S14R.shape_main hG hK _ F rfl hFc hF
  obtain ⟨-, -, -, -, dAB, dAC, dAD, dBC, dBD, dCD, -⟩ := hK.1
  have dj : ∀ {P Q : Set V}, Disjoint P Q → ∀ {z : V}, z ∈ P → z ∈ Q → False :=
    fun h _ h1 h2 => Set.disjoint_left.1 h h1 h2
  refine ⟨hsh, ?_⟩
  rintro x ⟨hxX, hx⟩ y ⟨hyX, hy⟩
  have fx : ∃ f ∈ F, G.Adj f x := hxX.2
  have fy : ∃ f ∈ F, G.Adj f y := hyX.2
  rcases hsh with h | h | h | h
  · have hx' := h hxX
    have hy' := h hyX
    have hxA : x ∈ A := by
      rcases hx with hx | hx
      · exact hx
      · rcases hx' with h' | h'
        · exact (dj dAC h' hx).elim
        · exact (dj dBC h' hx).elim
    have hyB : y ∈ B := by
      rcases hy' with h' | h'
      · rcases hy with hy | hy
        · exact (dj dAB h' hy).elim
        · exact (dj dAD h' hy).elim
      · exact h'
    exact S14R.ab_main hG hK F hFc hF h hxA hyB fx fy
  · have hx' := h hxX
    have hy' := h hyX
    have hxC : x ∈ C := by
      rcases hx with hx | hx
      · rcases hx' with h' | h'
        · exact (dj dAC hx h').elim
        · exact (dj dAD hx h').elim
      · exact hx
    have hyD : y ∈ D := by
      rcases hy' with h' | h'
      · rcases hy with hy | hy
        · exact (dj dBC hy h').elim
        · exact (dj dCD h' hy).elim
      · exact h'
    exact S14R.cd_main hG hK F hFc hF h hxC hyD fx fy
  · exfalso
    rcases h hyX with h' | h' <;> rcases hy with hy | hy
    · exact dj dAB h' hy
    · exact dj dAD h' hy
    · exact dj dBC hy h'
    · exact dj dCD h' hy
  · exfalso
    rcases h hxX with h' | h' <;> rcases hx with hx | hx
    · exact dj dAB hx h'
    · exact dj dBC h' hx
    · exact dj dAD hx h'
    · exact dj dCD hx h'
