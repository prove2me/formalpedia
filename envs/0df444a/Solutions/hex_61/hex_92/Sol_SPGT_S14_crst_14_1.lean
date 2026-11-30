-- Prove2me | solution 1 for SPGT.S14.crst_14_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:42.66934+00:00
-- url     : https://prove2.me/submissions/039570ee-8fdc-408b-99b4-2821fec2b70a

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
open StrongPerfectGraph.Main SPGT SPGT.S14
namespace S14L
variable {V : Type*}
theorem hole5 {G : SimpleGraph V} (hB : IsBerge G) (v0 v1 v2 v3 v4 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e40 : G.Adj v4 v0)
    (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3) (n13 : ¬ G.Adj v1 v3) (n14 : ¬ G.Adj v1 v4)
    (n24 : ¬ G.Adj v2 v4) : False := by
  have d01 : v0 ≠ v1 := e01.ne
  have d02 : v0 ≠ v2 := fun h => n03 (h ▸ e23)
  have d03 : v0 ≠ v3 := fun h => n02 (h ▸ e23.symm)
  have d04 : v0 ≠ v4 := e40.ne.symm
  have d12 : v1 ≠ v2 := e12.ne
  have d13 : v1 ≠ v3 := fun h => n14 (h ▸ e34)
  have d14 : v1 ≠ v4 := fun h => n13 (h ▸ e34.symm)
  have d23 : v2 ≠ v3 := e23.ne
  have d24 : v2 ≠ v4 := fun h => n02 (h ▸ e40.symm)
  have d34 : v3 ≠ v4 := e34.ne
  have n20 : ¬ G.Adj v2 v0 := fun h => n02 h.symm
  have n30 : ¬ G.Adj v3 v0 := fun h => n03 h.symm
  have n31 : ¬ G.Adj v3 v1 := fun h => n13 h.symm
  have n41 : ¬ G.Adj v4 v1 := fun h => n14 h.symm
  have n42 : ¬ G.Adj v4 v2 := fun h => n24 h.symm
  have hH : IsHole G [v0, v1, v2, v3, v4] := by
    refine ⟨by simp, ?_, ?_⟩
    · simp [d01, d02, d03, d04, d12, d13, d14, d23, d24, d34]
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [e01, e12, e23, e34, e40, e01.symm, e12.symm, e23.symm, e34.symm, e40.symm,
          n02, n03, n13, n14, n24, n20, n30, n31, n41, n42]
  have := hB.1 _ hH
  simp at this
  exact absurd this (by decide)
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
section
variable {G : SimpleGraph V} {A B C D : Set V}
theorem mem_attach1 {v x : V} :
    x ∈ Attach G A B C D {v} ↔ (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) ∧ G.Adj v x := by
  simp [Attach]
theorem easyAB (hB : IsBerge G) (hK : IsCube G A B C D) (v : V)
    (hC : ∀ x ∈ C, ¬ G.Adj v x) (hD : ∀ x ∈ D, ¬ G.Adj v x) :
    ∀ a ∈ A, ∀ b ∈ B, G.Adj v a → G.Adj v b → G.Adj a b := by
  intro a ha b hb hva hvb
  by_contra hab
  obtain ⟨c, hc, d, hd, hcd⟩ := adj_CD hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cAC, cBD, aAD, aBC, -⟩ := hK
  exact hole5 hB v a c d b hva (cAC a ha c hc) hcd (cBD b hb d hd).symm hvb.symm
    (hC c hc) (hD d hd) (aAD a ha d hd) hab (fun e => aBC b hb c hc e.symm)
theorem easyCD (hB : IsBerge G) (hK : IsCube G A B C D) (v : V)
    (hA : ∀ x ∈ A, ¬ G.Adj v x) (hB' : ∀ x ∈ B, ¬ G.Adj v x) :
    ∀ c ∈ C, ∀ d ∈ D, G.Adj v c → G.Adj v d → G.Adj c d := by
  intro c hc d hd hvc hvd
  by_contra hcd
  obtain ⟨a, ha, b, hb, hab⟩ := adj_AB hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cAC, cBD, aAD, aBC, -⟩ := hK
  exact hole5 hB v c a b d hvc (cAC a ha c hc).symm hab (cBD b hb d hd) hvd.symm
    (hA a ha) (hB' b hb) (fun e => aBC b hb c hc e.symm) hcd (aAD a ha d hd)
theorem disj6 (hK : IsCube G A B C D) (x : V) :
    (x ∈ A → x ∉ B) ∧ (x ∈ A → x ∉ C) ∧ (x ∈ A → x ∉ D) ∧ (x ∈ B → x ∉ C) ∧
      (x ∈ B → x ∉ D) ∧ (x ∈ C → x ∉ D) := by
  obtain ⟨-, -, -, -, dAB, dAC, dAD, dBC, dBD, dCD, -⟩ := hK
  exact ⟨fun h => Set.disjoint_left.1 dAB h, fun h => Set.disjoint_left.1 dAC h,
    fun h => Set.disjoint_left.1 dAD h, fun h => Set.disjoint_left.1 dBC h,
    fun h => Set.disjoint_left.1 dBD h, fun h => Set.disjoint_left.1 dCD h⟩
theorem minorAB (hB : IsBerge G) (hK : IsCube G A B C D) (v : V)
    (hvC : ∀ x ∈ C, ¬ G.Adj v x) (hvD : ∀ x ∈ D, ¬ G.Adj v x) :
    MinorShape G A B C D (Attach G A B C D {v}) := by
  refine ⟨Or.inl ?_, ?_⟩
  · intro x hx
    rw [mem_attach1] at hx
    rcases hx with ⟨h | h | h | h, hv⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hv (hvC x h)
    · exact absurd hv (hvD x h)
  · rintro x ⟨hx, hxAC⟩ y ⟨hy, hyBD⟩
    rw [mem_attach1] at hx hy
    rcases hxAC with hxA | hxC
    · rcases hyBD with hyB | hyD
      · exact easyAB hB hK v hvC hvD x hxA y hyB hx.2 hy.2
      · exact absurd hy.2 (hvD y hyD)
    · exact absurd hx.2 (hvC x hxC)
theorem minorCD (hB : IsBerge G) (hK : IsCube G A B C D) (v : V)
    (hvA : ∀ x ∈ A, ¬ G.Adj v x) (hvB : ∀ x ∈ B, ¬ G.Adj v x) :
    MinorShape G A B C D (Attach G A B C D {v}) := by
  refine ⟨Or.inr (Or.inl ?_), ?_⟩
  · intro x hx
    rw [mem_attach1] at hx
    rcases hx with ⟨h | h | h | h, hv⟩
    · exact absurd hv (hvA x h)
    · exact absurd hv (hvB x h)
    · exact Or.inl h
    · exact Or.inr h
  · rintro x ⟨hx, hxAC⟩ y ⟨hy, hyBD⟩
    rw [mem_attach1] at hx hy
    rcases hxAC with hxA | hxC
    · exact absurd hx.2 (hvA x hxA)
    · rcases hyBD with hyB | hyD
      · exact absurd hy.2 (hvB y hyB)
      · exact easyCD hB hK v hvA hvB x hxC y hyD hx.2 hy.2
theorem minorAC (v : V) (hvB : ∀ x ∈ B, ¬ G.Adj v x) (hvD : ∀ x ∈ D, ¬ G.Adj v x) :
    MinorShape G A B C D (Attach G A B C D {v}) := by
  refine ⟨Or.inr (Or.inr (Or.inl ?_)), ?_⟩
  · intro x hx
    rw [mem_attach1] at hx
    rcases hx with ⟨h | h | h | h, hv⟩
    · exact Or.inl h
    · exact absurd hv (hvB x h)
    · exact Or.inr h
    · exact absurd hv (hvD x h)
  · rintro x ⟨hx, hxAC⟩ y ⟨hy, hyBD⟩
    rw [mem_attach1] at hy
    rcases hyBD with hyB | hyD
    · exact absurd hy.2 (hvB y hyB)
    · exact absurd hy.2 (hvD y hyD)
theorem minorBD (v : V) (hvA : ∀ x ∈ A, ¬ G.Adj v x) (hvC : ∀ x ∈ C, ¬ G.Adj v x) :
    MinorShape G A B C D (Attach G A B C D {v}) := by
  refine ⟨Or.inr (Or.inr (Or.inr ?_)), ?_⟩
  · intro x hx
    rw [mem_attach1] at hx
    rcases hx with ⟨h | h | h | h, hv⟩
    · exact absurd hv (hvA x h)
    · exact Or.inl h
    · exact absurd hv (hvC x h)
    · exact Or.inr h
  · rintro x ⟨hx, hxAC⟩ y ⟨hy, hyBD⟩
    rw [mem_attach1] at hx
    rcases hxAC with hxA | hxC
    · exact absurd hx.2 (hvA x hxA)
    · exact absurd hx.2 (hvC x hxC)
theorem transfer (hK : IsCube G A B C D) (v : V) (hvA : v ∉ A) (hvB : v ∉ B) (hvC : v ∉ C)
    (hvD : v ∉ D) (h : MinorShape Gᶜ C D B A (Attach Gᶜ C D B A {v})) :
    MajorShape G A B C D (Attach G A B C D {v}) := by
  have hne : ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → v ≠ x := by
    rintro x (h | h | h | h) rfl <;> contradiction
  have hm : ∀ x, (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → ¬ G.Adj v x →
      x ∈ Attach Gᶜ C D B A {v} := by
    intro x hx hn
    rw [mem_attach1]
    exact ⟨by tauto, cadj_of (hne x hx) hn⟩
  have gen : ∀ (S T : Set V), (∀ x, x ∈ S → x ∈ T → False) →
      (∀ x ∈ S, x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) → Attach Gᶜ C D B A {v} ⊆ T →
      S ⊆ Attach G A B C D {v} := by
    intro S T hST hSK hT x hx
    rw [mem_attach1]
    refine ⟨hSK x hx, ?_⟩
    by_contra hn
    exact hST x hx (hT (hm x (hSK x hx) hn))
  obtain ⟨h1, h2⟩ := h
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
    have hx' := hm x hxK (fun h => hxX
      ((mem_attach1 (G := G) (A := A) (B := B) (C := C) (D := D)).2 ⟨hxK, h⟩))
    have hy' := hm y hyK (fun h => hyX
      ((mem_attach1 (G := G) (A := A) (B := B) (C := C) (D := D)).2 ⟨hyK, h⟩))
    have hyCB : y ∈ C ∪ B := by
      rcases hyBC with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hxDA : x ∈ D ∪ A := by
      rcases hxAD with h | h
      · exact Or.inr h
      · exact Or.inl h
    have := h2 y ⟨hy', hyCB⟩ x ⟨hx', hxDA⟩
    exact nadj_of_cadj this hxy.symm
theorem core (hB : IsBerge G) (hK : IsMaximalCube G A B C D) (v : V)
    (hvA : v ∉ A) (hvB : v ∉ B) (hvC : v ∉ C) (hvD : v ∉ D)
    (a0 : V) (ha0 : a0 ∈ A) (hva0 : G.Adj v a0) (e0 : V) (he0 : e0 ∈ D) (hve0 : G.Adj v e0)
    (b2 : V) (hb2 : b2 ∈ B) (hvb2 : ¬ G.Adj v b2) (f0 : V) (hf0 : f0 ∈ D)
    (hvf0 : ¬ G.Adj v f0) : False := by
  obtain ⟨hKc, hmax⟩ := hK
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hKc
  obtain ⟨c2, e1, e2, c1, hs, he1, he2⟩ := sCD.2.2.2 {d | d ∈ D ∧ G.Adj v d}
    (fun d hd => hd.1) ⟨e0, he0, hve0⟩ ⟨f0, hf0, fun h => hvf0 h.2⟩
  obtain ⟨hc2, hc1, he1D, he2D, s1, s2, s3, s4, s5, s6⟩ := hs
  have hve1 : G.Adj v e1 := he1.2
  have hve2 : ¬ G.Adj v e2 := fun h => he2 ⟨he2D, h⟩
  have n_c2e1 : ¬ G.Adj c2 e1 := nadj_of_cadj s1
  have n_e1e2 : ¬ G.Adj e1 e2 := nadj_of_cadj s2
  have a_c2e2 : G.Adj c2 e2 := adj_of_ncadj (ne_of_disj dCD hc2 he2D) s5
  have hvc2 : ¬ G.Adj v c2 := fun h =>
    hole5 hB v c2 e2 b2 e1 h a_c2e2 (cBD b2 hb2 e2 he2D).symm (cBD b2 hb2 e1 he1D) hve1.symm
      hve2 hvb2 (fun e => aBC b2 hb2 c2 hc2 e.symm) n_c2e1 (fun e => n_e1e2 e.symm)
  have hA1B1 : ∀ a ∈ A, ∀ b ∈ B, G.Adj v a → G.Adj v b → G.Adj a b := by
    intro a ha b hb hva hvb
    by_contra hab
    exact hole5 hB v a c2 e2 b hva (cAC a ha c2 hc2) a_c2e2 (cBD b hb e2 he2D).symm hvb.symm
      hvc2 hve2 (aAD a ha e2 he2D) hab (fun e => aBC b hb c2 hc2 e.symm)
  have hA2 : ∃ a ∈ A, ¬ G.Adj v a := by
    by_contra hall
    push Not at hall
    have hB1 : ∀ b ∈ B, ¬ G.Adj v b := by
      intro b hb hvb
      obtain ⟨a1, b1, b2', a2, hs', hb1, hb2'⟩ := sAB.2.2.2 {x | x ∈ B ∧ G.Adj v x}
        (fun x hx => hx.1) ⟨b, hb, hvb⟩ ⟨b2, hb2, fun h => hvb2 h.2⟩
      exact hs'.2.2.2.2.2.2.2.2.2
        (hA1B1 a2 hs'.2.1 b1 hs'.2.2.1 (hall a2 hs'.2.1) hb1.2).symm
    have hvc2' : v ≠ c2 := fun e => hvC (e ▸ hc2)
    have S1 : IsSquare Gᶜ (insert v C) D v e2 e1 c2 :=
      ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ hc2, he2D, he1D,
        cadj_of (fun h => hvD (h ▸ he2D)) hve2, cadj_of s2.ne.symm (fun e => n_e1e2 e.symm),
        cadj_of (ne_of_disj dCD hc2 he1D).symm (fun e => n_c2e1 e.symm),
        cadj_of hvc2'.symm (fun e => hvc2 e.symm), ncadj_of_adj hve1,
        ncadj_of_adj a_c2e2.symm⟩
    have S2 : IsSquare Gᶜ (insert v C) D c2 e1 e2 v :=
      ⟨Set.mem_insert_of_mem _ hc2, Set.mem_insert _ _, he1D, he2D, s1, s2,
        cadj_of (show v ≠ e2 from fun h => hvD (h ▸ he2D)).symm (fun e => hve2 e.symm),
        cadj_of hvc2' hvc2, s5, ncadj_of_adj hve1.symm⟩
    have hnew : IsCube G A B (insert v C) D := by
      refine ⟨nA, nB, Set.insert_nonempty _ _, nD, dAB,
        Set.disjoint_insert_right.2 ⟨hvA, dAC⟩, dAD, Set.disjoint_insert_right.2 ⟨hvB, dBC⟩,
        dBD, Set.disjoint_insert_left.2 ⟨hvD, dCD⟩, ?_, cBD, aAD, ?_, sAB, ?_⟩
      · intro a ha x hx
        rcases hx with rfl | hx
        · exact (hall a ha).symm
        · exact cAC a ha x hx
      · intro b hb x hx
        rcases hx with rfl | hx
        · exact fun h => hB1 b hb h.symm
        · exact aBC b hb x hx
      · refine ⟨⟨v, Set.mem_insert _ _, c2, Set.mem_insert_of_mem _ hc2, hvc2'⟩, sCD.2.1, ?_, ?_⟩
        · intro Y hY hne hc
          by_cases h1 : (Y ∩ C).Nonempty
          · by_cases h2 : (C \ Y).Nonempty
            · obtain ⟨a1, b1, b2', a2, hs', ha1, ha2⟩ := sCD.2.2.1 (Y ∩ C)
                Set.inter_subset_right h1
                (by obtain ⟨z, hz, hz'⟩ := h2; exact ⟨z, hz, fun h => hz' h.1⟩)
              exact ⟨a1, b1, b2', a2, square_mono (Set.subset_insert _ _) subset_rfl hs', ha1.1,
                fun h => ha2 ⟨h, hs'.2.1⟩⟩
            · have hCY : C ⊆ Y := fun z hz => by
                by_contra h; exact h2 ⟨z, hz, h⟩
              have hvY : v ∉ Y := by
                obtain ⟨z, hz, hzY⟩ := hc
                rcases hz with rfl | hz
                · exact hzY
                · exact absurd (hCY hz) hzY
              exact ⟨c2, e1, e2, v, S2, hCY hc2, hvY⟩
          · obtain ⟨y, hy⟩ := hne
            have hvY : v ∈ Y := by
              rcases hY hy with h | hyC
              · exact h ▸ hy
              · exact absurd ⟨y, hy, hyC⟩ h1
            have hc2Y : c2 ∉ Y := fun h => h1 ⟨c2, h, hc2⟩
            exact ⟨v, e2, e1, c2, S1, hvY, hc2Y⟩
        · intro Y hY hne hc
          obtain ⟨a1, b1, b2', a2, hs', hb1, hb2'⟩ := sCD.2.2.2 Y hY hne hc
          exact ⟨a1, b1, b2', a2, square_mono (Set.subset_insert _ _) subset_rfl hs', hb1, hb2'⟩
    obtain ⟨-, -, e, -⟩ := hmax A B (insert v C) D hnew subset_rfl subset_rfl
      (Set.subset_insert _ _) subset_rfl
    exact hvC (e ▸ Set.mem_insert v C)
  obtain ⟨a', ha', hva'⟩ := hA2
  obtain ⟨a1, b1, b', a2, hs', ha1, ha2⟩ := sAB.2.2.1 {x | x ∈ A ∧ G.Adj v x}
    (fun x hx => hx.1) ⟨a0, ha0, hva0⟩ ⟨a', ha', fun h => hva' h.2⟩
  obtain ⟨-, ha2A, -, hb'B, t1, t2, t3, t4, t5, t6⟩ := hs'
  have hva2 : ¬ G.Adj v a2 := fun h => ha2 ⟨ha2A, h⟩
  have hvb' : ¬ G.Adj v b' := fun h => t5 (hA1B1 a1 ha1.1 b' hb'B ha1.2 h)
  exact hole5 hB v a1 a2 b' e1 ha1.2 t4.symm t3.symm (cBD b' hb'B e1 he1D) hve1.symm hva2 hvb'
    t5 (aAD a1 ha1.1 e1 he1D) (aAD a2 ha2A e1 he1D)
theorem c2 (hB : IsBerge G) (hK : IsMaximalCube G A B C D) (v : V)
    (hv : v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) :
    MinorShape G A B C D (Attach G A B C D {v}) ∨
      MajorShape G A B C D (Attach G A B C D {v}) := by
  obtain ⟨hvA, hvB, hvC, hvD⟩ := hv
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hmin, hmaj⟩ := hcon
  have hBc := berge_compl hB
  have hKc := cube_compl hK.1
  have nc : ∀ x, G.Adj v x → ¬ Gᶜ.Adj v x := fun x h => ncadj_of_adj h
  have p1 : (∃ x ∈ C, G.Adj v x) ∨ (∃ x ∈ D, G.Adj v x) := by
    by_contra h; push Not at h; exact hmin (minorAB hB hK.1 v h.1 h.2)
  have p2 : (∃ x ∈ A, G.Adj v x) ∨ (∃ x ∈ B, G.Adj v x) := by
    by_contra h; push Not at h; exact hmin (minorCD hB hK.1 v h.1 h.2)
  have p3 : (∃ x ∈ B, G.Adj v x) ∨ (∃ x ∈ D, G.Adj v x) := by
    by_contra h; push Not at h; exact hmin (minorAC v h.1 h.2)
  have p4 : (∃ x ∈ A, G.Adj v x) ∨ (∃ x ∈ C, G.Adj v x) := by
    by_contra h; push Not at h; exact hmin (minorBD v h.1 h.2)
  have q1 : (∃ x ∈ A, ¬ G.Adj v x) ∨ (∃ x ∈ B, ¬ G.Adj v x) := by
    by_contra h; push Not at h
    exact hmaj (transfer hK.1 v hvA hvB hvC hvD
      (minorAB hBc hKc v (fun x hx => nc x (h.2 x hx)) (fun x hx => nc x (h.1 x hx))))
  have q2 : (∃ x ∈ C, ¬ G.Adj v x) ∨ (∃ x ∈ D, ¬ G.Adj v x) := by
    by_contra h; push Not at h
    exact hmaj (transfer hK.1 v hvA hvB hvC hvD
      (minorCD hBc hKc v (fun x hx => nc x (h.1 x hx)) (fun x hx => nc x (h.2 x hx))))
  have q3 : (∃ x ∈ D, ¬ G.Adj v x) ∨ (∃ x ∈ A, ¬ G.Adj v x) := by
    by_contra h; push Not at h
    exact hmaj (transfer hK.1 v hvA hvB hvC hvD
      (minorAC v (fun x hx => nc x (h.1 x hx)) (fun x hx => nc x (h.2 x hx))))
  have q4 : (∃ x ∈ C, ¬ G.Adj v x) ∨ (∃ x ∈ B, ¬ G.Adj v x) := by
    by_contra h; push Not at h
    exact hmaj (transfer hK.1 v hvA hvB hvC hvD
      (minorBD v (fun x hx => nc x (h.1 x hx)) (fun x hx => nc x (h.2 x hx))))
  have P : ((∃ x ∈ A, G.Adj v x) ∧ (∃ x ∈ D, G.Adj v x)) ∨
      ((∃ x ∈ B, G.Adj v x) ∧ (∃ x ∈ C, G.Adj v x)) := by
    rcases p2 with h | h
    · rcases p1 with h' | h'
      · rcases p3 with h'' | h''
        · exact Or.inr ⟨h'', h'⟩
        · exact Or.inl ⟨h, h''⟩
      · exact Or.inl ⟨h, h'⟩
    · rcases p4 with h' | h'
      · rcases p1 with h'' | h''
        · exact Or.inr ⟨h, h''⟩
        · exact Or.inl ⟨h', h''⟩
      · exact Or.inr ⟨h, h'⟩
  have Q : ((∃ x ∈ A, ¬ G.Adj v x) ∧ (∃ x ∈ C, ¬ G.Adj v x)) ∨
      ((∃ x ∈ B, ¬ G.Adj v x) ∧ (∃ x ∈ D, ¬ G.Adj v x)) := by
    rcases q1 with h | h
    · rcases q2 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · rcases q4 with h'' | h''
        · exact Or.inl ⟨h, h''⟩
        · exact Or.inr ⟨h'', h'⟩
    · rcases q3 with h' | h'
      · exact Or.inr ⟨h, h'⟩
      · rcases q2 with h'' | h''
        · exact Or.inl ⟨h', h''⟩
        · exact Or.inr ⟨h, h''⟩
  have cn : ∀ x, v ≠ x → ¬ G.Adj v x → Gᶜ.Adj v x := fun x hne h => cadj_of hne h
  rcases P with ⟨⟨a, ha, hva⟩, ⟨d, hd, hvd⟩⟩ | ⟨⟨b, hb, hvb⟩, ⟨c, hc, hvc⟩⟩ <;>
    rcases Q with ⟨⟨a', ha', hva'⟩, ⟨c', hc', hvc'⟩⟩ | ⟨⟨b', hb', hvb'⟩, ⟨d', hd', hvd'⟩⟩
  · exact core hBc (maxcube_compl hK) v hvC hvD hvB hvA c' hc'
      (cn c' (fun e => hvC (e ▸ hc')) hvc') a' ha' (cn a' (fun e => hvA (e ▸ ha')) hva')
      d hd (nc d hvd) a ha (nc a hva)
  · exact core hB hK v hvA hvB hvC hvD a ha hva d hd hvd b' hb' hvb' d' hd' hvd'
  · exact core hB (maxcube_swap hK) v hvB hvA hvD hvC b hb hvb c hc hvc a' ha' hva' c' hc' hvc'
  · exact core hBc (maxcube_compl (maxcube_swap hK)) v hvD hvC hvA hvB d' hd'
      (cn d' (fun e => hvD (e ▸ hd')) hvd') b' hb' (cn b' (fun e => hvB (e ▸ hb')) hvb')
      c hc (nc c hvc) b hb (nc b hvb)
end
end S14L
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (A B C D : Set V) (hK : IsMaximalCube G A B C D) (v : V)
    (hv : v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) :
    MinorShape G A B C D (Attach G A B C D {v}) ∨ MajorShape G A B C D (Attach G A B C D {v}) :=
  S14L.c2 hG hK v hv
