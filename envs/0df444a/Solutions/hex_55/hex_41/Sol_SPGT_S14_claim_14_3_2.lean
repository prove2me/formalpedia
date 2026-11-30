-- Prove2me | solution 1 for SPGT.S14.claim_14_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:28:28.645383+00:00
-- url     : https://prove2.me/submissions/f46b73a5-2fe8-4540-8101-3ee690aaea4c

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_c3.hex_21.Def_SPGT_S14_Cube
import Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Theorems.hex_61.hex_92.Thm_SPGT_S14_crst_14_1
import Theorems.hex_9d.hex_f8.Thm_SPGT_S14_crst_14_2
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Theorems.hex_98.hex_ae.Thm_SPGT_S14_crst_13_6_long
import Theorems.hex_06.hex_18.Thm_SPGT_Tools_lemma_2_6
import Theorems.hex_9a.hex_d5.Thm_SPGT_Tools_lemma_4_5
open StrongPerfectGraph.Main SPGT SPGT.S14
namespace S14Q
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
theorem cadj_out {v x : V} (hv : ¬ (v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ D))
    (hx : x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) (h : ¬ G.Adj v x) : Gᶜ.Adj v x :=
  cadj_of (fun e => hv (e ▸ hx)) h
theorem attach_rset (hG : F5 G) (hK : IsMaximalCube G A B C D) {f : V}
    (hf : f ∈ Fs G A B C D) :
    MinorShape G A B C D (Attach G A B C D (RSet G (Fs G A B C D) f)) :=
  crst_14_2 G hG A B C D hK _ (rset_conn hf) (fun g hg => (rset_sub hg : g ∈ Fs G A B C D))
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
end main
theorem side_conn {H : SimpleGraph V} {P Q : Set V} (hs : IsSquareConnected H P Q) {q0 : V}
    (hq0 : q0 ∈ Q) : Q ⊆ RSet H Q q0 := by
  have hc := rset_comp (G := H) hq0
  intro b hb
  by_contra hnb
  obtain ⟨a1, b1, b2, a2, hsq, hb1, hb2⟩ := hs.2.2.2 (Q ∩ RSet H Q q0) Set.inter_subset_left
    ⟨q0, hq0, self_mem_rset hq0⟩ ⟨b, hb, fun h => hnb h.2⟩
  exact hb2 ⟨hsq.2.2.2.1, comp_adj hc hb1.2 hsq.2.2.2.1 hsq.2.2.2.2.2.1⟩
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
theorem getD_zero {p : List V} {u d : V} (h : p.head? = some u) : p.getD 0 d = u := by
  rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, h]; rfl
theorem getD_last {p : List V} {v d : V} (h : p.getLast? = some v) :
    p.getD (p.length - 1) d = v := by
  rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, h]; rfl
theorem getD_mem {p : List V} {t : ℕ} (d : V) (ht : t < p.length) : p.getD t d ∈ p := by
  rw [SPGT.RR.getD_eq_getElem' d ht]; exact List.getElem_mem _
theorem ip4 {H : SimpleGraph V} {x0 x1 x2 x3 : V} (e01 : H.Adj x0 x1) (e12 : H.Adj x1 x2)
    (e23 : H.Adj x2 x3) (n02 : ¬ H.Adj x0 x2) (n03 : ¬ H.Adj x0 x3) (n13 : ¬ H.Adj x1 x3) :
    IsInducedPath H [x0, x1, x2, x3] := by
  have d01 : x0 ≠ x1 := e01.ne
  have d02 : x0 ≠ x2 := fun h => n03 (h ▸ e23)
  have d03 : x0 ≠ x3 := fun h => n02 (h ▸ e23.symm)
  have d12 : x1 ≠ x2 := e12.ne
  have d13 : x1 ≠ x3 := fun h => n03 (h ▸ e01)
  have d23 : x2 ≠ x3 := e23.ne
  have n20 : ¬ H.Adj x2 x0 := fun h => n02 h.symm
  have n30 : ¬ H.Adj x3 x0 := fun h => n03 h.symm
  have n31 : ¬ H.Adj x3 x1 := fun h => n13 h.symm
  refine ⟨by simp, by simp [d01, d02, d03, d12, d13, d23], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [e01, e12, e23, e01.symm, e12.symm, e23.symm, n02, n03, n13, n20, n30, n31]
theorem bip_conn {H : SimpleGraph V} {P Q : Set V} (hP : P.Nonempty) (hQ : Q.Nonempty)
    (h : ∀ p ∈ P, ∀ q ∈ Q, H.Adj p q) : IsConnectedSet H (P ∪ Q) := by
  obtain ⟨p0, hp0⟩ := hP
  obtain ⟨q0, hq0⟩ := hQ
  have hp0S : p0 ∈ P ∪ Q := Or.inl hp0
  have key : ∀ x (hx : x ∈ P ∪ Q), (H.induce (P ∪ Q)).Reachable ⟨p0, hp0S⟩ ⟨x, hx⟩ := by
    intro x hx
    rcases hx with hxP | hxQ
    · exact (reach_of_adj (G := H) hp0S (Or.inr hq0) (h p0 hp0 q0 hq0)).trans
        (reach_of_adj (G := H) (Or.inr hq0) (Or.inl hxP) (h x hxP q0 hq0).symm)
    · exact reach_of_adj (G := H) hp0S (Or.inr hxQ) (h p0 hp0 x hxQ)
  intro u hu v hv
  exact (key u hu).symm.trans (key v hv)
section claim2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B C D : Set V}
def attC (G : SimpleGraph V) (A B C D : Set V) (f : V) : Prop :=
  ∃ g ∈ RSet G (Fs G A B C D) f, ∃ c ∈ C, G.Adj g c
def Lset (G : SimpleGraph V) (A B C D : Set V) : Set V :=
  C ∪ {f | f ∈ Fs G A B C D ∧ attC G A B C D f}
def Mset (G : SimpleGraph V) (A B C D : Set V) : Set V :=
  B ∪ {f | f ∈ Fs G A B C D ∧ ¬ attC G A B C D f}
theorem attC_closed {f g : V} (hf : f ∈ Fs G A B C D) (hg : g ∈ RSet G (Fs G A B C D) f) :
    attC G A B C D g ↔ attC G A B C D f := by
  simp only [attC, rset_same hf hg]
theorem L_attach (hG : F5 G) (hK : IsMaximalCube G A B C D) {f : V} (hf : f ∈ Fs G A B C D)
    (ha : attC G A B C D f) :
    Attach G A B C D (RSet G (Fs G A B C D) f) ⊆ C ∪ D ∨
      Attach G A B C D (RSet G (Fs G A B C D) f) ⊆ A ∪ C := by
  obtain ⟨g, hg, c, hc, hgc⟩ := ha
  have hcA : c ∈ Attach G A B C D (RSet G (Fs G A B C D) f) :=
    ⟨Or.inr (Or.inr (Or.inl hc)), g, hg, hgc⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := disj6 hK.1 c
  rcases (attach_rset hG hK hf).1 with h | h | h | h
  · rcases h hcA with h' | h'
    · exact absurd hc (e2 h')
    · exact absurd hc (e4 h')
  · exact Or.inl h
  · exact Or.inr h
  · rcases h hcA with h' | h'
    · exact absurd hc (e4 h')
    · exact absurd h' (e6 hc)
theorem L_noB (hG : F5 G) (hK : IsMaximalCube G A B C D) {x : V} (hx : x ∈ Lset G A B C D)
    {b : V} (hb : b ∈ B) : ¬ G.Adj x b := by
  intro h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := disj6 hK.1 b
  rcases hx with hxC | ⟨hxF, hxa⟩
  · exact hK.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b hb x hxC h.symm
  · have hm : b ∈ Attach G A B C D (RSet G (Fs G A B C D) x) :=
      ⟨Or.inr (Or.inl hb), x, self_mem_rset hxF, h⟩
    rcases L_attach hG hK hxF hxa with h' | h' <;> rcases h' hm with h'' | h''
    · exact e4 hb h''
    · exact e5 hb h''
    · exact (disj6 hK.1 b).1 h'' hb
    · exact e4 hb h''
theorem L_notK {x : V} (hx : x ∈ Lset G A B C D) (hK : IsCube G A B C D) :
    x ∉ A ∧ x ∉ B ∧ x ∉ D := by
  rcases hx with hxC | ⟨hxF, -⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := disj6 hK x
    exact ⟨fun h => e2 h hxC, fun h => e4 h hxC, e6 hxC⟩
  · have := notK_of_Fs hxF
    tauto
theorem C_nonnbr (hK : IsCube G A B C D) {c : V} (hc : c ∈ C) : ∃ d ∈ D, ¬ G.Adj c d := by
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
  exact ⟨d1, hsq.2.2.1, nadj_of_cadj hsq.2.2.2.2.1⟩
theorem L_notcompl (hK : IsCube G A B C D) {x : V} (hx : x ∈ Lset G A B C D) :
    ¬ (∀ z ∈ A ∪ D, G.Adj x z) := by
  intro h
  rcases hx with hxC | ⟨hxF, -⟩
  · obtain ⟨d, hd, hn⟩ := C_nonnbr hK hxC
    exact hn (h d (Or.inr hd))
  · obtain ⟨⟨a, ha⟩, -, -, ⟨d, hd⟩⟩ := And.intro hK.1 (And.intro hK.2.1 (And.intro hK.2.2.1 hK.2.2.2.1))
    have haX : a ∈ Attach G A B C D {x} := ⟨Or.inl ha, x, rfl, h a (Or.inl ha)⟩
    have hdX : d ∈ Attach G A B C D {x} := ⟨Or.inr (Or.inr (Or.inr hd)), x, rfl, h d (Or.inr hd)⟩
    obtain ⟨ea1, ea2, ea3, -, -, -⟩ := disj6 hK a
    obtain ⟨-, -, ed3, -, ed5, ed6⟩ := disj6 hK d
    rcases hxF.2.1 with h' | h' | h' | h'
    · rcases h' hdX with h'' | h''
      · exact ed3 h'' hd
      · exact ed5 h'' hd
    · rcases h' haX with h'' | h''
      · exact ea2 ha h''
      · exact ea3 ha h''
    · rcases h' hdX with h'' | h''
      · exact ed3 h'' hd
      · exact ed6 h'' hd
    · rcases h' haX with h'' | h''
      · exact ea1 ha h''
      · exact ea3 ha h''
theorem noOdd_compl (hB : IsBerge G) : SPGT.RR.NoOdd Gᶜ := fun L hL => hB.2 L hL
theorem apexCase (hG : F5 G) (hK : IsMaximalCube G A B C D) {Y1 : Set V}
    (hY1 : IsComponentOf Gᶜ (Ys G A B C D) Y1) (hc : ∀ y ∈ Y1, ∀ x ∈ A ∪ D, G.Adj y x)
    {q : ℕ → V} {k : ℕ} (hq : SPGT.RR.IP Gᶜ q k) (hk : Odd k) {u v : V} (hq0 : q 0 = u)
    (hqk : q k = v) (hint : ∀ t, 0 < t → t < k → q t ∈ Y1) (hu : u ∈ Lset G A B C D)
    (hv : v ∈ Lset G A B C D) (huv : G.Adj u v) (huD : ∀ d ∈ D, G.Adj u d) : False := by
  have hK1 := hK.1
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  have huC : u ∉ C := fun h => by
    obtain ⟨d, hd, hn⟩ := C_nonnbr hK1 h
    exact hn (huD d hd)
  have hvL := hv
  rcases hu with hu' | ⟨huF, huatt⟩
  · exact huC hu'
  have hminu := huF.2
  obtain ⟨d0, hd0⟩ := nD
  have huCn : ∀ c ∈ C, ¬ G.Adj u c := by
    intro c hc' h
    obtain ⟨d, hd, hn⟩ := C_nonnbr hK1 hc'
    exact hn (hminu.2 c ⟨⟨Or.inr (Or.inr (Or.inl hc')), u, rfl, h⟩, Or.inr hc'⟩ d
      ⟨⟨Or.inr (Or.inr (Or.inr hd)), u, rfl, huD d hd⟩, Or.inr hd⟩)
  have hvF : v ∈ Fs G A B C D := by
    rcases hv with hv' | ⟨hvF, -⟩
    · exact absurd huv (huCn v hv')
    · exact hvF
  have hvR : v ∈ RSet G (Fs G A B C D) u := mem_rset_of_adj huF hvF huv
  have hatt : Attach G A B C D (RSet G (Fs G A B C D) u) ⊆ C ∪ D := by
    rcases L_attach hG hK huF huatt with h | h
    · exact h
    · exfalso
      have := h ⟨Or.inr (Or.inr (Or.inr hd0)), u, self_mem_rset huF, huD d0 hd0⟩
      obtain ⟨-, -, e3, -, -, e6⟩ := disj6 hK1 d0
      rcases this with h' | h'
      · exact e3 h' hd0
      · exact e6 h' hd0
  have noA : ∀ w ∈ RSet G (Fs G A B C D) u, ∀ a ∈ A, ¬ G.Adj w a := by
    intro w hw a ha h
    have := hatt ⟨Or.inl ha, w, hw, h⟩
    obtain ⟨-, e2, e3, -, -, -⟩ := disj6 hK1 a
    rcases this with h' | h'
    · exact e2 ha h'
    · exact e3 ha h'
  obtain ⟨a, ha⟩ := nA
  have hk2 : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · exfalso
      rcases hk with ⟨m, hm⟩
      have hk1 : k = 1 := by omega
      have := (hq.adj 0 k (by omega) le_rfl).2 (Or.inl (by omega))
      rw [hq0, hqk] at this
      exact nadj_of_cadj this huv
    · exact h
  have hanu : a ≠ u := fun e => notK_of_Fs huF (Or.inl (e ▸ ha))
  have hanv : a ≠ v := fun e => notK_of_Fs hvF (Or.inl (e ▸ ha))
  have hev := SPGT.RR.apex_even (noOdd_compl hG.1.1) hq hk2 a
    (fun t ht e => by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0; exact hanu (e.trans hq0)
      · rcases Nat.lt_or_ge t k with h1 | h1
        · exact notK_of_Ys (hY1.2.1 (hint t h0 h1)) (Or.inl (e ▸ ha))
        · have : t = k := by omega
          subst this; exact hanv (e.trans hqk))
    (by rw [hq0]; exact cadj_of hanu (fun h => noA u (self_mem_rset huF) a ha h.symm))
    (by rw [hqk]; exact cadj_of hanv (fun h => noA v hvR a ha h.symm))
    (fun t h0 h1 => ncadj_of_adj (hc _ (hint t h0 h1) a (Or.inl ha)).symm)
  exact (Nat.not_even_iff_odd.2 hk) hev
theorem rangeMap_head (r : ℕ → V) (ℓ : ℕ) : ((List.range (ℓ + 1)).map r).head? = some (r 0) := by
  rw [List.head?_eq_getElem?]; simp
theorem rangeMap_last (r : ℕ → V) (ℓ : ℕ) :
    ((List.range (ℓ + 1)).map r).getLast? = some (r ℓ) := by
  rw [List.getLast?_eq_getElem?]; simp
theorem DL_bal (hG : F5 G) (hK : IsMaximalCube G A B C D) :
    IsBalanced G (Lset G A B C D) D := by
  have hK1 := hK.1
  obtain ⟨nA, ⟨b, hb⟩, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  exact SPGT.Tools.lemma_2_6 G hG.1.1 (Lset G A B C D) D
    (Set.disjoint_left.2 (fun x hx hxD => (L_notK hx hK1).2.2 hxD)) b
    (fun h => (L_notK h hK1).2.1 hb) (fun h => Set.disjoint_left.1 dBD hb h)
    (fun x hx => cBD b hb x hx) (fun x hx h => L_noB hG hK hx hb h.symm)
theorem antiBal (hG : F5 G) (hK : IsMaximalCube G A B C D) {Y1 : Set V}
    (hY1 : IsComponentOf Gᶜ (Ys G A B C D) Y1) (hc : ∀ y ∈ Y1, ∀ x ∈ A ∪ D, G.Adj y x)
    (p : List V) (u v : V) (hp : IsInducedPath Gᶜ p) (hodd : Odd (p.length - 1))
    (hh : p.head? = some u) (hl : p.getLast? = some v) (hu : u ∈ Lset G A B C D)
    (hv : v ∈ Lset G A B C D) (huv : G.Adj u v)
    (hw : ∀ w ∈ p, w ≠ u → w ≠ v → w ∈ Y1) : False := by
  classical
  have hK1 := hK.1
  obtain ⟨nA, nB, nC, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB, sCD⟩ := hK.1
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp.1
  set k := p.length - 1 with hkdef
  have hq : SPGT.RR.IP Gᶜ (fun t => p.getD t u) k := SPGT.RR.IP_of_isInducedPath hp u
  set q : ℕ → V := fun t => p.getD t u with hqdef
  have hq0 : q 0 = u := getD_zero hh
  have hqk : q k = v := getD_last hl
  have hint : ∀ t, 0 < t → t < k → q t ∈ Y1 := by
    intro t ht0 htk
    refine hw _ (getD_mem u (by omega)) ?_ ?_
    · intro e
      rw [← hq0] at e
      have := hq.inj t 0 (by omega) (by omega) e
      omega
    · intro e
      rw [← hqk] at e
      have := hq.inj t k (by omega) le_rfl e
      omega
  have hk3 : 3 ≤ k := by
    rcases hodd with ⟨m, hm⟩
    rcases Nat.lt_or_ge k 3 with h | h
    · exfalso
      have hk1 : k = 1 := by omega
      have := (hq.adj 0 k (by omega) le_rfl).2 (Or.inl (by omega))
      rw [hq0, hqk] at this
      exact nadj_of_cadj this huv
    · exact h
  by_cases hcase : (∃ d ∈ D, ¬ G.Adj u d) ∧ (∃ d ∈ D, ¬ G.Adj v d)
  · obtain ⟨⟨d1, hd1, hud1⟩, ⟨d2, hd2, hvd2⟩⟩ := hcase
    set T : Finset V := Finset.univ.filter (fun x => x = u ∨ x = v ∨ x ∈ D) with hT
    have memT : ∀ x, x ∈ T ↔ (x = u ∨ x = v ∨ x ∈ D) := by intro x; simp [hT]
    have huD : u ∉ D := (L_notK hu hK1).2.2
    have hvD : v ∉ D := (L_notK hv hK1).2.2
    have hreach : (SPGT.RR.Hgraph Gᶜ T).Reachable u v := by
      have h1 : (SPGT.RR.Hgraph Gᶜ T).Adj u d1 :=
        ⟨cadj_of (fun e => huD (by rw [e]; exact hd1)) hud1, (memT u).2 (Or.inl rfl),
          (memT d1).2 (Or.inr (Or.inr hd1))⟩
      have h3 : (SPGT.RR.Hgraph Gᶜ T).Adj d2 v :=
        ⟨(cadj_of (fun e => hvD (by rw [e]; exact hd2)) hvd2).symm, (memT d2).2 (Or.inr (Or.inr hd2)),
          (memT v).2 (Or.inr (Or.inl rfl))⟩
      obtain ⟨hx1, hx2, hr⟩ := side_conn sCD hd1 hd2
      have h2 := hgraph_of_induce (T := T) (fun x hx => (memT x).2 (Or.inr (Or.inr hx))) hx1 hx2 hr
      exact h1.reachable.trans (h2.trans h3.reachable)
    obtain ⟨ℓ, r, hr, hr0, hrl, hrT⟩ := SPGT.RR.exists_induced_path Gᶜ T
      ((memT u).2 (Or.inl rfl)) ((memT v).2 (Or.inr (Or.inl rfl))) hreach
    have huv' : u ≠ v := huv.ne
    have hℓ2 : 2 ≤ ℓ := by
      rcases Nat.lt_or_ge ℓ 2 with h | h
      · exfalso
        rcases Nat.eq_zero_or_pos ℓ with h0 | h0
        · subst h0; exact huv' (hr0.symm.trans hrl)
        · have hl1 : ℓ = 1 := by omega
          have := (hr.adj 0 ℓ (by omega) le_rfl).2 (Or.inl (by omega))
          rw [hr0, hrl] at this
          exact nadj_of_cadj this huv
      · exact h
    have hrint : ∀ t, 0 < t → t < ℓ → r t ∈ D := by
      intro t h0 hlt
      rcases (memT _).1 (hrT t hlt.le) with e | e | e
      · rw [← hr0] at e
        have := hr.inj t 0 (by omega) (by omega) e
        omega
      · rw [← hrl] at e
        have := hr.inj t ℓ (by omega) le_rfl e
        omega
      · exact e
    have hr' : SPGT.RR.IP Gᶜ (fun t => r (1 + (ℓ - 1 - 1 - t))) (ℓ - 1 - 1) :=
      (hr.sub 1 (ℓ - 1) (by omega) (by omega)).rev
    have hhole := SPGT.RR.hole_of_append hq hr'
      (fun i j hi hj e => by
        have hrD : r (1 + (ℓ - 1 - 1 - j)) ∈ D := hrint _ (by omega) (by omega)
        rw [← e] at hrD
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; rw [hq0] at hrD; exact huD hrD
        · rcases Nat.lt_or_ge i k with h1 | h1
          · exact notK_of_Ys (hY1.2.1 (hint i h0 h1)) (Or.inr (Or.inr (Or.inr hrD)))
          · have : i = k := by omega
            subst this; rw [hqk] at hrD; exact hvD hrD)
      (fun i j hi hj => by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0
          rw [hq0, ← hr0, hr.adj 0 _ (by omega) (by omega)]
          constructor
          · intro h; right; exact ⟨rfl, by omega⟩
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · omega
            · left; omega
        · rcases Nat.lt_or_ge i k with h1 | h1
          · have hy := hint i h0 h1
            have hd := hrint (1 + (ℓ - 1 - 1 - j)) (by omega) (by omega)
            constructor
            · intro h; exact absurd h (ncadj_of_adj (hc _ hy _ (Or.inr hd)))
            · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> omega
          · have hik : i = k := by omega
            subst hik
            rw [hqk, ← hrl, hr.adj ℓ _ le_rfl (by omega)]
            constructor
            · intro h; left; exact ⟨rfl, by omega⟩
            · rintro (⟨-, h⟩ | ⟨h, -⟩)
              · right; omega
              · omega)
      (by omega)
    have hev := hhole.even (noOdd_compl hG.1.1)
    have hℓodd : Odd ℓ := by
      rcases hodd with ⟨m, hm⟩
      rcases hev with ⟨m', hm'⟩
      exact ⟨m' - m - 1, by omega⟩
    refine (DL_bal hG hK).2 ((List.range (ℓ + 1)).map r) u v
      (SPGT.RR.isInducedPath_of_IP hr) (by simpa using hℓodd)
      (by rw [rangeMap_head, hr0]) (by rw [rangeMap_last, hrl]) hu hv huv ?_
    intro w hw' hwu hwv
    rw [List.mem_map] at hw'
    obtain ⟨t, ht, rfl⟩ := hw'
    rw [List.mem_range] at ht
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; exact absurd hr0 hwu
    · rcases Nat.lt_or_ge t ℓ with h1 | h1
      · exact hrint t h0 h1
      · have : t = ℓ := by omega
        subst this; exact absurd hrl hwv
  · by_cases hu' : ∃ d ∈ D, ¬ G.Adj u d
    · have hvD : ∀ d ∈ D, G.Adj v d := by
        by_contra h
        push Not at h
        exact hcase ⟨hu', h⟩
      exact apexCase hG hK hY1 hc hq.rev hodd (by simpa using hqk)
        (by simp only [Nat.sub_self]; exact hq0)
        (fun t h0 h1 => hint (k - t) (by omega) (by omega)) hv hu huv.symm hvD
    · push Not at hu'
      exact apexCase hG hK hY1 hc hq hodd hq0 hqk hint hu hv huv hu'
theorem nodup_idx {p : List V} (hnd : p.Nodup) {i j : ℕ} {x : V} (hi : p[i]? = some x)
    (hj : p[j]? = some x) : i = j := by
  rw [List.getElem?_eq_some_iff] at hi hj
  obtain ⟨hi1, hi2⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  exact (hnd.getElem_inj_iff).mp (hi2.trans hj2.symm)
theorem pathBal (hG : F5 G) (hK : IsMaximalCube G A B C D) {Y1 : Set V}
    (hY1 : IsComponentOf Gᶜ (Ys G A B C D) Y1) (hc : ∀ y ∈ Y1, ∀ x ∈ A ∪ D, G.Adj y x)
    (p : List V) (u v : V) (hp : IsInducedPath G p) (hodd : Odd (p.length - 1))
    (hh : p.head? = some u) (hl : p.getLast? = some v) (hu : u ∈ Y1) (hv : v ∈ Y1)
    (huv : ¬ G.Adj u v) (hw : ∀ w ∈ p, w ≠ u → w ≠ v → w ∈ Lset G A B C D) : False := by
  classical
  have hK1 := hK.1
  obtain ⟨⟨a0, ha0⟩, nB, nC, ⟨d0, hd0⟩, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC, sAB,
    sCD⟩ := hK.1
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp.1
  set k := p.length - 1 with hkdef
  have hq : SPGT.RR.IP G (fun t => p.getD t u) k := SPGT.RR.IP_of_isInducedPath hp u
  set q : ℕ → V := fun t => p.getD t u with hqdef
  have hq0 : q 0 = u := getD_zero hh
  have hqk : q k = v := getD_last hl
  have hint : ∀ t, 0 < t → t < k → q t ∈ Lset G A B C D := by
    intro t ht0 htk
    refine hw _ (getD_mem u (by omega)) ?_ ?_
    · intro e
      rw [← hq0] at e
      have := hq.inj t 0 (by omega) (by omega) e
      omega
    · intro e
      rw [← hqk] at e
      have := hq.inj t k (by omega) le_rfl e
      omega
  have hk3 : 3 ≤ k := by
    rcases hodd with ⟨m, hm⟩
    rcases Nat.lt_or_ge k 3 with h | h
    · exfalso
      have hk1 : k = 1 := by omega
      have := (hq.adj 0 k (by omega) le_rfl).2 (Or.inl (by omega))
      rw [hq0, hqk] at this
      exact huv this
    · exact h
  have nadj : ∀ i j, i ≤ k → j ≤ k → i + 1 ≠ j → j + 1 ≠ i → ¬ G.Adj (q i) (q j) := by
    intro i j hi hj h1 h2 h
    rcases (hq.adj i j hi hj).1 h with h' | h' <;> omega
  have yadj : ∀ i j, i ≤ k → j ≤ k → (i + 1 = j ∨ j + 1 = i) → G.Adj (q i) (q j) :=
    fun i j hi hj h => (hq.adj i j hi hj).2 h
  have cadj : ∀ i j, i ≤ k → j ≤ k → i ≠ j → i + 1 ≠ j → j + 1 ≠ i → Gᶜ.Adj (q i) (q j) :=
    fun i j hi hj hne h1 h2 =>
      cadj_of (fun e => hne (hq.inj i j hi hj e)) (nadj i j hi hj h1 h2)
  rcases Nat.lt_or_ge k 5 with hk5 | hk5
  · have hk : k = 3 := by rcases hodd with ⟨m, hm⟩; omega
    have hp4 : IsInducedPath Gᶜ [q 1, q 3, q 0, q 2] :=
      ip4 (cadj 1 3 (by omega) (by omega) (by omega) (by omega) (by omega))
        (cadj 3 0 (by omega) (by omega) (by omega) (by omega) (by omega))
        (cadj 0 2 (by omega) (by omega) (by omega) (by omega) (by omega))
        (fun h => nadj_of_cadj h (yadj 1 0 (by omega) (by omega) (Or.inr rfl)))
        (fun h => nadj_of_cadj h (yadj 1 2 (by omega) (by omega) (Or.inl rfl)))
        (fun h => nadj_of_cadj h (yadj 3 2 (by omega) (by omega) (Or.inr (by omega))))
    have h3 : q 3 ∈ Y1 := by rw [← hk, hqk]; exact hv
    have h0 : q 0 ∈ Y1 := by rw [hq0]; exact hu
    refine antiBal hG hK hY1 hc [q 1, q 3, q 0, q 2] (q 1) (q 2) hp4 ⟨1, by simp⟩ rfl rfl
      (hint 1 (by omega) (by omega)) (hint 2 (by omega) (by omega))
      (yadj 1 2 (by omega) (by omega) (Or.inl rfl)) ?_
    intro w hw' h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with e | e | e | e
    · exact absurd e h1
    · rw [e]; exact h3
    · rw [e]; exact h0
    · exact absurd e h2
  · have hY : ∀ y ∈ Y1, y ∉ A ∧ y ∉ D := fun y hy => by
      have := notK_of_Ys (hY1.2.1 hy); tauto
    have hu0 : p[0]? = some u := by rw [← List.head?_eq_getElem?]; exact hh
    have hvk : p[k]? = some v := by rw [hkdef, ← List.getLast?_eq_getElem?]; exact hl
    have hnd := hp.2.1
    have mid : ∀ i w, p[i]? = some w → 0 < i → i < k → w ∈ Lset G A B C D := by
      intro i w hi h0 h1
      refine hw w (List.mem_of_getElem? hi) (fun e => ?_) (fun e => ?_)
      · subst e; have := nodup_idx hnd hi hu0; omega
      · subst e; have := nodup_idx hnd hi hvk; omega
    refine crst_13_6_long G hG (A ∪ D) ?_ p hp hodd (by omega) ?_ ?_ ?_
    · refine bip_conn ⟨a0, ha0⟩ ⟨d0, hd0⟩ (fun a ha d hd => cadj_of ?_ (aAD a ha d hd))
      intro e; subst e; exact Set.disjoint_left.1 dAD ha hd
    · intro w hw' hwX
      by_cases e1 : w = u
      · have hwY : w ∈ Y1 := by rw [e1]; exact hu
        rcases hwX with h | h
        · exact (hY w hwY).1 h
        · exact (hY w hwY).2 h
      by_cases e2 : w = v
      · have hwY : w ∈ Y1 := by rw [e2]; exact hv
        rcases hwX with h | h
        · exact (hY w hwY).1 h
        · exact (hY w hwY).2 h
      have := L_notK (hw w hw' e1 e2) hK1
      rcases hwX with h | h
      · exact this.1 h
      · exact this.2.2 h
    · intro w hw' x hx
      rcases hw' with h | h
      · have e : u = w := Option.some.inj (hh.symm.trans h)
        rw [← e]; exact hc u hu x hx
      · have e : v = w := Option.some.inj (hl.symm.trans h)
        rw [← e]; exact hc v hv x hx
    · intro i x y hx hy ⟨cx, cy⟩
      have hi1 : i + 1 < p.length := by
        by_contra hc'
        rw [List.getElem?_eq_none (by omega)] at hy
        cases hy
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · exact L_notcompl hK1 (mid (i + 1) y hy (by omega) (by omega)) cy
      · exact L_notcompl hK1 (mid i x hx h0 (by omega)) cx
theorem Bal (hG : F5 G) (hK : IsMaximalCube G A B C D) {Y1 : Set V}
    (hY1 : IsComponentOf Gᶜ (Ys G A B C D) Y1) (hc : ∀ y ∈ Y1, ∀ x ∈ A ∪ D, G.Adj y x) :
    IsBalanced G (Lset G A B C D) Y1 :=
  ⟨fun p u v hp ho hh hl hu hv huv hw => pathBal hG hK hY1 hc p u v hp ho hh hl hu hv huv hw,
   fun p u v hp ho hh hl hu hv huv hw => antiBal hG hK hY1 hc p u v hp ho hh hl hu hv huv hw⟩
theorem claim2 (hG : F5 G) (hK : IsMaximalCube G A B C D) {Y1 : Set V}
    (hY1 : IsComponentOf Gᶜ (Ys G A B C D) Y1) (hc : ∀ y ∈ Y1, ∀ x ∈ A ∪ D, G.Adj y x) :
    AdmitsBalancedSkewPartition G := by
  classical
  have hK1 := hK.1
  obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩, ⟨c0, hc0⟩, nD, dAB, dAC, dAD, dBC, dBD, dCD, cAC, cBD, aAD, aBC,
    sAB, sCD⟩ := hK.1
  set L := Lset G A B C D with hL
  set M := Mset G A B C D with hM
  have YL : ∀ x, x ∈ Y1 → x ∉ L := by
    intro x hx hxL
    have hxY := hY1.2.1 hx
    rcases hxL with h | ⟨hF, -⟩
    · exact notK_of_Ys hxY (Or.inr (Or.inr (Or.inl h)))
    · exact excl hK1 hF hxY
  have YM : ∀ x, x ∈ Y1 → x ∉ M := by
    intro x hx hxM
    have hxY := hY1.2.1 hx
    rcases hxM with h | ⟨hF, -⟩
    · exact notK_of_Ys hxY (Or.inr (Or.inl h))
    · exact excl hK1 hF hxY
  have LM : ∀ x, x ∈ L → x ∉ M := by
    intro x hxL hxM
    rcases hxL with h | ⟨hF, ha⟩ <;> rcases hxM with h' | ⟨hF', hna⟩
    · exact Set.disjoint_left.1 dBC h' h
    · exact notK_of_Fs hF' (Or.inr (Or.inr (Or.inl h)))
    · exact notK_of_Fs hF (Or.inr (Or.inl h'))
    · exact hna ha
  refine SPGT.Tools.lemma_4_5 G hG.1.1 (L ∪ M ∪ Y1)ᶜ Y1 L M ?_ hY1.1 ⟨c0, Or.inl hc0⟩
    ⟨b0, Or.inl hb0⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr (Or.inr (Bal hG hK hY1 hc)))
  · refine ⟨a0, ?_⟩
    rintro ((h | h) | h)
    · exact (L_notK h hK1).1 ha0
    · rcases h with h | ⟨hF, -⟩
      · exact Set.disjoint_left.1 dAB ha0 h
      · exact notK_of_Fs hF (Or.inl ha0)
    · exact notK_of_Ys (hY1.2.1 h) (Or.inl ha0)
  · refine Set.eq_univ_of_forall (fun x => ?_)
    by_cases h : x ∈ L ∪ M ∪ Y1
    · rcases h with (h | h) | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inl (Or.inl h))
  · exact Set.disjoint_left.2 (fun x hx hy => hx (Or.inr hy))
  · exact Set.disjoint_left.2 (fun x hx hy => hx (Or.inl (Or.inl hy)))
  · exact Set.disjoint_left.2 (fun x hx hy => hx (Or.inl (Or.inr hy)))
  · exact Set.disjoint_left.2 YL
  · exact Set.disjoint_left.2 YM
  · exact Set.disjoint_left.2 LM
  · intro l hl r hr hlr
    rcases hr with hrB | ⟨hrF, hrna⟩
    · exact L_noB hG hK hl hrB hlr
    · rcases hl with hlC | ⟨hlF, hla⟩
      · exact hrna ⟨r, self_mem_rset hrF, l, hlC, hlr.symm⟩
      · exact hrna ((attC_closed hlF (mem_rset_of_adj hlF hrF hlr)).2 hla)
  · intro x hx y hy
    have hxL : x ∉ L := fun h => hx (Or.inl (Or.inl h))
    have hxM : x ∉ M := fun h => hx (Or.inl (Or.inr h))
    have hxY : x ∉ Y1 := fun h => hx (Or.inr h)
    by_cases hAD : x ∈ A ∪ D
    · exact (hc y hy x hAD).symm
    have hK' : ¬ (x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) := by
      rintro (h | h | h | h)
      · exact hAD (Or.inl h)
      · exact hxM (Or.inl h)
      · exact hxL (Or.inl h)
      · exact hAD (Or.inr h)
    rcases total hG hK hK' with hF | hYs
    · by_cases ha : attC G A B C D x
      · exact absurd (Or.inr ⟨hF, ha⟩) hxL
      · exact absurd (Or.inr ⟨hF, ha⟩) hxM
    · have hxy : x ≠ y := fun e => hxY (e ▸ hy)
      refine adj_of_ncadj hxy (fun h => hxY ?_)
      exact comp_adj hY1 hy hYs h.symm
end claim2
end S14Q
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F5 G) (A B C D : Set V) (hK : IsMaximalCube G A B C D) (Y1 : Set V)
    (hY1 : IsComponentOf Gᶜ
      {v | (v ∉ A ∧ v ∉ B ∧ v ∉ C ∧ v ∉ D) ∧ MajorShape G A B C D (Attach G A B C D {v})} Y1)
    (hc : ∀ y ∈ Y1, ∀ x ∈ A ∪ D, G.Adj y x) :
    AdmitsBalancedSkewPartition G :=
  S14Q.claim2 hG hK (Y1 := Y1) hY1 hc
