-- Prove2me | solution 1 for DigraphDFSStream.Main.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:16:39.687291+00:00
-- url     : https://prove2.me/submissions/d6b19208-8b01-4c0d-9e43-36f40df99ece

import Definitions.hex_35.hex_f5.Def_DigraphDFSStream_Main_GraphSemantics

/-!
Informal proof. Suppose both induced graphs on U ∪ A and U ∪ B have an SCC of size > n/2,
say C and D. If C ⊆ U, every walk inside C stays in C, so C lies in one SCC of U, which has
size ≤ n/2. Hence C contains some a ∈ A, and likewise D contains some b ∈ B. Since
|C| + |D| > n, C and D share a vertex z. Then a reaches z inside U ∪ A and z reaches b inside
U ∪ B, so a reaches b inside U ∪ A ∪ B, contradicting the hypothesis.
-/


open DigraphDFSStream.Main

namespace L44

variable {n : ℕ} (E : Finset (Fin n × Fin n))

theorem reach_mono {S T : Finset (Fin n)} (h : S ⊆ T) {x y : Fin n}
    (hr : Reach E S x y) : Reach E T x y :=
  ⟨h hr.1, h hr.2.1, Relation.ReflTransGen.mono (fun _ _ huv => ⟨h huv.1, h huv.2.1, huv.2.2⟩) x y hr.2.2⟩

theorem reach_trans {S : Finset (Fin n)} {x y z : Fin n}
    (h1 : Reach E S x y) (h2 : Reach E S y z) : Reach E S x z :=
  ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

theorem mem_component {S : Finset (Fin n)} {x y : Fin n} :
    y ∈ component E S x ↔ y ∈ S ∧ Reach E S x y ∧ Reach E S y x := by
  classical
  unfold component
  simp

theorem reach_refl {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) : Reach E S x x :=
  ⟨hx, hx, Relation.ReflTransGen.refl⟩

/-- If the SCC of x in S lies in U, a walk in S from x to a vertex that walks back to x stays in U. -/
theorem walk_restrict {S U : Finset (Fin n)} {x : Fin n}
    (hC : component E S x ⊆ U) (hx : x ∈ S) :
    ∀ y, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ (u, v) ∈ E) x y →
      Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ (u, v) ∈ E) y x →
      Relation.ReflTransGen (fun u v => u ∈ U ∧ v ∈ U ∧ (u, v) ∈ E) x y := by
  intro y hxy
  induction hxy with
  | refl => intro _; exact Relation.ReflTransGen.refl
  | @tail b c hxb hbc ih =>
    intro hcx
    have hbx : Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ (u, v) ∈ E) b x :=
      Relation.ReflTransGen.head hbc hcx
    have hbU : b ∈ U := hC ((mem_component E).2
      ⟨hbc.1, ⟨hx, hbc.1, hxb⟩, ⟨hbc.1, hx, hbx⟩⟩)
    have hcU : c ∈ U := hC ((mem_component E).2
      ⟨hbc.2.1, ⟨hx, hbc.2.1, hxb.tail hbc⟩, ⟨hbc.2.1, hx, hcx⟩⟩)
    exact (ih hbx).tail ⟨hbU, hcU, hbc.2.2⟩

theorem component_sub {S U : Finset (Fin n)} {x : Fin n} (hx : x ∈ S)
    (hC : component E S x ⊆ U) : component E S x ⊆ component E U x := by
  intro y hy
  obtain ⟨hyS, hxy, hyx⟩ := (mem_component E).1 hy
  have hxU : x ∈ U := hC ((mem_component E).2 ⟨hx, reach_refl E hx, reach_refl E hx⟩)
  have hyU : y ∈ U := hC hy
  refine (mem_component E).2 ⟨hyU, ⟨hxU, hyU, walk_restrict E hC hx y hxy.2.2 hyx.2.2⟩, ?_⟩
  have hC' : component E S y ⊆ U := by
    intro z hz
    obtain ⟨hzS, hyz, hzy⟩ := (mem_component E).1 hz
    exact hC ((mem_component E).2 ⟨hzS, reach_trans E hxy hyz, reach_trans E hzy hyx⟩)
  exact ⟨hyU, hxU, walk_restrict E hC' hyS x hyx.2.2 hxy.2.2⟩

theorem exists_big {S : Finset (Fin n)} (h : ¬ 2 * sccmax E S ≤ n) :
    ∃ x ∈ S, n < 2 * (component E S x).card := by
  by_contra hne
  push Not at hne
  apply h
  have : sccmax E S ≤ n / 2 := Finset.sup_le fun x hx => by have := hne x hx; omega
  omega

/-- A large SCC of U ∪ X meets X. -/
theorem big_meets {U X : Finset (Fin n)} (hU : 2 * sccmax E U ≤ n) {x : Fin n}
    (hx : x ∈ U ∪ X) (hbig : n < 2 * (component E (U ∪ X) x).card) :
    ∃ a ∈ X, a ∈ component E (U ∪ X) x := by
  by_contra hne
  push Not at hne
  have hC : component E (U ∪ X) x ⊆ U := by
    intro y hy
    have hyS := ((mem_component E).1 hy).1
    rcases Finset.mem_union.1 hyS with h | h
    · exact h
    · exact absurd hy (hne y h)
  have hsub := component_sub E hx hC
  have hxU : x ∈ U := hC ((mem_component E).2 ⟨hx, reach_refl E hx, reach_refl E hx⟩)
  have h1 := Finset.card_le_card hsub
  have h2 : (component E U x).card ≤ sccmax E U :=
    Finset.le_sup (f := fun x => (component E U x).card) hxU
  omega

end L44

open L44 in
theorem solution {n : ℕ} (hn : 2 ≤ n) (E : Finset (Fin n × Fin n))
    (U A B : Finset (Fin n)) (hUA : Disjoint U A) (hUB : Disjoint U B)
    (hAB : Disjoint A B) (hU : 2 * DigraphDFSStream.Main.sccmax E U ≤ n)
    (hNoPath : ∀ a ∈ A, ∀ b ∈ B, ¬ DigraphDFSStream.Main.Reach E (U ∪ A ∪ B) a b) :
    2 * DigraphDFSStream.Main.sccmax E (U ∪ A) ≤ n ∨
      2 * DigraphDFSStream.Main.sccmax E (U ∪ B) ≤ n := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨x, hx, hxbig⟩ := exists_big E (not_le.2 hne.1)
  obtain ⟨y, hy, hybig⟩ := exists_big E (not_le.2 hne.2)
  obtain ⟨a, ha, haC⟩ := big_meets E hU hx hxbig
  obtain ⟨b, hb, hbD⟩ := big_meets E hU hy hybig
  have hmeet : ∃ z, z ∈ component E (U ∪ A) x ∧ z ∈ component E (U ∪ B) y := by
    by_contra hz
    push Not at hz
    have hdis : Disjoint (component E (U ∪ A) x) (component E (U ∪ B) y) :=
      Finset.disjoint_left.2 hz
    have := Finset.card_union_of_disjoint hdis
    have := Finset.card_le_univ (component E (U ∪ A) x ∪ component E (U ∪ B) y)
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨z, hzC, hzD⟩ := hmeet
  obtain ⟨-, -, hax⟩ := (mem_component E).1 haC
  obtain ⟨-, hxz, -⟩ := (mem_component E).1 hzC
  obtain ⟨-, -, hzy⟩ := (mem_component E).1 hzD
  obtain ⟨-, hyb, -⟩ := (mem_component E).1 hbD
  have h1 : Reach E (U ∪ A ∪ B) a z :=
    reach_mono E Finset.subset_union_left (reach_trans E hax hxz)
  have h2 : Reach E (U ∪ A ∪ B) z b := by
    refine reach_mono E ?_ (reach_trans E hzy hyb)
    intro w hw
    rcases Finset.mem_union.1 hw with h | h <;> simp [h]
  exact hNoPath a ha b hb (reach_trans E h1 h2)
