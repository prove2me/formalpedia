-- Prove2me | solution 1 for TriFreeEst247.Main.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:09:10.363224+00:00
-- url     : https://prove2.me/submissions/f1132bfb-abd3-4c87-bf53-8010631668f3

import Mathlib
import Definitions.hex_e3.hex_d9.Def_TriFreeEst247_Main_BlockUpdates

open scoped ENNReal

namespace FB

open TriFreeEst247.Main

theorem mem_edges {n : ℕ} (G : Graph n) (e : Sym2 (Fin n)) : e ∈ edges G ↔ e ∈ G.edgeSet := by
  unfold edges; simp

theorem mk_mem_edges {n : ℕ} (G : Graph n) (x y : Fin n) : s(x, y) ∈ edges G ↔ G.Adj x y := by
  rw [mem_edges]; simp

theorem edgeGraph_adj {n : ℕ} (F : EdgeSet n) (x y : Fin n) :
    (edgeGraph F).Adj x y ↔ s(x, y) ∈ F ∧ x ≠ y := by
  unfold edgeGraph; simp [SimpleGraph.fromEdgeSet_adj]

theorem sym2_exists_iff {n : ℕ} (P : Fin n → Fin n → Prop) (hP : ∀ x y, P x y ↔ P y x)
    (x y : Fin n) : (∃ a b, s(x, y) = s(a, b) ∧ P a b) ↔ P x y := by
  constructor
  · rintro ⟨a, b, h, hab⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact (hP _ _).1 hab
  · intro h; exact ⟨x, y, rfl, h⟩

theorem mem_mono {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) (x y : Fin n) :
    s(x, y) ∈ monochromatic G c ↔ G.Adj x y ∧ c x = c y := by
  unfold monochromatic
  rw [Finset.mem_filter, mk_mem_edges,
    sym2_exists_iff (fun a b => c a = c b) (fun a b => eq_comm) x y]

theorem mono_sub {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) : monochromatic G c ⊆ edges G := by
  unfold monochromatic; exact Finset.filter_subset _ _

theorem mem_colored {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) (x y : Fin n) :
    s(x, y) ∈ coloredEdges G c ↔ G.Adj x y ∧ c x ≠ c y := by
  unfold coloredEdges
  rw [Finset.mem_sdiff, mk_mem_edges, mem_mono]; tauto

theorem colored_sub {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) : coloredEdges G c ⊆ edges G := by
  unfold coloredEdges; exact Finset.sdiff_subset

theorem blockIndex_comm {L : ℕ} (a b : Fin L) : blockIndex a b = blockIndex b a := by
  unfold blockIndex; exact add_comm a b

theorem mem_block {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) (i : Fin L) (x y : Fin n) :
    s(x, y) ∈ edgeBlock G c i ↔ (G.Adj x y ∧ c x ≠ c y) ∧ blockIndex (c x) (c y) = i := by
  unfold edgeBlock
  rw [Finset.mem_filter, mem_colored,
    sym2_exists_iff (fun a b => blockIndex (c a) (c b) = i)
      (fun a b => by rw [blockIndex_comm]) x y]

theorem block_sub {n L : ℕ} (G : Graph n) (c : Fin n → Fin L) (i : Fin L) :
    edgeBlock G c i ⊆ coloredEdges G c := by
  unfold edgeBlock; exact Finset.filter_subset _ _

theorem diag_not_mem {n : ℕ} (G : Graph n) (F : EdgeSet n) (hF : F ⊆ edges G) (x : Fin n) :
    s(x, x) ∉ F := by
  intro h
  have := (mk_mem_edges G x x).1 (hF h)
  exact G.irrefl this

theorem class_bound {n L : ℕ} (hL : 1 ≤ L) (c : Fin n → Fin L) (hc : balanced c) (a : Fin L) :
    ((Finset.univ.filter (fun x => c x = a)).card : ℝ) - 1 ≤ (n : ℝ) / L := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  rw [le_div_iff₀ hLpos]
  have hsum : ∑ b : Fin L, (Finset.univ.filter (fun x => c x = b)).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hle : ∀ b : Fin L, ((Finset.univ.filter (fun x => c x = a)).card : ℝ) - 1 ≤
      (Finset.univ.filter (fun x => c x = b)).card := by
    intro b
    have := hc a b
    have : ((Finset.univ.filter (fun x => c x = a)).card : ℝ) ≤
        (Finset.univ.filter (fun x => c x = b)).card + 1 := by exact_mod_cast this
    linarith
  have := Finset.sum_le_sum (fun b (_ : b ∈ (Finset.univ : Finset (Fin L))) => hle b)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hn : (n : ℝ) = ∑ b : Fin L, ((Finset.univ.filter (fun x => c x = b)).card : ℝ) := by
    exact_mod_cast hsum.symm
  rw [hn]; linarith

theorem part_i {n L : ℕ} (hL : 1 ≤ L) (G : Graph n) (c : Fin n → Fin L) (hc : balanced c) :
    ((monochromatic G c).card : ℝ) ≤ (n : ℝ) ^ 2 / (2 * (L : ℝ)) := by
  classical
  let M : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ c x = c y
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun x h => G.irrefl h.1⟩ }
  have hsub : monochromatic G c ⊆ M.edgeFinset := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_mono] at he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact he
  have h1 : ((monochromatic G c).card : ℝ) ≤ M.edgeFinset.card := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 : (2 * M.edgeFinset.card : ℝ) = ∑ x, (M.degree x : ℝ) := by
    have := M.sum_degrees_eq_twice_card_edges
    exact_mod_cast this.symm
  have h3 : ∀ x, (M.degree x : ℝ) ≤ (n : ℝ) / L := by
    intro x
    have hd : M.degree x ≤ (Finset.univ.filter (fun y => c y = c x)).card - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have : M.neighborFinset x ⊆ (Finset.univ.filter (fun y => c y = c x)).erase x := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy
        rw [Finset.mem_erase, Finset.mem_filter]
        exact ⟨(M.ne_of_adj hy).symm, Finset.mem_univ _, hy.2.symm⟩
      have := Finset.card_le_card this
      rw [Finset.card_erase_of_mem (by simp)] at this
      exact this
    have hpos : 1 ≤ (Finset.univ.filter (fun y => c y = c x)).card :=
      Finset.card_pos.2 ⟨x, by simp⟩
    have : (M.degree x : ℝ) ≤ ((Finset.univ.filter (fun y => c y = c x)).card : ℝ) - 1 := by
      have := Nat.cast_le (α := ℝ) |>.2 hd
      rw [Nat.cast_sub hpos] at this; simpa using this
    linarith [class_bound hL c hc (c x)]
  have h4 : ∑ x, (M.degree x : ℝ) ≤ n * ((n : ℝ) / L) := by
    have := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Fin n))) => h3 x)
    simpa using this
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  rw [le_div_iff₀ (by positivity)]
  have : (n : ℝ) * ((n : ℝ) / L) * L = n ^ 2 := by field_simp
  nlinarith

theorem part_ii {n L : ℕ} (hL : 1 ≤ L) (G : Graph n) (c : Fin n → Fin L) (x y z : Fin n)
    (hxy : (edgeGraph (coloredEdges G c)).Adj x y)
    (hyz : (edgeGraph (coloredEdges G c)).Adj y z)
    (hzx : (edgeGraph (coloredEdges G c)).Adj z x) :
    blockIndex (c x) (c y) ≠ blockIndex (c y) (c z) ∧
      blockIndex (c y) (c z) ≠ blockIndex (c z) (c x) ∧
      blockIndex (c z) (c x) ≠ blockIndex (c x) (c y) := by
  have : NeZero L := ⟨by omega⟩
  rw [edgeGraph_adj, mem_colored] at hxy hyz hzx
  unfold blockIndex
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · apply hzx.1.2
    rw [add_comm (c y) (c z)] at h
    exact (add_right_cancel h).symm
  · apply hxy.1.2
    rw [add_comm (c z) (c x)] at h
    exact (add_right_cancel h).symm
  · apply hyz.1.2
    rw [add_comm (c x) (c y)] at h
    exact (add_right_cancel h).symm

theorem triangles_mono {n : ℕ} (F F' : EdgeSet n) (h : F ⊆ F') :
    triangles (edgeGraph F) ≤ triangles (edgeGraph F') := by
  classical
  unfold triangles
  have hle : edgeGraph F ≤ edgeGraph F' := by
    intro x y hxy
    rw [edgeGraph_adj] at hxy ⊢
    exact ⟨h hxy.1, hxy.2⟩
  convert Finset.card_le_card (SimpleGraph.cliqueFinset_mono (n := 3) (h := hle))

theorem part_iii {n L : ℕ} (G : Graph n) (lam : ℝ) (hlam : 0 ≤ lam) (c : Fin n → Fin L)
    (D : EdgeSet n) :
    score G lam (D ∪ monochromatic G c) ≤ score G lam D + edgeDensity (monochromatic G c) := by
  unfold score edgeDensity triangleDensity
  have h1 : ((D ∪ monochromatic G c).card : ℝ) ≤ D.card + (monochromatic G c).card := by
    exact_mod_cast Finset.card_union_le _ _
  have h2 : (triangles (edgeGraph (edges G \ (D ∪ monochromatic G c))) : ℝ) ≤
      triangles (edgeGraph (edges G \ D)) := by
    exact_mod_cast triangles_mono _ _ (Finset.sdiff_subset_sdiff (le_refl _)
      Finset.subset_union_left)
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  have h1' : ((D ∪ monochromatic G c).card : ℝ) / (n : ℝ) ^ 2 ≤
      (D.card : ℝ) / (n : ℝ) ^ 2 + ((monochromatic G c).card : ℝ) / (n : ℝ) ^ 2 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right h1 hn2
  have h2' : lam * ((triangles (edgeGraph (edges G \ (D ∪ monochromatic G c))) : ℝ) / (n:ℝ)^3) ≤
      lam * ((triangles (edgeGraph (edges G \ D)) : ℝ) / (n : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 hn3) hlam
  linarith

end FB

open TriFreeEst247.Main in
theorem solution {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L)
    (G : Graph n) (lam : ℝ) (hlam : 0 ≤ lam) (c : Fin n → Fin L) :
    (balanced c → ((monochromatic G c).card : ℝ) ≤ (n : ℝ)^2 / (2 * (L : ℝ))) ∧
    (∀ x y z, (edgeGraph (coloredEdges G c)).Adj x y →
      (edgeGraph (coloredEdges G c)).Adj y z → (edgeGraph (coloredEdges G c)).Adj z x →
      blockIndex (c x) (c y) ≠ blockIndex (c y) (c z) ∧
      blockIndex (c y) (c z) ≠ blockIndex (c z) (c x) ∧
      blockIndex (c z) (c x) ≠ blockIndex (c x) (c y)) ∧
    (∀ D : EdgeSet n, D ⊆ edges G →
      score G lam (D ∪ monochromatic G c) ≤ score G lam D + edgeDensity (monochromatic G c)) :=
  ⟨fun hc => FB.part_i hL G c hc, fun x y z h1 h2 h3 => FB.part_ii hL G c x y z h1 h2 h3,
    fun D _ => FB.part_iii G lam hlam c D⟩
