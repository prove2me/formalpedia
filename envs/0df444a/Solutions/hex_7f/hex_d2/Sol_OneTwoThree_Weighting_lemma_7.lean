-- Prove2me | solution 1 for OneTwoThree.Weighting.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T02:26:46.031021+00:00
-- url     : https://prove2.me/submissions/8b00b4db-8933-4aa2-99c0-afa1b5258baa

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting
import Theorems.hex_7b.hex_1b.Thm_OneTwoThree_Weighting_lemma_3
import Theorems.hex_18.hex_cd.Thm_OneTwoThree_Weighting_lemma_5

open Finset SimpleGraph OneTwoThree.Weighting

namespace OneTwoThreePortLem7

private lemma sum_mod_two_eq_card_filter_odd {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    (∑ x ∈ s, g x) % 2 = (s.filter fun x => Odd (g x)).card % 2 := by
  rw [Finset.sum_nat_mod, Finset.card_filter, Finset.sum_nat_mod]
  refine congrArg (· % 2) (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hodd : Odd (g x)
  · simp [hodd, Nat.odd_iff.mp hodd]
  · simp [hodd, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd)]

private lemma one_le_degree_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {x y : V} (hxy : x ≠ y) (v : V) :
    1 ≤ G.degree v := by
  have ⟨u, huv⟩ : ∃ u : V, u ≠ v := if hvx : v = x then ⟨y, hvx ▸ hxy.symm⟩ else ⟨x, Ne.symm hvx⟩
  obtain ⟨p⟩ := hG v u
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hvw _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩

end OneTwoThreePortLem7

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (_hG : G.Connected) (R B : Finset V)
    (hRB : IsGoodPartition G univ R B) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω ∧
      ∀ v, Even (wdeg G ω v) ↔ v ∈ R := by
  classical
  rcases hRB with ⟨hdisj, hunion, hRindep, hbip_conn, hBeven⟩
  have hmem_iff : ∀ v : V, v ∈ B ↔ v ∉ R := fun v => by
    have hmem : v ∈ R ∪ B := hunion ▸ Finset.mem_univ v
    rw [Finset.mem_union] at hmem
    exact ⟨fun hvB hvR => Finset.disjoint_left.mp hdisj hvR hvB, fun hvNR => hmem.resolve_left hvNR⟩
  by_cases hBempty : B = ∅
  · have hRuniv : R = univ := by
      ext v; simp only [Finset.mem_univ, iff_true]
      by_contra hvNR; exact Finset.notMem_empty v (hBempty ▸ (hmem_iff v).mpr hvNR)
    have hno_adj : ∀ u v : V, ¬ G.Adj u v := fun u v huv =>
      hRindep (hRuniv ▸ Finset.mem_univ u) (hRuniv ▸ Finset.mem_univ v) huv.ne huv
    refine ⟨fun _ => 1, fun _ _ => by simp, fun u v huv => absurd huv (hno_adj u v), fun v => ?_⟩
    have hdeg0 : wdeg G (fun _ => 1) v = 0 := by
      unfold wdeg
      have hempty : G.neighborFinset v = ∅ := by
        ext w; simp [G.mem_neighborFinset, hno_adj v w]
      simp [hempty]
    simp [hdeg0, hRuniv]
  · have hB_two : 2 ≤ #B := by
      have hpos : 0 < #B := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBempty)
      obtain ⟨k, hk⟩ := hBeven; omega
    obtain ⟨x, hxB, y, hyB, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < #B)
    let H : SimpleGraph V := G.between (R : Set V) (B : Set V)
    have hH_conn : H.Connected := by
      have hunion_set : ((R ∪ B : Finset V) : Set V) = Set.univ := by rw [hunion]; simp
      have hne : Nonempty V := ⟨x⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      obtain ⟨p⟩ := hbip_conn ⟨u, by rw [hunion_set]; trivial⟩ ⟨v, by rw [hunion_set]; trivial⟩
      exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
    have hH_bip : ∀ u v : V, H.Adj u v → (u ∈ B ↔ v ∉ B) := by
      intro u v huv
      rcases huv.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
      · have huR' : u ∈ R := Finset.mem_coe.mp huR
        have hvB' : v ∈ B := Finset.mem_coe.mp hvB
        simp [(hmem_iff u).not.mpr (not_not.mpr huR'), hvB']
      · have huB' : u ∈ B := Finset.mem_coe.mp huB
        have hvR' : v ∈ R := Finset.mem_coe.mp hvR
        simp [huB', (hmem_iff v).not.mpr (not_not.mpr hvR')]
    have hH_deg_pos : ∀ v : V, 1 ≤ H.degree v :=
      OneTwoThreePortLem7.one_le_degree_of_connected hH_conn hxy
    -- Step 1: Apply Lemma 3 to G[B] with h(v) = 2 * deg_H(v)
    let GB : SimpleGraph ↥B := G.induce (B : Set V)
    let hB_fn : ↥B → ℕ := fun v => 2 * H.degree v.1
    obtain ⟨ω₁, f, hω₁, hf_odd, hf_adj, hf_diff⟩ :=
      OneTwoThree.Weighting.lemma_3 GB hB_fn (fun v => even_two_mul _)
    -- Step 2: Define targets α on B and apply Lemma 5 to H
    let α : V → ℕ := fun v => if hv : v ∈ B then f ⟨v, hv⟩ - wdeg GB ω₁ ⟨v, hv⟩ else 0
    have hα_spec : ∀ (v : V) (hv : v ∈ B),
        wdeg GB ω₁ ⟨v, hv⟩ + α v = f ⟨v, hv⟩ ∧
        ((α v : ℤ) = 2 * (H.degree v : ℤ) - 1 ∨ (α v : ℤ) = 2 * (H.degree v : ℤ) ∨
          (α v : ℤ) = 2 * (H.degree v : ℤ) + 1) ∧
        Odd (α v) := by
      intro v hv
      have hd := hH_deg_pos v
      have hdiff := hf_diff ⟨v, hv⟩
      dsimp only [hB_fn] at hdiff
      have hαv : α v = f ⟨v, hv⟩ - wdeg GB ω₁ ⟨v, hv⟩ := by simp [α, hv]
      rcases eq_or_eq_neg_of_abs_eq hdiff with h1 | h2
      · exact ⟨by omega, Or.inl (by omega), Nat.odd_iff.mpr (by omega)⟩
      · exact ⟨by omega, Or.inr (Or.inr (by omega)), Nat.odd_iff.mpr (by omega)⟩
    have hpar : Even (#(∅ : Finset V) + ∑ v ∈ B, α v) := by
      rw [Finset.card_empty, zero_add, Nat.even_iff,
        OneTwoThreePortLem7.sum_mod_two_eq_card_filter_odd,
        Finset.filter_eq_self.mpr fun v hv => (hα_spec v hv).2.2]
      exact Nat.even_iff.mp hBeven
    obtain ⟨ω₂, hω₂, hω₂_even, _, hω₂_B⟩ :=
      OneTwoThree.Weighting.lemma_5 H hH_conn B hH_bip α (fun v hv => (hα_spec v hv).2.1)
        ∅ (Finset.empty_subset _) hpar
    -- Step 3: Glue ω₁ (on B×B edges) and ω₂ (on R×B edges)
    let wPair : V → V → ℕ := fun u v =>
      if hu : u ∈ B then
        if hv : v ∈ B then ω₁ s(⟨u, hu⟩, ⟨v, hv⟩) else ω₂ s(u, v)
      else ω₂ s(u, v)
    have hwPair_symm : ∀ u v : V, wPair u v = wPair v u := fun u v => by
      dsimp only [wPair]
      by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
      · simp only [hu, hv, ↓reduceDIte]; rw [Sym2.eq_swap]
      · simp only [hu, hv, ↓reduceDIte]; rw [Sym2.eq_swap]
      · simp only [hu, hv, ↓reduceDIte]; rw [Sym2.eq_swap]
      · simp only [hu, hv, ↓reduceDIte]; rw [Sym2.eq_swap]
    let ω : Sym2 V → ℕ := Sym2.lift ⟨wPair, hwPair_symm⟩
    have hω_B : ∀ (v : V) (hv : v ∈ B), wdeg G ω v = f ⟨v, hv⟩ := by
      intro v hv
      have hsplit : G.neighborFinset v =
          ((G.neighborFinset v).filter (· ∈ B)) ∪ ((G.neighborFinset v).filter (· ∉ B)) := by
        ext w; simp; tauto
      have hdisjN : Disjoint ((G.neighborFinset v).filter (· ∈ B))
          ((G.neighborFinset v).filter (· ∉ B)) :=
        Finset.disjoint_left.mpr fun w h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hsumB : ∑ w ∈ (G.neighborFinset v).filter (· ∈ B), ω s(v, w) = wdeg GB ω₁ ⟨v, hv⟩ := by
        unfold wdeg
        refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩) ?_ ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_filter, G.mem_neighborFinset] at hw
          exact (GB.mem_neighborFinset ⟨v, hv⟩ ⟨w, hw.2⟩).mpr hw.1
        · intro w₁ _ w₂ _ h; exact congr_arg Subtype.val h
        · intro u hu
          rw [GB.mem_neighborFinset] at hu
          exact ⟨u.1, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u.1).mpr hu, u.2⟩, rfl⟩
        · intro w hw
          have hwB : w ∈ B := (Finset.mem_filter.mp hw).2
          change wPair v w = _; simp [wPair, hv, hwB]
      have hsumR : ∑ w ∈ (G.neighborFinset v).filter (· ∉ B), ω s(v, w) = wdeg H ω₂ v := by
        unfold wdeg
        have hfilt_eq : (G.neighborFinset v).filter (· ∉ B) = H.neighborFinset v := by
          ext w; simp only [Finset.mem_filter, G.mem_neighborFinset, H.mem_neighborFinset, H,
            SimpleGraph.between_adj, Finset.mem_coe]
          constructor
          · rintro ⟨hadj, hwNB⟩
            exact ⟨hadj, Or.inr ⟨hv, (hmem_iff w).not.mp hwNB |> not_not.mp⟩⟩
          · rintro ⟨hadj, ⟨hvR, _⟩ | ⟨_, hwR⟩⟩
            · exact absurd hvR ((hmem_iff v).mp hv)
            · exact ⟨hadj, (hmem_iff w).not.mpr (not_not.mpr hwR)⟩
        rw [hfilt_eq]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hwNB : w ∉ B := by
          have hw' : w ∈ (G.neighborFinset v).filter (· ∉ B) := hfilt_eq ▸ hw
          exact (Finset.mem_filter.mp hw').2
        change wPair v w = _; simp [wPair, hv, hwNB]
      unfold wdeg
      rw [hsplit, Finset.sum_union hdisjN, hsumB, hsumR, hω₂_B v hv]
      exact (hα_spec v hv).1
    have hω_R : ∀ v ∈ R, Even (wdeg G ω v) := by
      intro v hvR
      have hvNB : v ∉ B := (hmem_iff v).not.mpr (not_not.mpr hvR)
      have heq : wdeg G ω v = wdeg H ω₂ v := by
        unfold wdeg
        have hN_eq : G.neighborFinset v = H.neighborFinset v := by
          ext w; simp only [G.mem_neighborFinset, H.mem_neighborFinset, H, SimpleGraph.between_adj,
            Finset.mem_coe]
          refine ⟨fun hadj => ⟨hadj, Or.inl ⟨hvR, ?_⟩⟩, fun h => h.1⟩
          by_contra hwNB
          have hwR : w ∈ R := not_not.mp ((hmem_iff w).not.mp hwNB)
          exact hRindep hvR hwR hadj.ne hadj
        rw [hN_eq]
        refine Finset.sum_congr rfl fun w _ => ?_
        change wPair v w = _; simp [wPair, hvNB]
      rw [heq]
      exact hω₂_even v (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hvNB, Finset.notMem_empty v⟩)
    refine ⟨ω, ?_, ?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeSet.mp he
      change wPair u v ∈ Finset.Icc 1 3
      dsimp only [wPair]
      by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
      · simp only [hu, hv, ↓reduceDIte]
        exact hω₁ s(⟨u, hu⟩, ⟨v, hv⟩) (GB.mem_edgeSet.mpr hadj)
      · simp only [hu, hv, ↓reduceDIte]
        have hvR : v ∈ R := not_not.mp ((hmem_iff v).not.mp hv)
        exact hω₂ s(u, v) (H.mem_edgeSet.mpr ⟨hadj, Or.inr ⟨hu, hvR⟩⟩)
      · simp only [hu, ↓reduceDIte]
        have huR : u ∈ R := not_not.mp ((hmem_iff u).not.mp hu)
        exact hω₂ s(u, v) (H.mem_edgeSet.mpr ⟨hadj, Or.inl ⟨huR, hv⟩⟩)
      · have huR : u ∈ R := not_not.mp ((hmem_iff u).not.mp hu)
        have hvR : v ∈ R := not_not.mp ((hmem_iff v).not.mp hv)
        exact absurd hadj (hRindep huR hvR hadj.ne)
    · intro u v huv
      by_cases huR : u ∈ R <;> by_cases hvR : v ∈ R
      · exact absurd huv (hRindep huR hvR huv.ne)
      · have hvB : v ∈ B := (hmem_iff v).mpr hvR
        intro heq
        exact (Nat.not_even_iff_odd.mpr (hω_B v hvB ▸ hf_odd ⟨v, hvB⟩)) (heq ▸ hω_R u huR)
      · have huB : u ∈ B := (hmem_iff u).mpr huR
        intro heq
        exact (Nat.not_even_iff_odd.mpr (hω_B u huB ▸ hf_odd ⟨u, huB⟩)) (heq.symm ▸ hω_R v hvR)
      · have huB : u ∈ B := (hmem_iff u).mpr huR
        have hvB : v ∈ B := (hmem_iff v).mpr hvR
        rw [hω_B u huB, hω_B v hvB]
        exact hf_adj ⟨u, huB⟩ ⟨v, hvB⟩ huv
    · intro v
      refine ⟨fun hev => ?_, hω_R v⟩
      by_contra hvNR
      have hvB : v ∈ B := (hmem_iff v).mpr hvNR
      exact (Nat.not_even_iff_odd.mpr (hω_B v hvB ▸ hf_odd ⟨v, hvB⟩)) hev
