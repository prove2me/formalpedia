-- Prove2me | solution 1 for P06_GTreeBalancedSeparator
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T10:57:42.029395+00:00
-- url     : https://prove2.me/submissions/2879102d-0ce8-4d85-b489-1575fd10e032

import Definitions.hex_99.hex_d6.Def_P06_GTreeBalancedSeparatorModel

namespace TreewidthEncoding

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- The weighted sum of distances from a tree node. -/
noncomputable def treePotential (G : SimpleGraph V) (weight : V → ℕ) (t : V) : ℕ :=
  ∑ v, weight v * G.dist t v

/-- Weight on the side of the edge `t-u` containing `u`, identified by the
    vertices strictly closer to `u` than to `t`, i.e. the distance-side
    associated with the oriented tree edge. -/
noncomputable def edgeBranchWeight (G : SimpleGraph V) (weight : V → ℕ) (t u : V) : ℕ :=
  ∑ v, if G.dist u v < G.dist t v then weight v else 0

def totalTreeWeight (weight : V → ℕ) : ℕ :=
  ∑ v, weight v
/-- Any finite family of parts whose individual weights are at most half the
    ambient mass can be split into two groups of weight at most two thirds. -/
theorem exists_two_thirds_partition {α : Type*} [DecidableEq α]
    (parts : Finset α) (weight : α → ℕ) (N : ℕ)
    (hTotal : (∑ a ∈ parts, weight a) ≤ N)
    (hPart : ∀ a ∈ parts, 2 * weight a ≤ N) :
    ∃ left right : Finset α,
      Disjoint left right ∧ left ∪ right = parts ∧
      3 * (∑ a ∈ left, weight a) ≤ 2 * N ∧
      3 * (∑ a ∈ right, weight a) ≤ 2 * N := by
  classical
  let total : ℕ := ∑ a ∈ parts, weight a
  by_cases hSmall : 3 * total ≤ 2 * N
  · refine ⟨parts, ∅, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simpa [total] using hSmall
    · change 0 ≤ 2 * N
      omega
  · have hLarge : 2 * N < 3 * total := by omega
    have hNpos : 0 < N := by
      have hT : total ≤ N := hTotal
      omega
    by_cases hBig : ∃ a ∈ parts, N ≤ 3 * weight a
    · obtain ⟨a, ha, haLarge⟩ := hBig
      refine ⟨{a}, parts.erase a, ?_, ?_, ?_, ?_⟩
      · simp
      · simp [ha]
      · have hPartA := hPart a ha
        have hSingle : (∑ b ∈ ({a} : Finset α), weight b) = weight a := by simp
        rw [hSingle]
        omega
      · have hsum := Finset.add_sum_erase parts weight ha
        have hT : total ≤ N := hTotal
        omega
    · have hNoBig : ∀ a ∈ parts, 3 * weight a < N := by
        intro a ha
        by_contra hnot
        exact hBig ⟨a, ha, Nat.le_of_not_gt hnot⟩
      let candidates :=
        parts.powerset.filter (fun s => N ≤ 3 * (∑ a ∈ s, weight a))
      have hPartsCandidate : parts ∈ candidates := by
        apply Finset.mem_filter.mpr
        constructor
        · exact Finset.mem_powerset.mpr (fun _ h => h)
        · change N ≤ 3 * total
          omega
      obtain ⟨left, hLeft, hMin⟩ :=
        Finset.exists_min_image candidates Finset.card ⟨parts, hPartsCandidate⟩
      have hLeftSub : left ⊆ parts :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hLeft).1
      have hLeftLower : N ≤ 3 * (∑ a ∈ left, weight a) :=
        (Finset.mem_filter.mp hLeft).2
      have hLeftNonempty : left.Nonempty := by
        by_contra h
        have hEq : left = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst left
        simp at hLeftLower
        omega
      obtain ⟨a, ha⟩ := hLeftNonempty
      have hEraseLower : 3 * (∑ b ∈ left.erase a, weight b) < N := by
        by_contra hnot
        have hEraseCandidate : left.erase a ∈ candidates := by
          apply Finset.mem_filter.mpr
          constructor
          · exact Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hLeftSub)
          · exact Nat.le_of_not_gt hnot
        have hCardMin := hMin (left.erase a) hEraseCandidate
        have hCardErase := Finset.card_erase_lt_of_mem ha
        omega
      have hLeftUpper : 3 * (∑ b ∈ left, weight b) ≤ 2 * N := by
        have hSumErase := Finset.add_sum_erase left weight ha
        have hSmallPart := hNoBig a (hLeftSub ha)
        omega
      let right := parts \ left
      have hDisjoint : Disjoint left right := Finset.disjoint_sdiff
      have hUnion : left ∪ right = parts := by
        exact Finset.union_sdiff_of_subset hLeftSub
      have hSumUnion :
          (∑ a ∈ left, weight a) + (∑ a ∈ right, weight a) = total := by
        rw [← Finset.sum_union hDisjoint, hUnion]
      refine ⟨left, right, hDisjoint, hUnion, hLeftUpper, ?_⟩
      have hT : total ≤ N := hTotal
      omega


#print axioms exists_two_thirds_partition
/-- A finite family describing the connected components left after deleting
    `S` from the induced graph on `U`. -/
structure ComponentsAfterBag {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U S : Finset V) where
  components : Finset (Finset V)
  covers : components.biUnion id = U \ S
  subset : ∀ C ∈ components, C ⊆ U \ S
  pairwiseDisjoint : ∀ C ∈ components, ∀ D ∈ components, C ≠ D → Disjoint C D
  noCrossEdge : ∀ C ∈ components, ∀ D ∈ components, C ≠ D →
    ∀ x ∈ C, ∀ y ∈ D, ¬ G.Adj x y
  connected : ∀ C ∈ components, ∀ x ∈ C, ∀ y ∈ C,
    Relation.ReflTransGen
      (fun p q => G.Adj p q ∧ p ∉ S ∧ q ∉ S) x y

theorem reflTransGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hstep : ∀ a b, r a b → s (f a) (f b))
    {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s (f a) (f b) := by
  induction h using Relation.ReflTransGen.trans_induction_on with
  | refl _ => exact Relation.ReflTransGen.refl
  | single hab => exact Relation.ReflTransGen.single (hstep _ _ hab)
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- The graph induced by the vertices outside a finite bag. -/
def deletionGraph {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    SimpleGraph {v : V // v ∉ S} :=
  G.induce (fun v => v ∉ S)

/-- The original-vertex support of a connected component of the graph outside
    a bag. -/
noncomputable def deletionComponentVertices {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    (C : (deletionGraph G S).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter (fun v =>
    ∃ hv : v ∉ S, (deletionGraph G S).connectedComponentMk ⟨v, hv⟩ = C)

theorem mem_deletionComponentVertices {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V)
    (C : (deletionGraph G S).ConnectedComponent) (v : V) :
    v ∈ deletionComponentVertices G S C ↔
      ∃ hv : v ∉ S, (deletionGraph G S).connectedComponentMk ⟨v, hv⟩ = C := by
  classical
  simp [deletionComponentVertices]

/-- The finite family of the actual connected components after bag deletion. -/
noncomputable def actualComponentsAfterBag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    ComponentsAfterBag G Finset.univ S := by
  classical
  let H := deletionGraph G S
  let support := deletionComponentVertices G S
  let components := Finset.univ.image support
  refine
    { components := components
      covers := ?_
      subset := ?_
      pairwiseDisjoint := ?_
      noCrossEdge := ?_
      connected := ?_ }
  · ext v
    constructor
    · intro hv
      rcases Finset.mem_biUnion.mp hv with ⟨C, hC, hvC⟩
      rcases Finset.mem_image.mp hC with ⟨c, -, rfl⟩
      obtain ⟨hnotS, _⟩ :=
        (mem_deletionComponentVertices G S c v).mp (by simpa [support] using hvC)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩
    · intro hv
      have hnotS : v ∉ S := (Finset.mem_sdiff.mp hv).2
      let c := H.connectedComponentMk ⟨v, hnotS⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨support c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩
      exact (mem_deletionComponentVertices G S c v).mpr ⟨hnotS, rfl⟩
  · intro C hC v hvC
    rcases Finset.mem_image.mp hC with ⟨c, -, rfl⟩
    obtain ⟨hnotS, _⟩ :=
      (mem_deletionComponentVertices G S c v).mp (by simpa [support] using hvC)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩
  · intro C hC D hD hCD
    rcases Finset.mem_image.mp hC with ⟨c, -, rfl⟩
    rcases Finset.mem_image.mp hD with ⟨d, -, rfl⟩
    apply Finset.disjoint_left.mpr
    intro v hvC hvD
    obtain ⟨hvCS, hvc⟩ :=
      (mem_deletionComponentVertices G S c v).mp (by simpa [support] using hvC)
    obtain ⟨hvDS, hvd⟩ :=
      (mem_deletionComponentVertices G S d v).mp (by simpa [support] using hvD)
    have hcd : c = d := hvc.symm.trans hvd
    have : support c = support d := by rw [hcd]
    exact hCD (by simpa using this)
  · intro C hC D hD hCD x hxC y hyD hadj
    rcases Finset.mem_image.mp hC with ⟨c, -, rfl⟩
    rcases Finset.mem_image.mp hD with ⟨d, -, rfl⟩
    obtain ⟨hxS, hxc⟩ :=
      (mem_deletionComponentVertices G S c x).mp (by simpa [support] using hxC)
    obtain ⟨hyS, hyd⟩ :=
      (mem_deletionComponentVertices G S d y).mp (by simpa [support] using hyD)
    have hadj' : H.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := by simpa [H, deletionGraph] using hadj
    have hcd : c = d :=
      hxc.symm.trans
        ((ConnectedComponent.connectedComponentMk_eq_of_adj (G := H) hadj').trans hyd)
    exact hCD (by simp [hcd])
  · intro C hC x hxC y hyC
    rcases Finset.mem_image.mp hC with ⟨c, -, rfl⟩
    obtain ⟨hxS, hxc⟩ :=
      (mem_deletionComponentVertices G S c x).mp (by simpa [support] using hxC)
    obtain ⟨hyS, hyc⟩ :=
      (mem_deletionComponentVertices G S c y).mp (by simpa [support] using hyC)
    have hreach : H.Reachable ⟨x, hxS⟩ ⟨y, hyS⟩ :=
      (ConnectedComponent.eq (G := H)).mp (hxc.trans hyc.symm)
    have hclosure := (H.reachable_iff_reflTransGen _ _).mp hreach
    exact reflTransGen_map Subtype.val
      (fun a b hadj =>
        ⟨by simpa [H, deletionGraph] using hadj, a.property, b.property⟩)
      hclosure

/-- Component pieces of weight at most half can be grouped into two sides,
    yielding a balanced separator with the original bag as its separator. -/
theorem balancedSeparator_of_components {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (U S : Finset V) (hS : S ⊆ U)
    (F : ComponentsAfterBag G U S)
    (hHalfBound : ∀ C ∈ F.components, 2 * C.card ≤ U.card) :
    ∃ L R : Finset V,
      Disjoint L S ∧ Disjoint L R ∧ Disjoint S R ∧
      L ∪ S ∪ R = U ∧
      (∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y) ∧
      3 * L.card ≤ 2 * U.card ∧ 3 * R.card ≤ 2 * U.card := by
  classical
  have hPair : (F.components : Set (Finset V)).PairwiseDisjoint fun C => C := by
    intro C hC D hD hCD
    exact F.pairwiseDisjoint C hC D hD hCD
  have hCardCover :
      (∑ C ∈ F.components, C.card) = (U \ S).card := by
    calc
      (∑ C ∈ F.components, C.card) = (F.components.biUnion id).card :=
        (Finset.card_biUnion hPair).symm
      _ = (U \ S).card := congrArg Finset.card F.covers
  have hTotal : (∑ C ∈ F.components, C.card) ≤ U.card := by
    rw [hCardCover]
    exact Finset.card_le_card (Finset.sdiff_subset)
  obtain ⟨leftParts, rightParts, hPartDisjoint, hPartUnion,
      hLeftWeight, hRightWeight⟩ :=
    exists_two_thirds_partition F.components Finset.card U.card hTotal hHalfBound
  have hLeftPartsSub : leftParts ⊆ F.components := by
    intro C hC
    rw [← hPartUnion]
    exact Finset.mem_union.mpr (Or.inl hC)
  have hRightPartsSub : rightParts ⊆ F.components := by
    intro C hC
    rw [← hPartUnion]
    exact Finset.mem_union.mpr (Or.inr hC)
  let L := leftParts.biUnion id
  let R := rightParts.biUnion id
  have hLSub : L ⊆ U \ S := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
    exact F.subset C (hLeftPartsSub hC) hxC
  have hRSub : R ⊆ U \ S := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
    exact F.subset C (hRightPartsSub hC) hxC
  have hLRSplit : L ∪ R = U \ S := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
        exact F.subset C (hLeftPartsSub hC) hxC
      · rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
        exact F.subset C (hRightPartsSub hC) hxC
    · intro hx
      rw [← F.covers] at hx
      rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
      have hCsplit : C ∈ leftParts ∨ C ∈ rightParts := by
        rw [← hPartUnion] at hC
        exact Finset.mem_union.mp hC
      rcases hCsplit with hC | hC
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨C, hC, hxC⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨C, hC, hxC⟩))
  have hLRDisjoint : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x hxL hxR
    rcases Finset.mem_biUnion.mp hxL with ⟨C, hC, hxC⟩
    rcases Finset.mem_biUnion.mp hxR with ⟨D, hD, hxD⟩
    by_cases hCD : C = D
    · subst D
      exact (Finset.disjoint_left.mp hPartDisjoint hC) hD
    ·       exact (Finset.disjoint_left.mp
        (F.pairwiseDisjoint C (hLeftPartsSub hC) D (hRightPartsSub hD) hCD) hxC) hxD
  have hNoCross : ∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y := by
    intro x hx y hy hadj
    rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
    rcases Finset.mem_biUnion.mp hy with ⟨D, hD, hyD⟩
    have hCD : C ≠ D := by
      intro h
      subst D
      exact (Finset.disjoint_left.mp hPartDisjoint hC) hD
    exact F.noCrossEdge C (hLeftPartsSub hC) D (hRightPartsSub hD)
      hCD x hxC y hyD hadj
  have hLCard : 3 * L.card ≤ 2 * U.card := by
    have hCard : L.card ≤ ∑ C ∈ leftParts, C.card := by
      dsimp [L]
      exact Finset.card_biUnion_le
    omega
  have hRCard : 3 * R.card ≤ 2 * U.card := by
    have hCard : R.card ≤ ∑ C ∈ rightParts, C.card := by
      dsimp [R]
      exact Finset.card_biUnion_le
    omega
  have hUnion : L ∪ S ∪ R = U := by
    calc
      L ∪ S ∪ R = (L ∪ R) ∪ S := by ext x; simp [or_left_comm, or_comm]
      _ = (U \ S) ∪ S := by rw [hLRSplit]
      _ = U := Finset.sdiff_union_of_subset hS
  have hLS : Disjoint L S := by
    apply Finset.disjoint_left.mpr
    intro x hxL hxS
    exact (Finset.mem_sdiff.mp (hLSub hxL)).2 hxS
  have hSR : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro x hxS hxR
    exact (Finset.mem_sdiff.mp (hRSub hxR)).2 hxS
  exact ⟨L, R, hLS, hLRDisjoint, hSR, hUnion, hNoCross, hLCard, hRCard⟩


/-- Moving across a tree edge changes distances by -1 on the chosen branch and
    +1 off it; summing gives the exact potential difference identity. -/
theorem treePotential_edge_identity (G : SimpleGraph V) (hG : G.IsTree)
    (weight : V → ℕ) {t u : V} (hadj : G.Adj t u) :
    treePotential G weight u + 2 * edgeBranchWeight G weight t u =
      treePotential G weight t + totalTreeWeight weight := by
  classical
  unfold treePotential edgeBranchWeight totalTreeWeight
  calc
    (∑ v, weight v * G.dist u v) + 2 * (∑ v, if G.dist u v < G.dist t v then weight v else 0) =
        ∑ v, (weight v * G.dist u v +
          2 * (if G.dist u v < G.dist t v then weight v else 0)) := by
            rw [Finset.mul_sum, Finset.sum_add_distrib]
    _ = ∑ v, (weight v * G.dist t v + weight v) := by
      apply Finset.sum_congr rfl
      intro v hv
      have hdist : G.dist t v = G.dist u v + 1 ∨ G.dist u v = G.dist t v + 1 := by
        simpa only [G.dist_comm] using hG.dist_eq_dist_add_one_of_adj v hadj
      by_cases hbranch : G.dist u v < G.dist t v
      · have hd : G.dist t v = G.dist u v + 1 := by
          rcases hdist with h | h
          · exact h
          · omega
        simp [hd, Nat.mul_add, two_mul, Nat.add_assoc]
      · have hd : G.dist u v = G.dist t v + 1 := by
          rcases hdist with h | h
          · omega
          · exact h
        simp [hd, Nat.mul_add]
    _ = (∑ v, weight v * G.dist t v) + ∑ v, weight v := by
      simp [Finset.sum_add_distrib]

/-- A node minimizing weighted distance potential has no incident branch with
    more than half of the total weight. -/
theorem exists_weighted_tree_centroid (G : SimpleGraph V) (hG : G.IsTree)
    (weight : V → ℕ) :
    ∃ t, ∀ u, G.Adj t u →
      2 * edgeBranchWeight G weight t u ≤ totalTreeWeight weight := by
  classical
  obtain ⟨t, ht, hmin⟩ :=
    Finset.exists_min_image Finset.univ (treePotential G weight)
      ⟨hG.connected.nonempty.some, Finset.mem_univ _⟩
  refine ⟨t, ?_⟩
  intro u hadj
  by_contra hnot
  have hstep := treePotential_edge_identity G hG weight hadj
  have hlt : treePotential G weight u < treePotential G weight t := by omega
  have hmin' := hmin u (Finset.mem_univ u)
  omega

/-- A distance-side label cannot switch from true to false across an edge
    disjoint from the root. The two shortest routes to `p` would otherwise
    contradict uniqueness of paths in the tree. -/
theorem treeBranchFlipImpossible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsTree) {root u p q : V}
    (hrootu : G.Adj root u) (hpq : G.Adj p q)
    (hp : p ≠ root) (hq : q ≠ root)
    (hpBranch : G.dist u p < G.dist root p)
    (hqBranch : ¬ G.dist u q < G.dist root q) : False := by
  have hRootP := hG.dist_eq_dist_add_one_of_adj p hrootu
  have hRootQ := hG.dist_eq_dist_add_one_of_adj q hrootu
  have hRootPQ := hG.dist_eq_dist_add_one_of_adj root hpq
  have hUPQ := hG.dist_eq_dist_add_one_of_adj u hpq
  have hRootP' : G.dist root p = G.dist u p + 1 ∨
      G.dist u p = G.dist root p + 1 := by
    simpa only [G.dist_comm] using hRootP
  have hRootQ' : G.dist root q = G.dist u q + 1 ∨
      G.dist u q = G.dist root q + 1 := by
    simpa only [G.dist_comm] using hRootQ
  have hRootPQ' : G.dist root p = G.dist root q + 1 ∨
      G.dist root q = G.dist root p + 1 := by
    simpa only [G.dist_comm] using hRootPQ
  have hUPQ' : G.dist u p = G.dist u q + 1 ∨
      G.dist u q = G.dist u p + 1 := by
    simpa only [G.dist_comm] using hUPQ
  have hRP : G.dist root p = G.dist u p + 1 := by omega
  have hRQ : G.dist u q = G.dist root q + 1 := by omega
  have hRPQ : G.dist root p = G.dist root q + 1 := by omega
  have hUPQ : G.dist u q = G.dist u p + 1 := by omega
  have hCycleDistances :
      G.dist root p = G.dist root q + 1 ∧
      G.dist u p = G.dist root q ∧
      G.dist u q = G.dist root q + 1 := by omega
  obtain ⟨pPath, _, hpLength⟩ :=
    (hG.connected u p).exists_path_of_dist
  obtain ⟨qPath, hqPath, hqLength⟩ :=
    (hG.connected root q).exists_path_of_dist
  let viaU : G.Walk root p := .cons hrootu pPath
  let viaQ : G.Walk root p := qPath.concat hpq.symm
  have hViaULength : viaU.length = G.dist root p := by
    simp [viaU, hpLength, hRP]
  have hViaQLength : viaQ.length = G.dist root p := by
    simp [viaQ, hqLength, hRPQ]
  have hViaUPath : viaU.IsPath := viaU.isPath_of_length_eq_dist hViaULength
  have hViaQPath : viaQ.IsPath := viaQ.isPath_of_length_eq_dist hViaQLength
  have hEqual : viaU = viaQ :=
    (hG.existsUnique_path root p).unique hViaUPath hViaQPath
  have huViaU : u ∈ viaU.support := by simp [viaU]
  have huViaQ : u ∈ viaQ.support := by rw [← hEqual]; exact huViaU
  have huNotP : u ≠ p := by
    intro h
    subst p
    have hUU : G.dist u u = 0 := by simp
    have hzero : G.dist root q = 0 := by omega
    exact hq ((hG.connected root q).dist_eq_zero_iff.mp hzero).symm
  have huConcat : u ∈ qPath.support ++ [p] := by
    simpa [viaQ] using huViaQ
  have huQPath : u ∈ qPath.support := by
    rcases List.mem_append.mp huConcat with h | h
    · exact h
    · simp at h
      exact (huNotP h).elim
  have huQSnd : u = qPath.snd :=
    hG.isAcyclic.eq_snd_of_adj_start hqPath hrootu huQPath
  have hTailDist : G.dist u q ≤ qPath.tail.length := by
    simpa [huQSnd] using (G.dist_le qPath.tail)
  have hTailLength : qPath.tail.length + 1 = G.dist root q := by
    have hne : ¬ qPath.Nil := by
      intro hnil
      have hlen : qPath.length = 0 := by simp [hnil]
      have hpos : 0 < G.dist root q :=
        hG.connected.pos_dist_of_ne (Ne.symm hq)
      omega
    rw [qPath.length_tail_add_one hne]
    exact hqLength
  omega

/-- A tree path cannot cross from the `u`-side to the opposite side of the
    root edge on an edge whose endpoints both avoid the root. -/
theorem treeBranchStable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsTree) {root u p q : V}
    (hrootu : G.Adj root u) (hpq : G.Adj p q)
    (hp : p ≠ root) (hq : q ≠ root) :
    decide (G.dist u p < G.dist root p) =
      decide (G.dist u q < G.dist root q) := by
  by_cases hpBranch : G.dist u p < G.dist root p
  · by_cases hqBranch : G.dist u q < G.dist root q
    · simp [hpBranch, hqBranch]
    · exact False.elim (treeBranchFlipImpossible G hG hrootu hpq hp hq
        hpBranch hqBranch)
  · by_cases hqBranch : G.dist u q < G.dist root q
    · exact False.elim (treeBranchFlipImpossible G hG hrootu hpq.symm hq hp
        hqBranch hpBranch)
    · simp [hpBranch, hqBranch]
def OccurrenceStep {T V : Type*} (TreeAdj : T → T → Prop)
    (occurs : V → T → Prop) (x : V) (a b : T) : Prop :=
  TreeAdj a b ∧ occurs x a ∧ occurs x b

/-- Consecutive occurrence bags away from the centroid stay on the same
    distance-side of the centroid edge. -/
theorem branchLabel_constant_on_occurrence_path {T V : Type*}
    (TreeAdj : T → T → Prop) (occurs : V → T → Prop) (x : V)
    (label : T → Bool) {a b : T}
    (hStable : ∀ ⦃p q⦄, TreeAdj p q → occurs x p → occurs x q →
      label p = label q)
    (hpath : Relation.ReflTransGen (OccurrenceStep TreeAdj occurs x) a b) :
    label a = label b := by
  have hstep : ∀ ⦃p q⦄, OccurrenceStep TreeAdj occurs x p q →
      label p = label q := by
    intro p q hpq
    exact hStable hpq.1 hpq.2.1 hpq.2.2
  induction hpath using Relation.ReflTransGen.trans_induction_on with
  | refl _ => rfl
  | single hpq => exact hstep hpq
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Running intersection plus edge coverage places the representatives of
    adjacent input vertices outside the bag in the same tree branch. -/
theorem adjacent_representatives_same_branch {T V : Type*} [DecidableEq V]
    (TreeAdj : T → T → Prop) (InputAdj : V → V → Prop)
    (bag : Finset V) (occurs : V → T → Prop) (rep : V → T)
    (root : T) (label : T → Bool)
    (occurs_iff_bag : ∀ x, occurs x root ↔ x ∈ bag)
    (representative_occurs : ∀ x, x ∉ bag → occurs x (rep x))
    (runningIntersection : ∀ x a b, occurs x a → occurs x b →
      Relation.ReflTransGen (OccurrenceStep TreeAdj occurs x) a b)
    (edgeCovered : ∀ x y, InputAdj x y → ∃ z, occurs x z ∧ occurs y z)
    (treeBranchStable : ∀ x, x ∉ bag → ∀ ⦃p q⦄, TreeAdj p q →
      occurs x p → occurs x q → label p = label q)
    {x y : V} (hxy : InputAdj x y) (hx : x ∉ bag) (hy : y ∉ bag) :
    label (rep x) = label (rep y) := by
  obtain ⟨z, hxz, hyz⟩ := edgeCovered x y hxy
  have hNotRootX : ∀ ⦃a⦄, occurs x a → a ≠ root := by
    intro a ha hEq
    exact hx ((occurs_iff_bag x).mp (hEq ▸ ha))
  have hNotRootY : ∀ ⦃a⦄, occurs y a → a ≠ root := by
    intro a ha hEq
    exact hy ((occurs_iff_bag y).mp (hEq ▸ ha))
  have hStableX : ∀ ⦃p q⦄, TreeAdj p q → occurs x p → occurs x q →
      label p = label q := by
    intro p q hpq hp hq
    exact treeBranchStable x hx hpq hp hq
  have hStableY : ∀ ⦃p q⦄, TreeAdj p q → occurs y p → occurs y q →
      label p = label q := by
    intro p q hpq hp hq
    exact treeBranchStable y hy hpq hp hq
  have hxpath := runningIntersection x (rep x) z
    (representative_occurs x hx) hxz
  have hypath := runningIntersection y (rep y) z
    (representative_occurs y hy) hyz
  have hxlabel := branchLabel_constant_on_occurrence_path
    TreeAdj occurs x label hStableX hxpath
  have hylabel := branchLabel_constant_on_occurrence_path
    TreeAdj occurs y label hStableY hypath
  exact hxlabel.trans hylabel.symm

/-- Every input-graph component after deleting the bag has representatives
    in a single tree branch. -/
theorem component_representatives_same_branch {T V : Type*} [DecidableEq V]
    (TreeAdj : T → T → Prop) (InputAdj : V → V → Prop)
    (bag : Finset V) (occurs : V → T → Prop) (rep : V → T)
    (root : T) (label : T → Bool)
    (occurs_iff_bag : ∀ x, occurs x root ↔ x ∈ bag)
    (representative_occurs : ∀ x, x ∉ bag → occurs x (rep x))
    (runningIntersection : ∀ x a b, occurs x a → occurs x b →
      Relation.ReflTransGen (OccurrenceStep TreeAdj occurs x) a b)
    (edgeCovered : ∀ x y, InputAdj x y → ∃ z, occurs x z ∧ occurs y z)
    (treeBranchStable : ∀ x, x ∉ bag → ∀ ⦃p q⦄, TreeAdj p q →
      occurs x p → occurs x q → label p = label q)
    {x y : V}
    (path : Relation.ReflTransGen (fun p q =>
      InputAdj p q ∧ p ∉ bag ∧ q ∉ bag) x y) :
    label (rep x) = label (rep y) := by
  induction path using Relation.ReflTransGen.trans_induction_on with
  | refl _ => rfl
  | single hadj =>
      exact adjacent_representatives_same_branch TreeAdj InputAdj bag occurs rep
        root label occurs_iff_bag representative_occurs runningIntersection
        edgeCovered treeBranchStable hadj.1 hadj.2.1 hadj.2.2
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Choose a bag containing each graph vertex. -/
noncomputable def FiniteTreeDecomposition.representative
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {T : Type*}
    [Fintype T] [DecidableEq T] (D : FiniteTreeDecomposition G T) (v : V) : T :=
  Classical.choose (D.coversVertices v)

theorem FiniteTreeDecomposition.representative_mem
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} {T : Type*}
    [Fintype T] [DecidableEq T] (D : FiniteTreeDecomposition G T) (v : V) :
    v ∈ D.bags (D.representative v) :=
  Classical.choose_spec (D.coversVertices v)

noncomputable def FiniteTreeDecomposition.representativeWeight
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Type*}
    [Fintype T] [DecidableEq T] (D : FiniteTreeDecomposition G T) (t : T) : ℕ :=
  (Finset.univ.filter (fun v => D.representative v = t)).card

theorem FiniteTreeDecomposition.representativeWeight_total
    {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    {G : SimpleGraph V} (D : FiniteTreeDecomposition G T) :
    totalTreeWeight D.representativeWeight = Fintype.card V := by
  classical
  unfold totalTreeWeight FiniteTreeDecomposition.representativeWeight
  have h := Finset.card_eq_sum_card_fiberwise
    (f := D.representative) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

noncomputable def FiniteTreeDecomposition.branchVertices
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {T : Type*}
    [Fintype T] [DecidableEq T] (D : FiniteTreeDecomposition G T)
    (root u : T) : Finset V :=
  Finset.univ.filter (fun v =>
    D.tree.dist u (D.representative v) < D.tree.dist root (D.representative v))

theorem FiniteTreeDecomposition.edgeBranchWeight_eq_card
    {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    {G : SimpleGraph V} (D : FiniteTreeDecomposition G T) (root u : T) :
    edgeBranchWeight D.tree D.representativeWeight root u =
      (D.branchVertices root u).card := by
  classical
  let nodes := Finset.univ.filter (fun t : T =>
    D.tree.dist u t < D.tree.dist root t)
  have hMaps : (D.branchVertices root u : Set V).MapsTo D.representative nodes := by
    intro v hv
    have hBranch : D.tree.dist u (D.representative v) <
        D.tree.dist root (D.representative v) := by
      simpa [FiniteTreeDecomposition.branchVertices] using hv
    simp [nodes, hBranch]
  have hCard := Finset.card_eq_sum_card_fiberwise
    (f := D.representative) (s := D.branchVertices root u) (t := nodes) hMaps
  have hFiber : ∀ t ∈ nodes,
      ((D.branchVertices root u).filter (fun v => D.representative v = t)).card =
        D.representativeWeight t := by
    intro t ht
    apply congrArg Finset.card
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact h.2
    · intro hEq
      subst t
      have hBranch : D.tree.dist u (D.representative v) <
          D.tree.dist root (D.representative v) := (Finset.mem_filter.mp ht).2
      have hvBranch : v ∈ D.branchVertices root u := by
        change v ∈ Finset.univ.filter
          (fun x => D.tree.dist u (D.representative x) <
            D.tree.dist root (D.representative x))
        simp [hBranch]
      exact ⟨hvBranch, rfl⟩
  calc
    edgeBranchWeight D.tree D.representativeWeight root u =
        ∑ t ∈ nodes, D.representativeWeight t := by
          simp [edgeBranchWeight, nodes, Finset.sum_filter]
    _ = (D.branchVertices root u).card := by
          rw [hCard]
          apply Finset.sum_congr rfl
          intro t ht
          exact (hFiber t ht).symm


/-- Instantiation of the branch argument to a genuine finite tree
    decomposition: every input component after deleting a bag has all
    representatives on one side of any incident decomposition-tree edge. -/
theorem decomposition_component_representatives_same_branch
    {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    {G : SimpleGraph V} (D : FiniteTreeDecomposition G T)
    {root u : T} (hrootu : D.tree.Adj root u)
    {x y : V}
    (path : Relation.ReflTransGen
      (fun p q => G.Adj p q ∧ p ∉ D.bags root ∧ q ∉ D.bags root) x y) :
    decide (D.tree.dist u (D.representative x) <
      D.tree.dist root (D.representative x)) =
    decide (D.tree.dist u (D.representative y) <
      D.tree.dist root (D.representative y)) := by
  apply component_representatives_same_branch
    D.tree.Adj G.Adj (D.bags root) (fun v t => v ∈ D.bags t)
    D.representative root
    (fun t => decide (D.tree.dist u t < D.tree.dist root t))
  · intro v
    rfl
  · intro v hv
    exact D.representative_mem v
  · exact D.runningIntersection
  · intro a b hab
    exact D.coversEdges hab
  · intro v hv p q hpq hpOcc hqOcc
    apply treeBranchStable D.tree D.isTree hrootu hpq
    · intro h
      subst p
      exact (hv hpOcc).elim
    · intro h
      subst q
      exact (hv hqOcc).elim
  · exact path

/-- Every nonempty component outside a centroid bag is charged entirely to a
    single distance-side; that side has at most half of the total vertex mass. -/
theorem component_half_bound_of_tree_centroid
    {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    {G : SimpleGraph V} (D : FiniteTreeDecomposition G T)
    (root : T) (F : ComponentsAfterBag G Finset.univ (D.bags root))
    (hCentroid : ∀ u, D.tree.Adj root u →
      2 * edgeBranchWeight D.tree D.representativeWeight root u ≤
        totalTreeWeight D.representativeWeight) :
    ∀ C ∈ F.components, 2 * C.card ≤ Fintype.card V := by
  classical
  intro C hC
  by_cases hNonempty : C.Nonempty
  · let x := Classical.choose hNonempty
    have hxC : x ∈ C := Classical.choose_spec hNonempty
    have hxOutside : x ∉ D.bags root := by
      intro hxBag
      have hxRest := F.subset C hC hxC
      exact (Finset.mem_sdiff.mp hxRest).2 hxBag
    have hRepOutside : D.representative x ≠ root := by
      intro hEq
      apply hxOutside
      have hxRep := D.representative_mem x
      rw [hEq] at hxRep
      exact hxRep
    obtain ⟨p, hpPath, hpLength⟩ :=
      (D.isTree.connected root (D.representative x)).exists_path_of_dist
    have hPos : 0 < D.tree.dist root (D.representative x) :=
      (D.isTree.connected root (D.representative x)).pos_dist_of_ne hRepOutside.symm
    have hpNonNil : ¬ p.Nil := by
      intro hnil
      have hZero : p.length = 0 := by simp [hnil]
      omega
    let u := p.snd
    have hRootAdj : D.tree.Adj root u := by
      simpa [u] using p.adj_snd hpNonNil
    have hTailLength : p.tail.length + 1 =
        D.tree.dist root (D.representative x) := by
      rw [p.length_tail_add_one hpNonNil]
      exact hpLength
    have hRepBranch : D.tree.dist u (D.representative x) <
        D.tree.dist root (D.representative x) := by
      have hDist := D.tree.dist_le p.tail
      change D.tree.dist u (D.representative x) ≤ p.tail.length at hDist
      omega
    have hBranchBound := hCentroid u hRootAdj
    have hBranchCard := D.edgeBranchWeight_eq_card root u
    have hTotal := D.representativeWeight_total
    have hComponentSub : C ⊆ D.branchVertices root u := by
      intro y hy
      have hyOutside : y ∉ D.bags root := by
        intro hyBag
        have hyRest := F.subset C hC hy
        exact (Finset.mem_sdiff.mp hyRest).2 hyBag
      have hPath := F.connected C hC x hxC y hy
      have hLabelEq := decomposition_component_representatives_same_branch
        D hRootAdj hPath
      have hLabelX : decide
          (D.tree.dist u (D.representative x) <
            D.tree.dist root (D.representative x)) = true := by
        simp [hRepBranch]
      have hLabelY : decide
          (D.tree.dist u (D.representative y) <
            D.tree.dist root (D.representative y)) = true := by
        rw [← hLabelEq]
        exact hLabelX
      have hyBranch : D.tree.dist u (D.representative y) <
          D.tree.dist root (D.representative y) :=
        of_decide_eq_true hLabelY
      simp [FiniteTreeDecomposition.branchVertices, hyBranch]
    have hCard := Finset.card_le_card hComponentSub
    omega
  · have hEmpty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNonempty
    simp [hEmpty]

/-- A finite graph tree decomposition has a bag whose deletion admits a
    balanced separation with each side at most two thirds of the vertices. -/
theorem exists_balanced_separator_of_tree_decomposition
    {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    {G : SimpleGraph V} (D : FiniteTreeDecomposition G T) :
    ∃ root : T, ∃ L R : Finset V,
      Disjoint L (D.bags root) ∧ Disjoint L R ∧
      Disjoint (D.bags root) R ∧
      L ∪ D.bags root ∪ R = Finset.univ ∧
      (∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y) ∧
      3 * L.card ≤ 2 * Fintype.card V ∧
      3 * R.card ≤ 2 * Fintype.card V ∧
      (D.bags root).card ≤ D.width + 1 := by
  classical
  obtain ⟨root, hCentroid⟩ :=
    exists_weighted_tree_centroid D.tree D.isTree D.representativeWeight
  obtain ⟨L, R, hLS, hLR, hSR, hUnion, hNoCross, hLBound, hRBound⟩ :=
    balancedSeparator_of_components G Finset.univ (D.bags root) (by simp)
      (actualComponentsAfterBag G (D.bags root))
      (component_half_bound_of_tree_centroid D root
        (actualComponentsAfterBag G (D.bags root)) hCentroid)
  exact ⟨root, L, R, hLS, hLR, hSR, hUnion, hNoCross, hLBound, hRBound,
    D.bag_bound root⟩

#print axioms actualComponentsAfterBag
#print axioms exists_two_thirds_partition
#print axioms balancedSeparator_of_components
#print axioms component_half_bound_of_tree_centroid
#print axioms exists_balanced_separator_of_tree_decomposition
#print axioms FiniteTreeDecomposition.representativeWeight_total
#print axioms FiniteTreeDecomposition.edgeBranchWeight_eq_card
#print axioms treeBranchFlipImpossible
#print axioms treeBranchStable
#print axioms decomposition_component_representatives_same_branch
#print axioms adjacent_representatives_same_branch
#print axioms component_representatives_same_branch

#print axioms treePotential_edge_identity
#print axioms exists_weighted_tree_centroid

end TreewidthEncoding

theorem solution
    {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    (G : SimpleGraph V) (D : TreewidthEncoding.FiniteTreeDecomposition G T) :
    ∃ root : T, ∃ L R : Finset V,
      Disjoint L (D.bags root) ∧ Disjoint L R ∧
      Disjoint (D.bags root) R ∧
      L ∪ D.bags root ∪ R = Finset.univ ∧
      (∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y) ∧
      3 * L.card ≤ 2 * Fintype.card V ∧
      3 * R.card ≤ 2 * Fintype.card V ∧
      (D.bags root).card ≤ D.width + 1 :=
  TreewidthEncoding.exists_balanced_separator_of_tree_decomposition D

#print axioms solution
