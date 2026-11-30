-- Prove2me | solution 1 for CountingLinExt33.lemma_6_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T10:43:20.225831+00:00
-- url     : https://prove2.me/submissions/54b75724-07c5-4ddc-bb51-0c35f7271aef

import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33 CountingLinExt33.Main

namespace CLEDPAudit

private theorem mem_graphNeighbors {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {v : Fin n} :
    v ∈ graphNeighbors G S ↔ ∃ u ∈ S, G.Adj u v := by
  classical
  simp [graphNeighbors]

private noncomputable def deficiency {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : ℤ :=
  (S.card : ℤ) - 5 * (graphNeighbors G S).card

private theorem max_deficiency_disjoint {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (hmax : ∀ S, deficiency G S ≤ deficiency G B) :
    Disjoint B (graphNeighbors G B) := by
  classical
  by_contra hnd
  let R := graphNeighbors G B
  let D := B ∩ R
  let I := B \ D
  have hDpos : 0 < D.card := by
    apply Finset.card_pos.mpr
    by_contra hn
    exact hnd (Finset.disjoint_left.mpr fun v hvB hvR => hn ⟨v, Finset.mem_inter.mpr ⟨hvB,hvR⟩⟩)
  have hDB : D ⊆ B := Finset.inter_subset_left
  have hDR : D ⊆ R := Finset.inter_subset_right
  have hIcard : I.card + D.card = B.card := Finset.card_sdiff_add_card_eq_card hDB
  have hRcard : (R \ D).card + D.card = R.card := Finset.card_sdiff_add_card_eq_card hDR
  have hsubset : graphNeighbors G I ⊆ R \ D := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := mem_graphNeighbors.mp hv
    obtain ⟨huB, huD⟩ := Finset.mem_sdiff.mp hu
    refine Finset.mem_sdiff.mpr ⟨mem_graphNeighbors.mpr ⟨u, huB, huv⟩, ?_⟩
    intro hvD
    have hvB : v ∈ B := hDB hvD
    have huR : u ∈ R := mem_graphNeighbors.mpr ⟨v, hvB, huv.symm⟩
    exact huD (Finset.mem_inter.mpr ⟨huB,huR⟩)
  have hNcard := Finset.card_le_card hsubset
  have hc := hmax I
  unfold deficiency at hc
  change (I.card : ℤ) - 5 * (graphNeighbors G I).card ≤ (B.card : ℤ) - 5 * R.card at hc
  omega

private theorem max_deficiency_expansion {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (hmax : ∀ S, deficiency G S ≤ deficiency G B)
    (S : Finset (Fin n))
    (hS : S ⊆ Finset.univ \ (B ∪ graphNeighbors G B)) :
    S.card ≤ 5 * ((Finset.univ \ (B ∪ graphNeighbors G B)) ∩ graphNeighbors G S).card := by
  classical
  let R := graphNeighbors G B
  let C := Finset.univ \ (B ∪ R)
  change S ⊆ C at hS
  change S.card ≤ 5 * (C ∩ graphNeighbors G S).card
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun x hxB hxC =>
    (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_left _ hxB)
  have hRC : Disjoint R C := Finset.disjoint_left.mpr fun x hxR hxC =>
    (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_right _ hxR)
  have hNc : graphNeighbors G (B ∪ S) = R ∪ (C ∩ graphNeighbors G S) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, hux⟩ := mem_graphNeighbors.mp hx
      rcases Finset.mem_union.mp hu with huB | huS
      · exact Finset.mem_union_left _ (mem_graphNeighbors.mpr ⟨u,huB,hux⟩)
      · by_cases hxR : x ∈ R
        · exact Finset.mem_union_left _ hxR
        · have hxB : x ∉ B := by
            intro hxB
            have huR : u ∈ R := mem_graphNeighbors.mpr ⟨x,hxB,hux.symm⟩
            exact (Finset.disjoint_left.mp hRC) huR (hS huS)
          have hxC : x ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxB,hxR]⟩
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨hxC, mem_graphNeighbors.mpr ⟨u,huS,hux⟩⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hxR | hxC
      · obtain ⟨u,hu,hux⟩ := mem_graphNeighbors.mp hxR
        exact mem_graphNeighbors.mpr ⟨u,Finset.mem_union_left _ hu,hux⟩
      · obtain ⟨u,hu,hux⟩ := mem_graphNeighbors.mp (Finset.mem_inter.mp hxC).2
        exact mem_graphNeighbors.mpr ⟨u,Finset.mem_union_right _ hu,hux⟩
  have hBS : Disjoint B S := hBC.mono_right hS
  have hNdis : Disjoint R (C ∩ graphNeighbors G S) := hRC.mono_right Finset.inter_subset_left
  have hcmp := hmax (B ∪ S)
  unfold deficiency at hcmp
  rw [hNc, Finset.card_union_of_disjoint hBS, Finset.card_union_of_disjoint hNdis] at hcmp
  change (B.card + S.card : ℕ) - (5 * (R.card + (C ∩ graphNeighbors G S).card) : ℤ) ≤
    (B.card : ℤ) - 5 * (R.card : ℤ) at hcmp
  omega

private theorem starMap_of_expansion {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Finset (Fin n))
    (hexpand : ∀ U ⊆ C, U.card ≤ 5 * (C ∩ graphNeighbors G U).card) :
    ∃ f : Fin n → Fin n, IsStarMap G C f := by
  classical
  let adjSlots (x : C) : Finset (Fin n × Fin 5) :=
    (C.filter (fun y => G.Adj x.val y)) ×ˢ Finset.univ
  have hHall (T : Finset C) : T.card ≤ (T.biUnion adjSlots).card := by
    let lift : C ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    let U := T.map lift
    have hUC : U ⊆ C := by
      intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
      exact y.property
    have hT : T.biUnion adjSlots = (C ∩ graphNeighbors G U) ×ˢ (Finset.univ : Finset (Fin 5)) := by
      ext z
      constructor
      · intro hz
        obtain ⟨x,hx,hxz⟩ := Finset.mem_biUnion.mp hz
        have ⟨hmem,hslot⟩ := Finset.mem_product.mp hxz
        obtain ⟨hzC,hxzAdj⟩ := Finset.mem_filter.mp hmem
        have hxU : x.val ∈ U := Finset.mem_map.mpr ⟨x,hx,rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr
          ⟨hzC,mem_graphNeighbors.mpr ⟨x.val,hxU,hxzAdj⟩⟩,hslot⟩
      · intro hz
        have ⟨hmem,hslot⟩ := Finset.mem_product.mp hz
        obtain ⟨hzC,hzN⟩ := Finset.mem_inter.mp hmem
        obtain ⟨u,hu,huz⟩ := mem_graphNeighbors.mp hzN
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
        exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hzC,huz⟩, hslot⟩⟩
    rw [hT, Finset.card_product]
    have hc := hexpand U hUC
    simpa [U, mul_comm] using hc
  obtain ⟨matching, hinjective, hselected⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' adjSlots).mp hHall
  let f (v : Fin n) : Fin n := if hv : v ∈ C then (matching ⟨v,hv⟩).1 else v
  have hf {v : Fin n} (hv : v ∈ C) : f v = (matching ⟨v,hv⟩).1 := by simp [f,hv]
  refine ⟨f, ?_, ?_⟩
  · intro v hv
    have hm := (Finset.mem_filter.mp (Finset.mem_product.mp (hselected ⟨v,hv⟩)).1)
    rw [hf hv]
    exact ⟨hm.1,hm.2,hm.2.ne'⟩
  · intro u _
    let fibre := C.filter (fun v => f v = u)
    let slot (v : fibre) : Fin 5 := (matching ⟨v.val,(Finset.mem_filter.mp v.property).1⟩).2
    have hslot : Function.Injective slot := by
      intro v w he
      have hv := Finset.mem_filter.mp v.property
      have hw := Finset.mem_filter.mp w.property
      have hfv := hf hv.1
      have hfw := hf hw.1
      have hprod : matching ⟨v.val,hv.1⟩ = matching ⟨w.val,hw.1⟩ := by
        apply Prod.ext
        · exact hfv.symm.trans (hv.2.trans (hw.2.symm.trans hfw))
        · exact he
      exact Subtype.ext (congrArg (fun x : C => x.val) (hinjective hprod))
    have hcard := Fintype.card_le_of_injective slot hslot
    rw [Fintype.card_coe, Fintype.card_fin] at hcard
    exact hcard

/-- The existence portion of Oka's Lemma 6 via maximum deficiency and Hall. -/
theorem lemma_6_decomposition (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (B R C : Finset (Fin n)) (f : Fin n → Fin n), IsFlowDecomposition G B R C f := by
  classical
  obtain ⟨B, _, hmax0⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Finset (Fin n))) (deficiency G) ⟨∅,Finset.mem_univ _⟩
  have hmax (S : Finset (Fin n)) := hmax0 S (Finset.mem_univ _)
  let R := graphNeighbors G B
  let C := Finset.univ \ (B ∪ R)
  have hBR : Disjoint B R := max_deficiency_disjoint G B hmax
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun x hxB hxC =>
    (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_left _ hxB)
  have hRC : Disjoint R C := Finset.disjoint_left.mpr fun x hxR hxC =>
    (Finset.mem_sdiff.mp hxC).2 (Finset.mem_union_right _ hxR)
  have hcover : B ∪ R ∪ C = Finset.univ := by
    ext x
    simp [C]
  have hind (u : Fin n) (hu : u ∈ B) (v : Fin n) (hv : v ∈ B) : ¬ G.Adj u v :=
    fun h => (Finset.disjoint_left.mp hBR) hv (mem_graphNeighbors.mpr ⟨u,hu,h⟩)
  have hcard : 5 * R.card ≤ B.card := by
    have hempty : graphNeighbors G (∅ : Finset (Fin n)) = ∅ := by
      ext x
      simp [mem_graphNeighbors]
    have h := hmax ∅
    unfold deficiency at h
    rw [hempty, Finset.card_empty] at h
    change (0 : ℤ) - 5 * 0 ≤ (B.card : ℤ) - 5 * (R.card : ℤ) at h
    omega
  obtain ⟨f,hf⟩ := starMap_of_expansion G C (max_deficiency_expansion G B hmax)
  exact ⟨B,R,C,f,⟨hBR,hBC,hRC,hcover,hind,rfl,hcard,hf⟩⟩

end CLEDPAudit


theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (B R C : Finset (Fin n)) (f : Fin n → Fin n), IsFlowDecomposition G B R C f :=
  CLEDPAudit.lemma_6_decomposition n G
