-- Prove2me | solution 1 for ssc_d1_lifted_child
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:16.410378+00:00
-- url     : https://prove2.me/submissions/aa151b0d-23f2-41f9-af53-9dc9e42460a9

import Definitions.hex_08.hex_9d.Def_SscRecursiveNetwork
import Theorems.hex_9d.hex_c3.Thm_ssc_d1_retained_ports
import Theorems.hex_2e.hex_6e.Thm_ssc_d1_child_ports


theorem solution {K A R : Type} [Fintype K] [DecidableEq K] [CommRing A] [CommRing R] {a r p : ℕ}
    (G : Ssc.D1.PortNetwork A) (L : Ssc.D1.TileLayout K G.edges a r) (inj : Function.Injective L.place)
    (reduce : A →+* R) (freeze : R → A) (roundTrip : Function.RightInverse freeze reduce)
    (W : Fin G.edges → Fin G.edges → R) (Q : Fin G.edges → L.Addresses → ℕ → R)
    (lv : Fin G.left → Fin r) (rv : Fin G.right → Fin r)
    (lr : ∀ v, ∀ e∈G.leftPort v, L.rowSide e=lv v) (rr : ∀ v, ∀ e∈G.rightPort v, L.colSide e=rv v)
    (g : Fin r) (β : Ssc.D1.ModeCode (L.counts p) p) (Δ : ℕ) (valid : G.Valid Δ) (packetDegree : 2*2^a≤Δ) :
    let H := Ssc.D1.TileLayout.liftedChild G L freeze W Q lv rv lr rr g β
    H.Valid Δ ∧ H.edges=L.edgeCount g ∧ H.left+H.right≤G.left+G.right+Fintype.card K ∧
    reduce H.value=L.childContraction W Q lv rv G.leftPort G.rightPort lr rr
      (Ssc.D1.reduceEntry reduce G.leftEntry) (Ssc.D1.reduceEntry reduce G.rightEntry) g β := by
  classical
  let V := Ssc.D1.TileLayout.OldVertices lv rv g
  let old := (Fintype.equivFin V).symm
  let packet := (Fintype.equivFin K).symm
  have retained := ssc_d1_retained_ports L lv rv G.leftPort G.rightPort lr rr valid.1 valid.2.1 g
  have fresh := ssc_d1_child_ports L inj g
  have count : Fintype.card V ≤ G.left+G.right := by
    change Fintype.card ({v : Fin G.left // lv v=g} ⊕ {v : Fin G.right // rv v=g})≤_
    rw [Fintype.card_sum]
    have l := Fintype.card_le_of_injective (Subtype.val : {v : Fin G.left // lv v=g} → Fin G.left) Subtype.val_injective
    have r := Fintype.card_le_of_injective (Subtype.val : {v : Fin G.right // rv v=g} → Fin G.right) Subtype.val_injective
    simpa only [Fintype.card_fin] using Nat.add_le_add l r
  refine ⟨⟨retained.1,fresh.2.2.1,?_,?_⟩,rfl,Nat.add_le_add_right count _,?_⟩
  · intro i
    change (L.retainedPorts lv rv G.leftPort G.rightPort lr rr g (old i)).length≤Δ
    rcases old i with v|v
    · rw [retained.2.1 v]
      exact valid.2.2.1 v.val
    · rw [retained.2.2 v]
      exact valid.2.2.2 v.val
  · intro i
    exact (fresh.2.1 (packet i)).trans packetDegree
  · unfold Ssc.D1.PortNetwork.value Ssc.D1.TileLayout.childContraction
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro bits _
    rw [map_mul]
    apply congrArg₂ (fun u v : R => u*v)
    · unfold Ssc.D1.vertexProduct
      rw [map_prod,←old.prod_comp]
      apply Finset.prod_congr rfl
      intro i _
      change reduce (Ssc.D1.TileLayout.oldEntry lv rv G.leftEntry G.rightEntry g (old i)
        ((L.retainedPorts lv rv G.leftPort G.rightPort lr rr g (old i)).map bits)) = _
      cases old i <;> rfl
    · unfold Ssc.D1.vertexProduct
      rw [map_prod,←packet.prod_comp]
      apply Finset.prod_congr rfl
      intro k _
      exact roundTrip _
