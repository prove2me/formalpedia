-- Prove2me | solution 1 for ssc_d1_stored_port_forms
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:06.772483+00:00
-- url     : https://prove2.me/submissions/538526be-5dbd-4902-ba54-9f6334bef60a

import Definitions.hex_a7.hex_95.Def_SscPacketStorage
namespace StoredPortProof
private theorem readPackedRow {K : Type} {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (g : Fin r) (i : Fin (Ssc.D1.portsIn L.rowSide g).card) (x : Fin (L.edgeCount g) → Bool) :
    Ssc.D1.groupedRead L.rowSide L.colSide g i (L.childBits g x)=x (finSumFinEquiv (.inl i)) := by
  let bits := (Equiv.sumArrowEquivProdArrow _ _ Bool) ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)) x)
  have split : Ssc.D1.groupBits L.rowSide L.colSide g (L.childBits g x)=bits := (Ssc.D1.groupBits L.rowSide L.colSide g).apply_symm_apply _
  unfold Ssc.D1.groupedRead
  rw [split]
  rfl

private theorem readPackedCol {R K : Type} [CommRing R] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (g : Fin r) (j : Fin n) (belongs : L.colSide j=g) (x : Fin (L.edgeCount g) → Bool) :
    Ssc.D1.columnValue (R:=R) L.rowSide L.colSide g (L.childBits g x) j=
      if x ((L.numberedPorts g).symm (.inr ⟨j,belongs⟩)) then 1 else 0 := by
  let bits := (Equiv.sumArrowEquivProdArrow _ _ Bool) ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)) x)
  have split : Ssc.D1.groupBits L.rowSide L.colSide g (L.childBits g x)=bits := (Ssc.D1.groupBits L.rowSide L.colSide g).apply_symm_apply _
  unfold Ssc.D1.columnValue
  rw [split,Ssc.D1.localBits,dif_pos belongs]
  rfl

end StoredPortProof

theorem solution {K X R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (ops : Ssc.D1.RingCode X) (read : X→R) (correct : ops.Correct read)
    (g : Fin r) (k : K) (args : List Bool) :
    (∀ weight : Fin n→X, read (ops.formAt args (L.portForm ops g k weight))=
      Finset.univ.sum (fun j => read (weight j)*Ssc.D1.columnValue L.rowSide L.colSide g (L.packetCode g k args) j)) ∧
    ∀ j, (args[L.selectorIndex g k j]?).getD false=Ssc.D1.groupedRead L.rowSide L.colSide g j (L.packetCode g k args) := by
  refine ⟨?_,?_⟩
  · intro weight
    let slot := fun j : Fin n => if hg : L.colSide j=g then
      ((L.packetPortList g k).idxOf ((L.numberedPorts g).symm (.inr ⟨j,hg⟩)),weight j) else (0,ops.zero)
    let value := fun j : Fin n => read (weight j)*Ssc.D1.columnValue L.rowSide L.colSide g (L.packetCode g k args) j
    have single (j : Fin n) : (if args[(slot j).1]?.getD false then read (slot j).2 else 0)=value j := by
      by_cases hg : L.colSide j=g
      · have col := StoredPortProof.readPackedCol (R:=R) L g j hg (L.packetWord g k args)
        change Ssc.D1.columnValue L.rowSide L.colSide g (L.packetCode g k args) j=_ at col
        simp only [slot,dif_pos hg,value,col,Ssc.D1.TileLayout.packetWord]
        split <;> simp_all
      · simp [slot,hg,value,Ssc.D1.columnValue,Ssc.D1.localBits,correct.1]
    have fold (js : List (Fin n)) : read (ops.formAt args (js.map slot))=(js.map value).sum := by
      induction js with
      | nil => exact correct.1
      | cons j js ih =>
        simp only [List.map_cons,List.sum_cons,Ssc.D1.RingCode.formAt,List.foldr_cons]
        change read (if _ then ops.add _ (ops.formAt args (js.map slot)) else ops.formAt args (js.map slot))=_
        rw [←single]
        split <;> simp only [correct.2.1,ih,zero_add]
    have fin : ((List.finRange n).map value).sum=Finset.univ.sum value := by
      change ((List.ofFn (id : Fin n → Fin n)).map value).sum=_
      rw [List.map_ofFn]
      exact Fin.sum_ofFn _
    exact (fold (List.finRange n)).trans fin
  · intro j
    exact (StoredPortProof.readPackedRow L g j (L.packetWord g k args)).symm
