-- Prove2me | solution 1 for ssc_d1_reachable_record_provenance
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:17:27.829236+00:00
-- url     : https://prove2.me/submissions/fe225921-f114-4531-afd9-215ec80a52f8

import Definitions.hex_30.hex_40.Def_SscRecordArity
import Theorems.hex_0d.hex_d6.Thm_ssc_d1_packet_storage_size
import Theorems.hex_4d.hex_3f.Thm_ssc_d1_packet_mode_width
import Theorems.hex_03.hex_0a.Thm_ssc_d1_reachable_precision_budget
import Theorems.hex_87.hex_0c.Thm_ssc_d1_packet_birth_budget
import Theorems.hex_55.hex_eb.Thm_ssc_d1_stored_packet_precision
import Theorems.hex_6c.hex_7c.Thm_ssc_d1_accepted_plan
private theorem initialSize (s E prec d k l r : ℕ) :
    l+r+3≤Ssc.D1.VertexRecord.bitBudget s E prec d k (l+r) := by
  change l+r+3≤l+r+3+1+_+_+_
  omega

private theorem birth {K : Type} [Fintype K] [DecidableEq K] {s budget n a groups d k v : ℕ}
    (l r ar : ℕ) (arity : Fin l ⊕ Fin r→ℕ) (L : Ssc.D1.TileLayout K n a groups) (injective : Function.Injective L.place)
    (low : Vector (ZMod (2^v)) (d+1)) (shift : Ssc.D1.Grid a) (point : Ssc.D1.SampleBlock d k v)
    (g : Fin groups) (key : K) (β : Ssc.D1.ModeCode (L.counts v) v)
    (pos : 0<v) (tiles : (2^a)^1000≤s) (width : v≤budget) :
    (Ssc.D1.VertexRecord.fromPacket l r L low shift point g key β).ValidAt arity s budget ar := by
  let ops := Ssc.D1.RingCode.tower (t:=k) v low
  let scalar := Ssc.D1.RingCode.towerScalar (t:=k) low
  let W := L.matrixCode ops v scalar shift point
  let Q := L.rowCode ops v scalar (fun z=>scalar (z:ZMod (2^v))) shift point
  let ins := L.packetInputs v g key
  let outs := L.packetOutputs v g key
  have rows := (ssc_d1_packet_storage_size L injective ops (fun j=>scalar (j:ZMod (2^v))) W Q g key β ins outs).1
  have modes := (ssc_d1_packet_mode_width L g key ins outs).1
  have small : 2^(L.coord.val+1)≤s := (Nat.pow_le_pow_right (by decide) L.coord.isLt).trans
    ((Nat.le_self_pow (by decide : 1000≠0) (2^a)).trans tiles)
  exact ⟨pos,(Nat.pow_le_pow_left rows 1000).trans tiles,modes.trans (Nat.mul_le_mul small width)⟩

/-- The same stored records satisfy the size, arity and time conditions of the leaf
machine. Retained vertices carry their previous arity through the port renumbering. -/
theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k s : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (coeff : ∀ v (j : Fin (d+1)), (low v).get j=(f.coeff j.val : ZMod (2^v)))
    (root : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (prec : ℕ)
    {depth G p} (call : Ssc.D1.FiniteCall mon d k s low root prec depth G p) :
    ∀ i : Fin G.left ⊕ Fin G.right, ∃ z : Ssc.D1.VertexRecord root.left root.right d k,
      z.write.length≤Ssc.D1.VertexRecord.bitBudget s root.edges prec d k (root.left+root.right) ∧
      z.ValidAt root.arity s (prec+64*root.edges*s) (G.arity i) ∧ ∀ args, z.value mon low root args=G.entryOf i args := by
  classical
  induction call with
  | start =>
    intro i
    have cap := initialSize s root.edges prec d k root.left root.right
    cases i with
    | inl j =>
      refine ⟨.left j,?_,rfl,fun _=>rfl⟩
      change (false::false::Ssc.D1.TapeCodec.natural.write j.val).length≤_
      simp only [List.length_cons,Ssc.D1.TapeCodec.natural_size]
      have := j.isLt
      omega
    | inr j =>
      refine ⟨.right j,?_,rfl,fun _=>rfl⟩
      change (false::true::Ssc.D1.TapeCodec.natural.write j.val).length≤_
      simp only [List.length_cons,Ssc.D1.TapeCodec.natural_size]
      have := j.isLt
      omega
  | @next depth G p parent P chosen guard t act w g β ih =>
    let L := P.layout t act
    let left := P.leftGroup L.coord
    let right := P.rightGroup L.coord
    let v := Ssc.D1.nodePrecision P.u G.edges p t
    let point := Ssc.D1.RingCode.pointBlock (k:=k) (low v) w
    let H := P.blockChild mon low p t act w g β
    have next := Ssc.D1.FiniteCall.next parent P chosen guard t act w g β
    have parentBound := ssc_d1_reachable_precision_budget mon d k s low root prec parent
    have childBound := (ssc_d1_reachable_precision_budget mon d k s low root prec next).2
    change v+64*H.edges*s≤prec+64*root.edges*s at childBound
    have vBound : v≤prec+64*root.edges*s := by omega
    have ep : G.edges≤root.edges := by omega
    have qual := ssc_d1_accepted_plan s depth G P chosen
    have slots : 2^P.a≤s := (Nat.le_self_pow (by decide : 1000≠0) _).trans qual.2.2.2.2.1
    have vpos : 0<v := by
      dsimp only [v,Ssc.D1.nodePrecision]
      have := guard.1
      omega
    intro i
    cases i with
    | inl i =>
      let old := (Fintype.equivFin (Ssc.D1.TileLayout.OldVertices left right g)).symm i
      cases eq : old with
      | inl j =>
        obtain ⟨z,cap,valid,h⟩ := ih (.inl j.val)
        have ar : H.arity (.inl i)=G.arity (.inl j.val) := by
          change (L.retainedPorts left right G.leftPort G.rightPort (P.leftPorts L.coord) (P.rightPorts L.coord) g old).length=(G.leftPort j.val).length
          rw [eq]; simp [Ssc.D1.TileLayout.retainedPorts,Ssc.D1.TileLayout.rowPortList]
        refine ⟨z,cap,ar ▸ valid,fun args=>?_⟩
        change z.value mon low root args=Ssc.D1.TileLayout.oldEntry left right G.leftEntry G.rightEntry g old args
        rw [eq]
        exact h args
      | inr j =>
        obtain ⟨z,cap,valid,h⟩ := ih (.inr j.val)
        have ar : H.arity (.inl i)=G.arity (.inr j.val) := by
          change (L.retainedPorts left right G.leftPort G.rightPort (P.leftPorts L.coord) (P.rightPorts L.coord) g old).length=(G.rightPort j.val).length
          rw [eq]; simp [Ssc.D1.TileLayout.retainedPorts,Ssc.D1.TileLayout.colPortList]
        refine ⟨z,cap,ar ▸ valid,fun args=>?_⟩
        change z.value mon low root args=Ssc.D1.TileLayout.oldEntry left right G.leftEntry G.rightEntry g old args
        rw [eq]
        exact h args
    | inr i =>
      let key := (Fintype.equivFin (Fin P.copies × Ssc.D1.Labels P.a 64)).symm i
      let z := Ssc.D1.VertexRecord.fromPacket root.left root.right L (low v) t point g key β
      refine ⟨z,ssc_d1_packet_birth_budget root.left root.right L P.injective (low v) t point g key β ep slots vBound,
        birth root.left root.right _ root.arity L P.injective (low v) t point g key β vpos qual.2.2.2.2.1 vBound,fun args=>?_⟩
      have eq := (ssc_d1_stored_packet_precision mon d k v degree vpos (low v) (coeff v) L t point g key β args).1
      exact congrArg (Ssc.D1.freezeEntry mon (k+1) v) eq
