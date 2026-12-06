-- Prove2me | solution 1 for ssc_d1_finite_calls
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:00.490483+00:00
-- url     : https://prove2.me/submissions/c1db0d6c-a0e8-4fe4-ac80-3b29e41f3041

import Definitions.hex_c4.hex_7e.Def_SscFiniteCalls
import Theorems.hex_6c.hex_7c.Thm_ssc_d1_accepted_plan
import Theorems.hex_ff.hex_b4.Thm_ssc_d1_frozen_entry
import Theorems.hex_5f.hex_8a.Thm_ssc_d1_lifted_child


theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k s C prec : ℕ) (degree : f.natDegree=d+1)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (root : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1)))
    (valid : root.Valid (Ssc.D1.degreeLimit s)) (rootEdges : root.edges≤C*s) (pos : 0<prec)
    {depth G p} (call : Ssc.D1.FiniteCall mon d k s low root prec depth G p) :
    G.Valid (Ssc.D1.degreeLimit s) ∧ G.edges*8^depth≤C*s ∧ 0<p ∧ G.left+G.right≤root.left+root.right+3*(C*s)*depth := by
  induction call with
  | start => exact ⟨valid,by simpa using rootEdges,pos,by simp⟩
  | @next depth G p parent P chosen bound t act w g β ih =>
    have qual := ssc_d1_accepted_plan s depth G P chosen
    let L := P.layout t act
    let v := Ssc.D1.nodePrecision P.u G.edges p t
    let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=k) f v
    let ops := Ssc.D1.RingCode.tower (t:=k) v (low v)
    let scalar := Ssc.D1.RingCode.towerScalar (t:=k) (low v)
    let z := Ssc.D1.RingCode.pointBlock (k:=k) (low v) w
    let W := fun e j => read (L.matrixCode ops v scalar t z e j)
    let Q := fun e tile b => read (L.rowCode ops v scalar (fun x => scalar (x:ZMod (2^v))) t z e tile b)
    let H := P.blockChild mon low p t act w g β
    let red := Ssc.D1.towerTransfer (Ssc.D1.residueHom v) f (k+1)
    have roundTrip : Function.RightInverse (Ssc.D1.freezeEntry mon (k+1) v) red := fun x =>
      (ssc_d1_frozen_entry mon (degree ▸ Nat.succ_pos _) (k+1) v x).1
    have child := ssc_d1_lifted_child G L P.injective red (Ssc.D1.freezeEntry mon (k+1) v) roundTrip W Q
      (P.leftGroup L.coord) (P.rightGroup L.coord) (P.leftPorts L.coord) (P.rightPorts L.coord) g β P.degreeBound P.valid P.packetDegree
    have small : 8*L.edgeCount g≤G.edges := qual.2.2.2.2.2 L.coord g
    have few : Fintype.card (Fin P.copies × Ssc.D1.Labels P.a 64)≤3*G.edges :=
      (Nat.le_mul_of_pos_right _ (by positivity : 0<2^P.a)).trans qual.2.2.2.1
    have edges : G.edges≤C*s := (Nat.le_mul_of_pos_right _ (by positivity : 0<8^depth)).trans ih.2.1
    refine ⟨qual.2.2.1 ▸ child.1,?_,?_,?_⟩
    · change L.edgeCount g*8^(depth+1)≤C*s
      calc
        _ = (8*L.edgeCount g)*8^depth := by ring
        _ ≤ G.edges*8^depth := Nat.mul_le_mul_right _ small
        _ ≤ _ := ih.2.1
    · dsimp [Ssc.D1.nodePrecision]
      have := ih.2.2.1
      omega
    · have added : H.left+H.right≤G.left+G.right+Fintype.card (Fin P.copies × Ssc.D1.Labels P.a 64) := child.2.2.1
      have many := ih.2.2.2
      change H.left+H.right≤_
      rw [Nat.mul_succ]
      omega
