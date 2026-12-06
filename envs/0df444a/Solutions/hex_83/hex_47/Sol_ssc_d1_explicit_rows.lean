-- Prove2me | solution 1 for ssc_d1_explicit_rows
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:27.987054+00:00
-- url     : https://prove2.me/submissions/23c11298-25f1-4359-8bbe-539da4ad51f5

import Theorems.hex_df.hex_26.Thm_ssc_d1_explicit_entry


theorem solution {X R K : Type} [CommRing R] [Fintype K] [DecidableEq K] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (inj : Function.Injective L.place) (hom : Ssc.D1.dyadicIntegers →+* R)
    (ops : Ssc.D1.RingCode X) (read : X → R) (ok : ops.Correct read)
    (integer : ℤ → X) (cast : ∀ k : ℤ, read (integer k)=(k:R)) (p : ℕ) (prec : (2:R)^p=0)
    (shift : Ssc.D1.Grid a) (active : shift≠0) (level : Ssc.D1.gridLevel shift=L.coord.val) (z diagonal : X)
    (onDiag : read diagonal=(Ssc.D1.integralPortShift (Ssc.D1.packetCenter a) shift
      (some (Ssc.D1.packetCenter a+shift))).eval₂ hom (read z)) :
    L.RowExpansion p (Ssc.D1.portWeight hom L.place shift (read z))
      (fun e t b => read (L.explicitTable ops integer shift p z diagonal e t b)) := by
  classical
  let addr := Ssc.D1.tileAt L.place L.coord.val
  let Q := fun e t b => read (L.explicitTable ops integer shift p z diagonal e t b)
  let W := Ssc.D1.portWeight hom L.place shift (read z)
  let num := fun j : Fin n => (((L.place j).2.val/2^(L.coord.val+1):ℕ):R)
  have support (e t) (off : (L.place e).1≠t.1 ∨ L.rowSide e≠(L.endpoints t).1 ∨ L.rowSide e=(L.endpoints t).2) (b) : Q e t b=0 := by
    have no : ¬((L.place e).1=t.1 ∧ L.rowSide e=(L.endpoints t).1 ∧ L.rowSide e≠(L.endpoints t).2) := by
      rintro ⟨k,x,y⟩
      exact off.elim (fun h => h k) (fun h => h.elim (fun h => h x) y)
    simp [Q,Ssc.D1.TileLayout.explicitTable,no,ok.1]
  refine ⟨support,?_⟩
  intro e Y
  let w := fun j b => Q e (addr j) b*((2:R)^(b+1)*(num j)^b*Y j)
  have element (j : Fin n) : W e j*Y j=(if L.rowSide e=L.colSide j then W e j*Y j else 0)+(Finset.range p).sum (w j) := by
    by_cases same : L.rowSide e=L.colSide j
    · have zq (b) : Q e (addr j) b=0 := support _ _ (Or.inr (Or.inr same)) b
      simp [same,w,zq]
    · rw [if_neg same,zero_add]
      have entry := ssc_d1_explicit_entry L inj hom ops read ok integer cast p prec shift active level z diagonal onDiag e j same
      change W e j=(Finset.range p).sum (fun b => ((2:R)^(b+1)*Q e (addr j) b)*(num j)^b) at entry
      rw [entry,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      dsimp only [w]
      ring
  let edges := Ssc.D1.tileEdges L.place L.coord.val
  have partition (F : Fin n → R) : ∑ t, (edges t).sum F=∑ j, F j := Finset.sum_fiberwise Finset.univ addr F
  change ∑ j, W e j*Y j=(∑ j, if L.rowSide e=L.colSide j then W e j*Y j else 0)+
    ∑ t, (Finset.range p).sum (fun b => Q e t b*(2^(b+1)*Ssc.D1.tileMoment L.place L.coord.val t b Y))
  calc
    _ = (∑ j, if L.rowSide e=L.colSide j then W e j*Y j else 0)+∑ j, (Finset.range p).sum (w j) := by
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => element j)
    _ = _ := by
      congr 1
      rw [←partition]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      unfold Ssc.D1.tileMoment
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hit
      have atTile : addr j=t := (Finset.mem_filter.mp hit).2
      change Q e (addr j) b*(2^(b+1)*(num j)^b*Y j)=Q e t b*(2^(b+1)*((num j)^b*Y j))
      rw [atTile]
      ring
