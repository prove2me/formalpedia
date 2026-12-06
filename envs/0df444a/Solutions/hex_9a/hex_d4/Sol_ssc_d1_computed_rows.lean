-- Prove2me | solution 1 for ssc_d1_computed_rows
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:53.504705+00:00
-- url     : https://prove2.me/submissions/8a7dcf26-91a1-4da9-9921-c1e592cb9c2c

import Definitions.hex_e7.hex_f3.Def_SscPortTables
import Theorems.hex_83.hex_47.Thm_ssc_d1_explicit_rows
import Theorems.hex_e0.hex_ea.Thm_ssc_d1_grid_evaluation
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array
import Theorems.hex_be.hex_55.Thm_ssc_d1_zero_port
namespace ComputedRowsProof
open Ssc.D1.RingCode

private theorem constant {X R : Type} [CommRing R] (ops : Ssc.D1.RingCode X) (read : X → R)
    (zero : read ops.zero=0) (u : R) (n : ℕ) (x : X) : evaluate read u (constantRow ops n x)=read x := by
  have get (i : Fin (n+1)) : (constantRow ops n x).get i=if i=0 then x else ops.zero := by
    change (Vector.ofFn _)[i.val]=_
    simp
  unfold evaluate
  rw [Finset.sum_eq_single (0:Fin (n+1))]
  · simp [get]
  · intro j _ ne
    simp [get,ne,zero]
  · simp

end ComputedRowsProof

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d t p : ℕ) (degree : f.natDegree=d+1) (hp : 0<p)
    (low : Vector (ZMod (2^p)) (d+1)) (coeff : ∀ k : Fin (d+1), low.get k=(f.coeff k.val : ZMod (2^p)))
    {K : Type} [Fintype K] [DecidableEq K] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (inj : Function.Injective L.place) (shift : Ssc.D1.Grid a) (active : shift≠0) (level : Ssc.D1.gridLevel shift=L.coord.val)
    (z : Vector (Vector (ZMod (2^p)) (d+1)) (t+1)) :
    let ops := Ssc.D1.RingCode.tower (t:=t) p low
    let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=t) f p
    let scalar := Ssc.D1.RingCode.towerScalar (t:=t) low
    let W := L.matrixCode ops p scalar shift z
    let Q := L.rowCode ops p scalar (fun j => scalar (j:ZMod (2^p))) shift z
    (∀ e j, read (W e j)=Ssc.D1.portWeight (Ssc.D1.scalarToSample f (t+1) p) L.place shift (read z) e j) ∧
      L.RowExpansion p (fun e j => read (W e j)) (fun e tile b => read (Q e tile b)) := by
  let g := Ssc.D1.integralModulus f (ZMod (2^p))
  let m := (Polynomial.X : Polynomial (AdjoinRoot g))^(t+1)
  let R := Ssc.D1.modularTower f (t+1) p
  let φ := algebraMap (ZMod (2^p)) R
  let ψ := AdjoinRoot.of m
  let base := Ssc.D1.RingCode.residues p
  let first := base.quotient low
  let ops := Ssc.D1.RingCode.tower (t:=t) p low
  let read1 := Ssc.D1.RingCode.evaluate (n:=d+1) (AdjoinRoot.of g) (AdjoinRoot.root g)
  let read := Ssc.D1.RingCode.decodeTower (d:=d) (t:=t) f p
  let scalar := Ssc.D1.RingCode.towerScalar (t:=t) low
  let integer := fun j : ℤ => scalar (j:ZMod (2^p))
  let hom := Ssc.D1.scalarToSample f (t+1) p
  have correct : ops.Correct read := (ssc_d1_tower_array mon d t p degree hp low coeff).1
  have c1 (x) : read1 (Ssc.D1.RingCode.constantRow base d x)=AdjoinRoot.of g x :=
    ComputedRowsProof.constant base (AdjoinRoot.of g) (map_zero _) _ d x
  have zero : read1 first.zero=0 := by
    have v (j : Fin (d+1)) : first.zero.get j=0 := by
      change (Vector.replicate _ _)[j.val]=_
      simp [base,Ssc.D1.RingCode.residues]
    simp [read1,Ssc.D1.RingCode.evaluate,v]
  have cs (x) : read (scalar x)=φ x := by
    let inner := Ssc.D1.RingCode.constantRow base d x
    change Ssc.D1.RingCode.evaluate (fun b => ψ (read1 b)) (AdjoinRoot.root m)
      (Ssc.D1.RingCode.constantRow first t inner)=_
    rw [ComputedRowsProof.constant first (fun b => ψ (read1 b)) (by rw [zero,map_zero]),c1]
    rfl
  have cast (j : ℤ) : read (integer j)=(j:R) := (cs _).trans (map_intCast φ j)
  have small : (2:ZMod (2^p))^p=0 := by exact_mod_cast ZMod.natCast_self (2^p)
  have prec : (2:R)^p=0 := by simpa only [map_pow,map_ofNat,map_zero] using congrArg φ small
  let W := L.matrixCode ops p scalar shift z
  have entries (e j) : read (W e j)=Ssc.D1.portWeight hom L.place shift (read z) e j := by
    by_cases key : (L.place e).1=(L.place j).1
    · unfold W Ssc.D1.TileLayout.matrixCode Ssc.D1.portWeight Ssc.D1.packedPort
      rw [if_pos key,if_pos key]
      exact ssc_d1_grid_evaluation ops read correct p φ scalar cs _ _ _ _
    · unfold W Ssc.D1.TileLayout.matrixCode
      rw [if_neg key,correct.1,ssc_d1_zero_port hom L.place shift (read z) e j key]
  refine ⟨entries,?_⟩
  let diagonal := ops.gridEvaluation p scalar (Ssc.D1.packetCenter a) shift (Ssc.D1.packetCenter a+shift) z
  have diag := ssc_d1_grid_evaluation ops read correct p φ scalar cs (Ssc.D1.packetCenter a) shift (Ssc.D1.packetCenter a+shift) z
  have expansion := ssc_d1_explicit_rows L inj hom ops read correct integer cast p prec shift active level z diagonal diag
  change L.RowExpansion p (fun e j => read (W e j)) _
  have sameW : (fun e j => read (W e j))=Ssc.D1.portWeight hom L.place shift (read z) := funext (fun e => funext (entries e))
  rw [sameW]
  unfold Ssc.D1.TileLayout.rowCode
  exact expansion
