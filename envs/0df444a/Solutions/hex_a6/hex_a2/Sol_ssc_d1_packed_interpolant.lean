-- Prove2me | solution 1 for ssc_d1_packed_interpolant
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:36.630383+00:00
-- url     : https://prove2.me/submissions/60a00246-e5fa-493c-915b-1226c36114fa

import Definitions.hex_4c.hex_58.Def_SscSampleInterpolation
import Theorems.hex_69.hex_80.Thm_ssc_d1_machine_interpolation
import Theorems.hex_bc.hex_16.Thm_ssc_d1_tower_arithmetic
import Theorems.hex_21.hex_58.Thm_ssc_d1_tower_decoder_injective
import Theorems.hex_79.hex_c0.Thm_ssc_d1_extension_points
import Theorems.hex_3b.hex_6c.Thm_ssc_d1_block_points
import Theorems.hex_c9.hex_9d.Thm_ssc_d1_tower_array
import Theorems.hex_29.hex_cc.Thm_ssc_d1_tower_interpolation

open Ssc Ssc.D1 Ssc.D1.WordRing

private theorem countInterpolant {A B} (ops : RingCode B) (embed : A→B) (inv : A→A→B) (xs : List (A×B)) :
    (RingCode.interpolate ops embed inv xs).length=xs.length := by
  let piv := NewtonTable.eliminate ops inv xs.length xs []
  have same : NewtonTable.rebuild ops embed piv=RingCode.interpolate ops embed inv xs := NewtonTable.correct ops embed inv xs.length xs []
  rw [←same,NewtonTable.lengthRebuilt]; simp [piv,NewtonTable.size]

attribute [local irreducible] InterpolationMachine.program

/-- At a contraction node the compiled table program produces exactly the original
Newton interpolant's packed coefficients, in ascending order, including leading zeros. -/
theorem solution {f : Polynomial ℤ} (mon : f.Monic) (irr : Irreducible (f.map (Int.castRingHom (ZMod 2))))
    (d k p : ℕ) (dim : f.natDegree=d+1) (low : Vector (Scalars p) (d+1))
    (coef : ∀ i : Fin (d+1),low.get i=(f.coeff i.val:Scalars p))
    (values : (Fin (d+1)→Bool)→SampleBlock d k (p+1)) (F : Polynomial (modularTower f (k+1) (p+1)))
    (bound : F.natDegree<2^(d+1)) (samples : ∀ i, RingCode.decodeTower f (p+1) (values i)=F.eval (samplePoint f (k+1) (p+1) i)) :
    let K := CoefficientMachine.tower
    let params := CoefficientMachine.parameters d k (p+1) low
    let enc := (TapeCodec.block d k (p+1)).write
    ∀ s : WordCode.Store ((139+32)+32), (∀j∈K.settings,s (PivotTable.parameter j)=params j) →
      s (PivotTable.outer 139 0)=PivotTable.packed enc (InterpolationMachine.sampleRows low values) →
      (s (PivotTable.outer 139 3)).length=2^(d+1) →
      (s (PivotTable.outer 139 5)).length=(k+1)*((d+1)*(p+1)) →
      (s (PivotTable.outer 139 6)).length=p+1 → (s (PivotTable.outer 139 7)).length=d →
      s (PivotTable.outer 139 8)=enc (RingCode.towerScalar low 1) →
      (InterpolationMachine.program K).proc.result s (PivotTable.outer 139 6)=
        (RingCode.towerInterpolant low values).flatMap enc := by
  classical
  letI : Fact (1<2^(p+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)⟩
  let K := CoefficientMachine.tower
  let params := CoefficientMachine.parameters d k (p+1) low
  let enc := (TapeCodec.block d k (p+1)).write
  let base := (TapeCodec.residue (p+1)).write
  let ops := RingCode.tower (t:=k) (p+1) low
  let read := RingCode.decodeTower (d:=d) (t:=k) f (p+1)
  let g := integralModulus f (Scalars p)
  have gm : g.Monic := mon.map _
  have gd : g.natDegree=d+1 := (mon.natDegree_map _).trans dim
  letI : Nontrivial (AdjoinRoot g) := InterpolationMachine.quotientNontrivial g gm (gd ▸ Nat.succ_pos _)
  let h := (Polynomial.X : Polynomial (AdjoinRoot g))^(k+1)
  letI : Nontrivial (modularTower f (k+1) (p+1)) :=
    InterpolationMachine.quotientNontrivial h (Polynomial.monic_X_pow _) (by change 0<(Polynomial.X^(k+1):Polynomial (AdjoinRoot g)).natDegree; simp)
  let embed := AdjoinRoot.of h
  let xs := InterpolationMachine.sampleRows low values
  let one := RingCode.towerScalar (t:=k) low 1
  let w := (k+1)*((d+1)*(p+1))
  have f0 (z : Scalars p) : (base z).length=p+1 := by simp [base,TapeCodec.residue]
  have zeroBase : base 0=List.replicate (p+1) false := by simp [base,TapeCodec.residue]
  have fixed (x : SampleBlock d k (p+1)) : (enc x).length=w :=
    Pointwise.length (Pointwise.words base) (Pointwise.length base f0) x
  have z : enc ops.zero=List.replicate w false := HornerRun.zerosPacked (Pointwise.words base)
    (Vector.replicate (d+1) (0:Scalars p)) ((d+1)*(p+1)) (k+1) (HornerRun.zerosPacked base 0 (p+1) (d+1) zeroBase)
  have same : g.map (reduction p)=f.map (Int.castRingHom (ZMod 2)) := by ext i; simp [g,integralModulus]
  have girr : Irreducible (g.map (reduction p)) := same ▸ irr
  have good := ssc_d1_tower_array mon d k (p+1) dim (Nat.succ_pos p) low coef
  have inj : Function.Injective read := ssc_d1_tower_decoder_injective mon p d k dim
  have pts := ssc_d1_block_points f d k (p+1) low
  have unit : read one=1 := (pts.1 1).trans (map_one _)
  have units := ssc_d1_extension_points (Nat.succ_pos d) p g girr ((gm.natDegree_map _).trans gd)
  have bits := InterpolationMachine.allPoints (d+1)
  have size : xs.length=2^(d+1) := by simp [xs,InterpolationMachine.sampleRows,bits.2]
  have pos : xs.length=(2^(d+1)-1)+1 := by rw [size]; have := Nat.two_pow_pos (d+1); omega
  have pairs : xs.Pairwise (fun a b=>∃y:AdjoinRoot g,IsUnit y ∧ read b.1-read a.1=embed y) := by
    apply List.pairwise_map.mpr
    apply bits.1.imp
    intro x y ne
    let u := AdjoinRoot.mk g (binaryPoint y)-AdjoinRoot.mk g (binaryPoint x)
    refine ⟨u,units y x ne.symm,?_⟩
    change read (RingCode.pointBlock low y)-read (RingCode.pointBlock low x)=embed u
    rw [show read (RingCode.pointBlock low y)=_ from pts.2 y,show read (RingCode.pointBlock low x)=_ from pts.2 x]
    exact (map_sub embed _ _).symm
  have accurate (a) (ha : a∈xs) : read a.2=F.eval (read a.1) := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact (samples x).trans (congrArg F.eval (pts.2 x).symm)
  dsimp only
  intro s config raw count width precision ext oneReg
  obtain ⟨cs,actual,csLen,poly⟩ := ssc_d1_machine_interpolation p d g gm gd girr embed K params ops enc
    (ssc_d1_tower_arithmetic d k (p+1) low) fixed z read good.1 inj one unit xs pos F (Or.inr (size ▸ bound)) pairs accurate
    s config raw (count.trans size.symm) width precision ext oneReg
  let result := RingCode.towerInterpolant low values
  have reference : RingCode.readPolynomial read result=F := ssc_d1_tower_interpolation mon irr d k p dim low coef values F bound samples
  have len : result.length=xs.length := by
    unfold result RingCode.towerInterpolant
    rw [countInterpolant,List.length_map,size,bits.2]
  have eq := InterpolationMachine.uniqueList read inj cs result (csLen.trans len.symm) (poly.trans reference.symm)
  exact actual.trans (congrArg (List.flatMap enc) eq)
