-- Prove2me | solution 1 for ssc_d1_machine_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:30.713021+00:00
-- url     : https://prove2.me/submissions/42dc8673-e1da-413e-b8c3-4b0bfff77874

import Definitions.hex_cb.hex_49.Def_SscInterpolationMachine
import Definitions.hex_71.hex_ca.Def_SscExtension
import Theorems.hex_77.hex_36.Thm_ssc_d1_embedded_unit_inverse
import Theorems.hex_88.hex_2a.Thm_ssc_d1_array_interpolation

open Ssc Ssc.D1 Ssc.D1.WordRing

theorem solution {v w m : ℕ} {A R : Type} [CommRing R] [Nontrivial R]
    (p d : ℕ) (f : Polynomial (Scalars p)) (mon : f.Monic) (dim : f.natDegree=d+1) (irr : Irreducible (f.map (reduction p)))
    (embed : AdjoinRoot f→+*R) (K : Kernel v) (params : WordCode.Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) (fixed : ∀ a,(enc a).length=w) (zero : enc ops.zero=List.replicate w false)
    (read : A→R) (alg : ops.Correct read) (inj : Function.Injective read) (one : A) (unit : read one=1)
    (xs : List (A×A)) (positive : xs.length=m+1) (F : Polynomial R) (degree : F=0 ∨ F.natDegree<xs.length)
    (pairs : xs.Pairwise (fun a b=>∃ y : AdjoinRoot f, IsUnit y ∧ read b.1-read a.1=embed y))
    (samples : ∀ z∈xs, read z.2=F.eval (read z.1)) (s : WordCode.Store ((v+32)+32))
    (config : ∀j∈K.settings,s (PivotTable.parameter j)=params j)
    (raw : s (PivotTable.outer v 0)=PivotTable.packed enc xs) (count : (s (PivotTable.outer v 3)).length=xs.length)
    (width : (s (PivotTable.outer v 5)).length=w) (precision : (s (PivotTable.outer v 6)).length=p+1)
    (extension : (s (PivotTable.outer v 7)).length=d) (oneReg : s (PivotTable.outer v 8)=enc one) :
    ∃ cs, (InterpolationMachine.program K).proc.result s (PivotTable.outer v 6)=cs.flatMap enc ∧
      cs.length=xs.length ∧ RingCode.readPolynomial read cs=F := by
  let recip := DifferenceProgram.reciprocal ops one d (p+1)
  let cs := RingCode.interpolate ops id recip xs
  have real := InterpolationMachine.run K params ops enc fixed zero valid read alg inj one xs positive s config raw count width precision extension oneReg
  have len : cs.length=xs.length := by
    let pivs := NewtonTable.eliminate ops recip xs.length xs []
    have eq : NewtonTable.rebuild ops id pivs=cs := NewtonTable.correct ops id recip xs.length xs []
    rw [←eq,NewtonTable.lengthRebuilt]; simp [pivs,NewtonTable.size]
  refine ⟨cs,real,len,ssc_d1_array_interpolation ops read alg id recip xs F degree ?_ samples⟩
  apply pairs.imp
  intro a b h
  obtain ⟨y,uy,represented⟩ := h
  have diff : read (ops.sub b.1 a.1)=embed y := (alg.2.2.1 _ _).trans represented
  have verified := ssc_d1_embedded_unit_inverse p d f mon dim irr embed ops read alg one (ops.sub b.1 a.1) unit y uy diff
  rw [alg.2.2.1] at verified
  exact verified
