-- Prove2me | solution 1 for ssc_d1_tower_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:06.051137+00:00
-- url     : https://prove2.me/submissions/515982f1-29ff-4257-9fb1-b6cadb887d3c

import Definitions.hex_9e.hex_d4.Def_SscCoefficientMachine
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic

open Ssc Ssc.D1 Ssc.D1.WordRing

/-- The same finite programs execute addition, subtraction and multiplication for
every extension degree, truncation order and coefficient precision. -/
theorem solution (d k p : ℕ) (low : Vector (ZMod (2^p)) (d+1)) :
    Implements CoefficientMachine.tower (CoefficientMachine.parameters d k p low)
      (RingCode.tower (t:=k) p low) (TapeCodec.block d k p).write := by
  let enc := (TapeCodec.residue p).write
  let inner := (RingCode.residues p).quotient low
  have width (a : ZMod (2^p)) : (enc a).length=p := by simp [enc,TapeCodec.residue]
  have zero : enc (0:ZMod (2^p))=List.replicate p false := by
    simp [enc,TapeCodec.residue,List.map_const]
  have level := CoefficientMachine.correct WordRing.residues (fun _=>[]) (RingCode.residues p) enc
    (ssc_d1_residue_arithmetic p _) width zero low
  exact CoefficientMachine.correct _ _ inner (Pointwise.words enc) level (Pointwise.length enc width)
    (HornerRun.zerosPacked enc (0:ZMod (2^p)) p (d+1) zero) (Vector.replicate (k+1) inner.zero)
