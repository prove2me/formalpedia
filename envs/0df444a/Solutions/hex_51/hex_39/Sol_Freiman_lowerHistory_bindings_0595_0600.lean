-- Prove2me | solution 1 for Freiman.lowerHistory_bindings_0595_0600
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-18T00:46:05.215179+00:00
-- url     : https://prove2.me/submissions/5297bf10-295f-4327-8f83-3bdc91ec1b2b

import Definitions.hex_04.hex_85.Def_Freiman_lowerHistorySource
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Definitions.hex_78.hex_aa.Def_Freiman_lowerHistoryVerification

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
namespace M7SplitSep17
namespace RootInv18
theorem quadratic_three (a b : ℚ) :
    lowerHistoryInv ⟨a,b,0,0⟩ =
      ⟨a / (a^2 - 3*b^2), -b / (a^2 - 3*b^2), 0, 0⟩ := by
  have hd : (a^2 + 3*b^2)^2 - 3*(2*a*b)^2 = (a^2-3*b^2)^2 := by ring
  simp only [lowerHistoryInv, certFieldScale, certFieldMul]
  dsimp
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero, add_zero,
    neg_zero, zero_mul]
  rw [hd]
  by_cases h : a^2 - 3*b^2 = 0
  · simp [h]
  · congr 1 <;> field_simp <;> ring

theorem quadratic_twenty_one (a d : ℚ) :
    lowerHistoryInv ⟨a,0,0,d⟩ =
      ⟨a / (a^2 - 21*d^2), 0, 0, -d / (a^2 - 21*d^2)⟩ := by
  simp only [lowerHistoryInv, certFieldScale, certFieldMul]
  dsimp
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero, add_zero,
    neg_zero, zero_mul]
  by_cases h : a^2 - 21*d^2 = 0
  · simp [h]
  · congr 1 <;> field_simp <;> ring
end RootInv18
namespace BindingNumeric20
def h2 : CertBound := ⟨true,true,⟨⟨37/50,0,0,0⟩,⟨4/13,1/13,0,0⟩,⟨9/13,-1/13,0,0⟩,⟨125/214,-1/214,0,0⟩,⟨52/73,1/73,0,0⟩⟩⟩
def h5 : CertBound := ⟨false,true,⟨⟨279/500,0,0,0⟩,⟨4/13,1/13,0,0⟩,⟨66/179,-1/537,0,0⟩,⟨4/13,1/13,0,0⟩,⟨125/214,-1/214,0,0⟩⟩⟩
def h6 : CertBound := ⟨false,true,⟨⟨69/200,0,0,0⟩,⟨39/134,0,0,1/402⟩,⟨15/34,0,0,-1/34⟩,⟨1/10,0,0,1/10⟩,⟨119/202,0,0,-1/202⟩⟩⟩
def h7 : CertBound := ⟨true,false,⟨⟨31/100,0,0,0⟩,⟨5/22,1/22,0,0⟩,⟨2,-1,0,0⟩,⟨4/13,1/13,0,0⟩,⟨9/13,-1/13,0,0⟩⟩⟩
def h7m : CertBound := ⟨false,true,⟨⟨161/500,0,0,0⟩,⟨5/22,1/22,0,0⟩,⟨2,-1,0,0⟩,⟨4/13,1/13,0,0⟩,⟨9/13,-1/13,0,0⟩⟩⟩
def h9 : CertBound := ⟨false,false,⟨⟨3/2,-1/2,0,0⟩,⟨-1/2,1/2,0,0⟩,⟨4/13,1/13,0,0⟩,⟨4/13,1/13,0,0⟩,⟨9/13,-1/13,0,0⟩⟩⟩
def h21 : CertBound := ⟨false,true,⟨⟨-2334/781,1646/781,0,0⟩,⟨4/13,1/13,0,0⟩,⟨2,-1,0,0⟩,⟨42/143,1/429,0,0⟩,⟨9/13,-1/13,0,0⟩⟩⟩
def h23 : CertBound := ⟨true,true,⟨⟨139/250,0,0,0⟩,⟨4/13,1/13,0,0⟩,⟨9/13,-1/13,0,0⟩,⟨1/2,1/6,0,0⟩,⟨125/214,-1/214,0,0⟩⟩⟩
def hn : CertBound := ⟨false,false,⟨⟨1,0,0,0⟩,⟨-3/2,0,0,1/2⟩,⟨-1/2,0,0,1/6⟩,⟨-3/2,0,0,1/2⟩,⟨-1/2,0,0,1/6⟩⟩⟩
theorem bases : lowerHistoryH2=h2 ∧ lowerHistoryH5=h5 ∧ lowerHistoryH6=h6 ∧ lowerHistoryH7=h7 ∧ lowerHistoryH7Mixed=h7m ∧ lowerHistoryH9=h9 ∧ lowerHistoryH21=h21 ∧ lowerHistoryH23=h23 ∧ lowerHistoryHN=hn := by
  norm_num [h2,h5,h6,h7,h7m,h9,h21,h23,hn,lowerHistoryH2,lowerHistoryH5,lowerHistoryH6,lowerHistoryH7,lowerHistoryH7Mixed,lowerHistoryH9,lowerHistoryH21,lowerHistoryH23,lowerHistoryHN,lowerHistoryPB,lowerHistoryTheta,lowerHistoryConstantBound,lowerHistoryThreshold,lowerHistorySort,lowerHistoryLex,lowerHistoryWH,lowerHistoryCF,lowerHistoryMatrix,lowerHistoryDiv,RootInv18.quadratic_three,RootInv18.quadratic_twenty_one,lowerHistoryAbs,lowerHistorySign,lowerHistoryQuadSign,lowerHistoryRatSign,lowerHistoryNeg,lowerHistoryAlpha,lowerHistoryBeta,lowerHistoryTau,lowerHistoryRat,certFieldScale,certFieldMul,certFieldAdd,certFieldSub]
theorem bh2 : lowerHistoryH2=h2 := bases.1
theorem bh5 : lowerHistoryH5=h5 := bases.2.1
theorem bh6 : lowerHistoryH6=h6 := bases.2.2.1
theorem bh7 : lowerHistoryH7=h7 := bases.2.2.2.1
theorem bh7m : lowerHistoryH7Mixed=h7m := bases.2.2.2.2.1
theorem bh9 : lowerHistoryH9=h9 := bases.2.2.2.2.2.1
theorem bh21 : lowerHistoryH21=h21 := bases.2.2.2.2.2.2.1
theorem bh23 : lowerHistoryH23=h23 := bases.2.2.2.2.2.2.2.1
theorem bhn : lowerHistoryHN=hn := bases.2.2.2.2.2.2.2.2
theorem initial_base : [lowerHistoryZero,lowerHistoryHN,lowerHistoryH7,lowerHistoryComplement lowerHistoryH9] =
    [⟨true,true,⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩⟩,⟨false,false,⟨⟨1,0,0,0⟩,⟨(-3/2),0,0,(1/2)⟩,⟨(-1/2),0,0,(1/6)⟩,⟨(-3/2),0,0,(1/2)⟩,⟨(-1/2),0,0,(1/6)⟩⟩⟩,⟨true,false,⟨⟨(31/100),0,0,0⟩,⟨(5/22),(1/22),0,0⟩,⟨2,(-1),0,0⟩,⟨(4/13),(1/13),0,0⟩,⟨(9/13),(-1/13),0,0⟩⟩⟩,⟨true,true,⟨⟨(3/2),(-1/2),0,0⟩,⟨(-1/2),(1/2),0,0⟩,⟨(4/13),(1/13),0,0⟩,⟨(4/13),(1/13),0,0⟩,⟨(9/13),(-1/13),0,0⟩⟩⟩] := by
  rw [bhn, bh7, bh9]
  rfl

end BindingNumeric20
end M7SplitSep17

open Freiman
namespace M7SplitSep17
namespace RootOps19
structure SourceOps where
  relaxed : LowerHistoryContext → Option (List CertBound)
  necessary : LowerHistoryState → LowerPair → Option (List CertBound)
  normalization : LowerPair → Bool → Bool → CertBound
  pull : CertBound → LowerPair → Bool → CertBound

def actualOps : SourceOps :=
  ⟨lowerHistoryRelaxedGoodness, lowerHistoryNecessary, lowerHistoryNormalization, lowerHistoryPull⟩

def eval (ops : SourceOps) (p : LowerHistoryPath) : List (List CertBound) := Id.run do
  let base : LowerPair := (p.context,if p.catalog = .initial then [3,1,3] else [3,1])
  let mut alternatives : List (List CertBound) := []
  if p.catalog = .initial then
    alternatives := [[lowerHistoryZero,lowerHistoryHN,
      lowerHistoryConstantBound (729/1024) true true,
      lowerHistoryConstantBound (225/289) false true]]
  else
    match ops.relaxed ⟨base,(false,false)⟩ with
    | none => return []
    | some good => alternatives := [[lowerHistoryZero,lowerHistoryHN,lowerHistoryH7,
        lowerHistoryComplement lowerHistoryH9] ++ good]
  let mut words := lowerHistoryRawStep ([],[]) false p.entry
  let mut s := lowerHistoryInitialState p
  alternatives := alternatives.map fun cs => cs ++ [ops.normalization words s.wider false]
  for (l,reflect) in p.steps do
    match ops.necessary s words with
    | none => return []
    | some good =>
      alternatives := alternatives.flatMap fun cs =>
        (lowerHistorySourceChoices s l).map fun ch =>
          cs ++ good ++ ch.map (fun b => ops.pull b words s.wider)
    words := lowerHistoryRawStep words s.wider l
    s := lowerHistoryAdvance s l reflect
    let forced := decide (l ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])])
    alternatives := alternatives.map fun cs => cs ++ [ops.normalization words s.wider forced]
  match ops.necessary s words with
  | none => return []
  | some good =>
    let final := good ++ (lowerHistoryFinalCuts p.row).map (fun b => ops.pull b words s.wider)
    return alternatives.map fun cs => (cs ++ final).eraseDups

theorem actual_eval (p : LowerHistoryPath) : eval actualOps p = lowerHistorySourcePremises p := by
  rfl

end RootOps19
end M7SplitSep17

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
noncomputable def bv3 : CertBound := ⟨true,false,⟨⟨(-363/299),(257/299),(0),(0)⟩,⟨(4/13),(1/13),(0),(0)⟩,⟨(9/13),(-1/13),(0),(0)⟩,⟨(15/37),(-1/37),(0),(0)⟩,⟨(1/2),(1/6),(0),(0)⟩⟩⟩
noncomputable def bv5 : CertBound := ⟨true,false,⟨⟨(-4078497/4976303),(3063403/4976303),(0),(0)⟩,⟨(168/409),(1/409),(0),(0)⟩,⟨(223/529),(-1/529),(0),(0)⟩,⟨(271/1006),(-1/1006),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩⟩⟩
noncomputable def bv7 : CertBound := ⟨true,false,⟨⟨(-2415463/5270749),(1816717/5270749),(0),(0)⟩,⟨(109/251),(1/753),(0),(0)⟩,⟨(402/913),(-1/913),(0),(0)⟩,⟨(271/1006),(-1/1006),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩⟩⟩
noncomputable def bv8 : CertBound := ⟨true,false,⟨⟨(-1707521/5116787),(1276674/5116787),(0),(0)⟩,⟨(594/1417),(1/1417),(0),(0)⟩,⟨(133/314),(-1/942),(0),(0)⟩,⟨(271/1006),(-1/1006),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩⟩⟩
noncomputable def bv19 : CertBound := ⟨true,false,⟨⟨(-2957543/15273863),(2209052/15273863),(0),(0)⟩,⟨(363/827),(1/2481),(0),(0)⟩,⟨(709/1606),(-1/1606),(0),(0)⟩,⟨(271/1006),(-1/1006),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩⟩⟩
noncomputable def bv21 : CertBound := ⟨true,false,⟨⟨(-2609/14053),(33053/84318),(0),(0)⟩,⟨(35/94),(1/94),(0),(0)⟩,⟨(10/23),(-1/69),(0),(0)⟩,⟨(5/22),(1/22),(0),(0)⟩,⟨(271/1006),(-1/1006),(0),(0)⟩⟩⟩
noncomputable def bv34 : CertBound := ⟨true,false,⟨⟨(-4541489/36558707),(3402426/36558707),(0),(0)⟩,⟨(1085/2593),(1/2593),(0),(0)⟩,⟨(515/1226),(-1/3678),(0),(0)⟩,⟨(271/1006),(-1/1006),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩⟩⟩
noncomputable def bv44 : CertBound := ⟨true,false,⟨⟨(-23828949/336004309),(17857876/336004309),(0),(0)⟩,⟨(2000/4561),(1/4561),(0),(0)⟩,⟨(2815/6406),(-1/6406),(0),(0)⟩,⟨(271/1006),(-1/1006),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩⟩⟩
noncomputable def bv170 : CertBound := ⟨true,false,⟨⟨(9455062/501675655),(23991489/5016756550),(0),(0)⟩,⟨(3135/7153),(1/7153),(0),(0)⟩,⟨(402/913),(-1/913),(0),(0)⟩,⟨(83/313),(1/313),(0),(0)⟩,⟨(133/478),(-1/478),(0),(0)⟩⟩⟩
noncomputable def bv191 : CertBound := ⟨true,false,⟨⟨(299259802/9067496425),(154281327/18134992850),(0),(0)⟩,⟨(1696/4057),(1/4057),(0),(0)⟩,⟨(223/529),(-1/529),(0),(0)⟩,⟨(83/313),(1/313),(0),(0)⟩,⟨(133/478),(-1/478),(0),(0)⟩⟩⟩
noncomputable def bv239 : CertBound := ⟨true,false,⟨⟨(10794293/86578700),(1930959/86578700),(0),(0)⟩,⟨(529/1222),(1/1222),(0),(0)⟩,⟨(49/109),(-1/109),(0),(0)⟩,⟨(83/313),(1/313),(0),(0)⟩,⟨(133/478),(-1/478),(0),(0)⟩⟩⟩
noncomputable def bv250 : CertBound := ⟨true,false,⟨⟨(27904867/127104900),(6016573/127104900),(0),(0)⟩,⟨(89/218),(1/654),(0),(0)⟩,⟨(10/23),(-1/69),(0),(0)⟩,⟨(83/313),(1/313),(0),(0)⟩,⟨(133/478),(-1/478),(0),(0)⟩⟩⟩
noncomputable def bv259 : CertBound := ⟨true,false,⟨⟨(4495/15946),0,0,(95/6834)⟩,⟨(39/134),0,0,(1/402)⟩,⟨(15/34),0,0,(-1/34)⟩,⟨(83/202),0,0,(1/202)⟩,⟨(9/10),0,0,(-1/10)⟩⟩⟩
noncomputable def bv260 : CertBound := ⟨true,false,⟨⟨(31/100),(0),(0),(0)⟩,⟨(5/22),(1/22),(0),(0)⟩,⟨(2),(-1),(0),(0)⟩,⟨(4/13),(1/13),(0),(0)⟩,⟨(9/13),(-1/13),(0),(0)⟩⟩⟩
noncomputable def bv267 : CertBound := ⟨true,false,⟨⟨(462273050/1111577051),(-149450/1111577051),(0),(0)⟩,⟨(1137/2714),(-1/8142),(0),(0)⟩,⟨(1272/3013),(1/3013),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv271 : CertBound := ⟨true,false,⟨⟨(411421/870758),0,0,(2467/124394)⟩,⟨(29/74),0,0,(1/222)⟩,⟨(6941/16810),0,0,(-1/16810)⟩,⟨(27/118),0,0,(1/118)⟩,⟨(1191/4442),0,0,(-1/13326)⟩⟩⟩
noncomputable def bv275 : CertBound := ⟨true,false,⟨⟨(3087972/5986825),(290501/2394730),(0),(0)⟩,⟨(4/13),(1/13),(0),(0)⟩,⟨(49/109),(-1/109),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv283 : CertBound := ⟨true,false,⟨⟨(12011/16798),0,0,(973/50394)⟩,⟨(29/74),0,0,(1/222)⟩,⟨(193/454),0,0,(-1/454)⟩,⟨(27/118),0,0,(1/118)⟩,⟨(121/430),0,0,(-1/430)⟩⟩⟩
noncomputable def bv284 : CertBound := ⟨true,false,⟨⟨(25/34),0,0,(-5/102)⟩,⟨(-1/2),0,0,(1/6)⟩,⟨(15/34),0,0,(-1/34)⟩,⟨(-1/10),0,0,(1/10)⟩,⟨(9/10),0,0,(-1/10)⟩⟩⟩
noncomputable def bv371 : CertBound := ⟨true,true,⟨⟨(0),(0),(0),(0)⟩,⟨(0),(0),(0),(0)⟩,⟨(0),(0),(0),(0)⟩,⟨(0),(0),(0),(0)⟩,⟨(0),(0),(0),(0)⟩⟩⟩
noncomputable def bv416 : CertBound := ⟨true,true,⟨⟨(339/2227),(0),(0),(-8/2227)⟩,⟨(105/262),(0),(0),(1/262)⟩,⟨(19/34),(0),(0),(-1/34)⟩,⟨(-1/2),(0),(0),(1/6)⟩,⟨(15/34),(0),(0),(-1/34)⟩⟩⟩
noncomputable def bv420 : CertBound := ⟨true,true,⟨⟨(387/1394),(0),(0),(19/1394)⟩,⟨(29/82),(0),(0),(1/82)⟩,⟨(19/34),(0),(0),(-1/34)⟩,⟨(-1/2),(0),(0),(1/6)⟩,⟨(15/34),(0),(0),(-1/34)⟩⟩⟩
noncomputable def bv422 : CertBound := ⟨true,true,⟨⟨(5/17),(0),(0),(-4/85)⟩,⟨(73/170),(0),(0),(1/510)⟩,⟨(9/10),(0),(0),(-1/10)⟩,⟨(-1/2),(0),(0),(1/6)⟩,⟨(15/34),(0),(0),(-1/34)⟩⟩⟩
noncomputable def bv425 : CertBound := ⟨true,true,⟨⟨(363/1010),(0),(0),(-37/1010)⟩,⟨(83/202),(0),(0),(1/202)⟩,⟨(9/10),(0),(0),(-1/10)⟩,⟨(-1/2),(0),(0),(1/6)⟩,⟨(15/34),(0),(0),(-1/34)⟩⟩⟩
noncomputable def bv429 : CertBound := ⟨true,true,⟨⟨(6293/11390),0,0,(931/34170)⟩,⟨(39/134),0,0,(1/402)⟩,⟨(15/34),0,0,(-1/34)⟩,⟨(83/202),0,0,(1/202)⟩,⟨(9/10),0,0,(-1/10)⟩⟩⟩
noncomputable def bv436 : CertBound := ⟨true,true,⟨⟨(2879947/3109850),0,0,(120883/3109850)⟩,⟨(29/74),0,0,(1/222)⟩,⟨(6941/16810),0,0,(-1/16810)⟩,⟨(27/118),0,0,(1/118)⟩,⟨(1191/4442),0,0,(-1/13326)⟩⟩⟩
noncomputable def bv440 : CertBound := ⟨true,true,⟨⟨(3/2),(-1/2),(0),(0)⟩,⟨(-1/2),(1/2),(0),(0)⟩,⟨(4/13),(1/13),(0),(0)⟩,⟨(4/13),(1/13),(0),(0)⟩,⟨(9/13),(-1/13),(0),(0)⟩⟩⟩
noncomputable def bv442 : CertBound := ⟨true,true,⟨⟨(3317/299),(-1683/299),(0),(0)⟩,⟨(10/23),(-1/69),(0),(0)⟩,⟨(1),(-1/3),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv665 : CertBound := ⟨false,false,⟨⟨(1607/35615),(0),(0),(208/35615)⟩,⟨(73/170),(0),(0),(1/510)⟩,⟨(373/838),(0),(0),(-1/838)⟩,⟨(-1/2),(0),(0),(1/6)⟩,⟨(31/94),(0),(0),(-1/94)⟩⟩⟩
noncomputable def bv711 : CertBound := ⟨false,false,⟨⟨(887/11135),(0),(0),(112/11135)⟩,⟨(105/262),(0),(0),(1/262)⟩,⟨(73/170),(0),(0),(-1/510)⟩,⟨(-1/2),(0),(0),(1/6)⟩,⟨(31/94),(0),(0),(-1/94)⟩⟩⟩
noncomputable def bv735 : CertBound := ⟨false,false,⟨⟨(215681/1863433),(162441/1863433),(0),(0)⟩,⟨(402/913),(-1/913),(0),(0)⟩,⟨(761/1727),(1/5181),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv746 : CertBound := ⟨false,false,⟨⟨(100728/735839),(193103/735839),(0),(0)⟩,⟨(89/214),(1/214),(0),(0)⟩,⟨(223/529),(-1/529),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv751 : CertBound := ⟨false,false,⟨⟨(356680/2447159),(867844/2447159),(0),(0)⟩,⟨(761/1727),(1/5181),(0),(0)⟩,⟨(49/109),(-1/109),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv772 : CertBound := ⟨false,false,⟨⟨(2901217/14169794),(2384679/14169794),(0),(0)⟩,⟨(5498/13393),(1/13393),(0),(0)⟩,⟨(223/529),(-1/529),(0),(0)⟩,⟨(5/22),(1/22),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv780 : CertBound := ⟨false,false,⟨⟨(8171/31993),(22664/31993),(0),(0)⟩,⟨(89/214),(1/214),(0),(0)⟩,⟨(10/23),(-1/69),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv781 : CertBound := ⟨false,false,⟨⟨(1167/4454),(0),(0),(71/4454)⟩,⟨(105/262),(0),(0),(1/262)⟩,⟨(19/34),(0),(0),(-1/34)⟩,⟨(-1/2),(0),(0),(1/6)⟩,⟨(31/94),(0),(0),(-1/94)⟩⟩⟩
noncomputable def bv807 : CertBound := ⟨false,false,⟨⟨(13/34),(0),(0),(-7/170)⟩,⟨(73/170),(0),(0),(1/510)⟩,⟨(9/10),(0),(0),(-1/10)⟩,⟨(-1/2),(0),(0),(1/6)⟩,⟨(31/94),(0),(0),(-1/94)⟩⟩⟩
noncomputable def bv814 : CertBound := ⟨false,false,⟨⟨(537/1010),(0),(0),(-13/1010)⟩,⟨(83/202),(0),(0),(1/202)⟩,⟨(9/10),(0),(0),(-1/10)⟩,⟨(-1/2),(0),(0),(1/6)⟩,⟨(31/94),(0),(0),(-1/94)⟩⟩⟩
noncomputable def bv817 : CertBound := ⟨false,false,⟨⟨(753/1394),(0),(0),(91/1394)⟩,⟨(29/82),(0),(0),(1/82)⟩,⟨(19/34),(0),(0),(-1/34)⟩,⟨(-1/2),(0),(0),(1/6)⟩,⟨(31/94),(0),(0),(-1/94)⟩⟩⟩
noncomputable def bv819 : CertBound := ⟨false,false,⟨⟨(6293/11390),0,0,(931/34170)⟩,⟨(39/134),0,0,(1/402)⟩,⟨(15/34),0,0,(-1/34)⟩,⟨(83/202),0,0,(1/202)⟩,⟨(9/10),0,0,(-1/10)⟩⟩⟩
noncomputable def bv821 : CertBound := ⟨false,false,⟨⟨(47955895000/83153712699),(-16982000/9239301411),(0),(0)⟩,⟨(168/409),(1/409),(0),(0)⟩,⟨(1137/2714),(-1/8142),(0),(0)⟩,⟨(1809/6094),(1/6094),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv834 : CertBound := ⟨false,false,⟨⟨(12011/16798),0,0,(973/50394)⟩,⟨(29/74),0,0,(1/222)⟩,⟨(193/454),0,0,(-1/454)⟩,⟨(27/118),0,0,(1/118)⟩,⟨(121/430),0,0,(-1/430)⟩⟩⟩
noncomputable def bv836 : CertBound := ⟨false,false,⟨⟨(25/34),0,0,(-5/102)⟩,⟨(-1/2),0,0,(1/6)⟩,⟨(15/34),0,0,(-1/34)⟩,⟨(-1/10),0,0,(1/10)⟩,⟨(9/10),0,0,(-1/10)⟩⟩⟩
noncomputable def bv841 : CertBound := ⟨false,false,⟨⟨(2879947/3109850),0,0,(120883/3109850)⟩,⟨(29/74),0,0,(1/222)⟩,⟨(6941/16810),0,0,(-1/16810)⟩,⟨(27/118),0,0,(1/118)⟩,⟨(1191/4442),0,0,(-1/13326)⟩⟩⟩
noncomputable def bv843 : CertBound := ⟨false,false,⟨⟨(1),(0),(0),(0)⟩,⟨(-3/2),(0),(0),(1/2)⟩,⟨(-1/2),(0),(0),(1/6)⟩,⟨(-3/2),(0),(0),(1/2)⟩,⟨(-1/2),(0),(0),(1/6)⟩⟩⟩
noncomputable def bv856 : CertBound := ⟨false,false,⟨⟨(3/2),(0),(0),(1/10)⟩,⟨(-1/10),(0),(0),(1/10)⟩,⟨(9/10),(0),(0),(-1/10)⟩,⟨(-1/2),(0),(0),(1/6)⟩,⟨(15/34),(0),(0),(-1/34)⟩⟩⟩
noncomputable def bv876 : CertBound := ⟨false,false,⟨⟨(3317/299),(-1683/299),(0),(0)⟩,⟨(10/23),(-1/69),(0),(0)⟩,⟨(1),(-1/3),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv880 : CertBound := ⟨false,true,⟨⟨(-6957009/6237506),(6234467/6237506),0,0⟩,⟨(5/22),(1/22),0,0⟩,⟨(517/1249),(-1/1249),0,0⟩,⟨(1251/4667),(-1/14001),0,0⟩,⟨(4/13),(1/13),0,0⟩⟩⟩
noncomputable def bv884 : CertBound := ⟨false,true,⟨⟨(-1075846/1002947),(2931611/3008841),0,0⟩,⟨(5/22),(1/22),0,0⟩,⟨(517/1249),(-1/1249),0,0⟩,⟨(271/1006),(-1/1006),0,0⟩,⟨(4/13),(1/13),0,0⟩⟩⟩
noncomputable def bv885 : CertBound := ⟨false,true,⟨⟨(-1367629/1290421),(1248628/1290421),0,0⟩,⟨(5/22),(1/22),0,0⟩,⟨(7298/17677),(-1/17677),0,0⟩,⟨(271/1006),(-1/1006),0,0⟩,⟨(4/13),(1/13),0,0⟩⟩⟩
noncomputable def bv893 : CertBound := ⟨false,true,⟨⟨(-13726399/40543789),(23458324/40543789),0,0⟩,⟨(42/143),(1/429),0,0⟩,⟨(517/1249),(-1/1249),0,0⟩,⟨(1251/4667),(-1/14001),0,0⟩,⟨(4/13),(1/13),0,0⟩⟩⟩
noncomputable def bv895 : CertBound := ⟨false,true,⟨⟨(-12467855/39114933),(7387071/13038311),0,0⟩,⟨(42/143),(1/429),0,0⟩,⟨(517/1249),(-1/1249),0,0⟩,⟨(271/1006),(-1/1006),0,0⟩,⟨(4/13),(1/13),0,0⟩⟩⟩
noncomputable def bv896 : CertBound := ⟨false,true,⟨⟨(-1399514/4575129),(28175102/50326419),0,0⟩,⟨(42/143),(1/429),0,0⟩,⟨(7298/17677),(-1/17677),0,0⟩,⟨(271/1006),(-1/1006),0,0⟩,⟨(4/13),(1/13),0,0⟩⟩⟩
noncomputable def bv1131 : CertBound := ⟨false,true,⟨⟨(28448350/118788241),(9050/118788241),(0),(0)⟩,⟨(6265/14278),(-1/14278),(0),(0)⟩,⟨(761/1727),(1/5181),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv1139 : CertBound := ⟨false,true,⟨⟨(4495/15946),0,0,(95/6834)⟩,⟨(39/134),0,0,(1/402)⟩,⟨(15/34),0,0,(-1/34)⟩,⟨(83/202),0,0,(1/202)⟩,⟨(9/10),0,0,(-1/10)⟩⟩⟩
noncomputable def bv1146 : CertBound := ⟨false,true,⟨⟨(462273050/1111577051),(-149450/1111577051),(0),(0)⟩,⟨(1137/2714),(-1/8142),(0),(0)⟩,⟨(1272/3013),(1/3013),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv1149 : CertBound := ⟨false,true,⟨⟨(411421/870758),0,0,(2467/124394)⟩,⟨(29/74),0,0,(1/222)⟩,⟨(6941/16810),0,0,(-1/16810)⟩,⟨(27/118),0,0,(1/118)⟩,⟨(1191/4442),0,0,(-1/13326)⟩⟩⟩
noncomputable def bv1153 : CertBound := ⟨false,true,⟨⟨(3087972/5986825),(290501/2394730),(0),(0)⟩,⟨(4/13),(1/13),(0),(0)⟩,⟨(49/109),(-1/109),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv1157 : CertBound := ⟨false,true,⟨⟨(19056750/31877287),(-984250/31877287),(0),(0)⟩,⟨(89/214),(1/214),(0),(0)⟩,⟨(1137/2714),(-1/8142),(0),(0)⟩,⟨(16/59),(1/177),(0),(0)⟩,⟨(43/142),(-1/142),(0),(0)⟩⟩⟩
noncomputable def bv1175 : CertBound := ⟨false,true,⟨⟨(1163038479/896895659),(-317947186/896895659),0,0⟩,⟨(5/22),(1/22),0,0⟩,⟨(517/1249),(-1/1249),0,0⟩,⟨(1251/4667),(-1/14001),0,0⟩,⟨(89/214),(1/214),0,0⟩⟩⟩
noncomputable def bv1177 : CertBound := ⟨false,true,⟨⟨(2660286/2032855),(-1468807/4065710),0,0⟩,⟨(5/22),(1/22),0,0⟩,⟨(7298/17677),(-1/17677),0,0⟩,⟨(271/1006),(-1/1006),0,0⟩,⟨(89/214),(1/214),0,0⟩⟩⟩
noncomputable def bv1179 : CertBound := ⟨false,true,⟨⟨(4160513/3159970),(-579309/1579985),0,0⟩,⟨(5/22),(1/22),0,0⟩,⟨(517/1249),(-1/1249),0,0⟩,⟨(271/1006),(-1/1006),0,0⟩,⟨(89/214),(1/214),0,0⟩⟩⟩
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
open BindingNumeric20
theorem op0 : [lowerHistoryZero,lowerHistoryHN,lowerHistoryH7,lowerHistoryComplement lowerHistoryH9] = [bv371,bv843,bv260,bv440] := by
  simpa only [bv371,bv843,bv260,bv440] using BindingNumeric20.initial_base
theorem op257 : lowerHistoryRelaxedGoodness ⟨([1],[3,1]),(false,false)⟩ = some [bv3] := by
  decide +kernel
theorem op2 : lowerHistoryNormalization ([2],[3]) false false = bv856 := by
  norm_num [bv856, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op258 : lowerHistoryNecessary ⟨⟨([1,2],[3,1,3]),(true,true)⟩,false,false,none⟩ ([2],[3]) = some [bv21] := by
  decide +kernel
theorem op259 : lowerHistoryPull (lowerHistoryH7) ([2],[3]) false = bv275 := by
  norm_num [bv275, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op260 : lowerHistoryPull ((lowerHistoryComplement lowerHistoryH9)) ([2],[3]) false = bv442 := by
  norm_num [bv442, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op265 : lowerHistoryNormalization ([2,2],[3,1]) false false = bv817 := by
  norm_num [bv817, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op266 : lowerHistoryNecessary ⟨⟨([1,2,2],[3,1,3,1]),(false,false)⟩,false,true,some (false,([2],[1]),false)⟩ ([2,2],[3,1]) = some [bv5] := by
  decide +kernel
theorem op267 : lowerHistoryPull (lowerHistoryH7) ([2,2],[3,1]) false = bv250 := by
  norm_num [bv250, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op268 : lowerHistoryPull (lowerHistoryHN) ([2,2],[3,1]) false = bv817 := by
  norm_num [bv817, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op269 : lowerHistoryPull ((lowerHistoryComplement lowerHistoryH7)) ([2],[3]) false = bv1153 := by
  norm_num [bv1153, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op270 : lowerHistoryNormalization ([2,3],[3]) true true = bv425 := by
  norm_num [bv425, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
noncomputable def path596 : LowerHistoryPath := ⟨.right,2,[1],([2],[3]),false,[(([2],[1]),false)],([1,2,2],[3,1,3,1]),(false,false),false,2,⟨(1/2),(4/5),(3/4),(4/5)⟩,1⟩
noncomputable def raw596 : List (List CertBound) := [[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv275,bv442,bv817,bv5,bv250,bv817]]
noncomputable def expected596 : List (List CertBound) := [[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv275,bv442,bv817,bv5,bv250]]
theorem structural596 (ops : RootOps19.SourceOps) (b3 b5 b21 b250 b260 b275 b371 b440 b442 b817 b843 b856 : CertBound)
    (h0 : [lowerHistoryZero,lowerHistoryHN,lowerHistoryH7,lowerHistoryComplement lowerHistoryH9] = [b371,b843,b260,b440])
    (h257 : ops.relaxed ⟨([1],[3,1]),(false,false)⟩ = some [b3])
    (h2 : ops.normalization ([2],[3]) false false = b856)
    (h258 : ops.necessary ⟨⟨([1,2],[3,1,3]),(true,true)⟩,false,false,none⟩ ([2],[3]) = some [b21])
    (h259 : ops.pull (lowerHistoryH7) ([2],[3]) false = b275)
    (h260 : ops.pull ((lowerHistoryComplement lowerHistoryH9)) ([2],[3]) false = b442)
    (h265 : ops.normalization ([2,2],[3,1]) false false = b817)
    (h266 : ops.necessary ⟨⟨([1,2,2],[3,1,3,1]),(false,false)⟩,false,true,some (false,([2],[1]),false)⟩ ([2,2],[3,1]) = some [b5])
    (h267 : ops.pull (lowerHistoryH7) ([2,2],[3,1]) false = b250)
    (h268 : ops.pull (lowerHistoryHN) ([2,2],[3,1]) false = b817)
    : RootOps19.eval ops path596 = ([[b371,b843,b260,b440,b3,b856,b21,b275,b442,b817,b5,b250,b817]] : List (List CertBound)).map List.eraseDups := by
  have hc0 : lowerHistorySourceChoices ⟨⟨([1,2],[3,1,3]),(true,true)⟩,false,false,none⟩ ([2],[1]) = [[lowerHistoryH7,(lowerHistoryComplement lowerHistoryH9)]] := by rfl
  have hf0 : decide ((([2],[1]) : LowerLabel) ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])]) = false := by decide
  have he0 : decide (([3] : List ℕ+) ≠ []) = true := rfl
  have he1 : decide (([1] : List ℕ+) ≠ []) = true := rfl
  have he2 : decide (([] : List ℕ+) ≠ []) = false := rfl
  have hidpure (x : List (List CertBound)) : (pure x : Id _).run = x := rfl
  simp only [RootOps19.eval, path596, h0, h257, h2, h258, h259, h260, h265, h266, h267, h268, hc0, hf0, he0, he1, he2, reduceCtorEq, show (2 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 2 from by decide, show (4 : ℕ) ≠ 1 from by decide, show (4 : ℕ) ≠ 2 from by decide, Bool.decide_and, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, decide_false, decide_true, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true, Bool.false_or, Bool.true_or, or_false, true_or, or_true, eq_self_iff_true, List.reverseAux_cons, List.reverseAux_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.length, List.forIn_cons, List.forIn_nil, pure_bind, lowerHistoryFinalCuts, lowerHistoryInitialState, lowerHistoryRawStep, lowerHistoryAdvance, lowerHistoryOrient, List.map, List.flatMap, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, hidpure]
theorem rawSource596 : lowerHistorySourcePremises path596 = raw596.map List.eraseDups := by
  rw [← RootOps19.actual_eval]
  exact structural596 RootOps19.actualOps bv3 bv5 bv21 bv250 bv260 bv275 bv371 bv440 bv442 bv817 bv843 bv856 op0 op257 op2 op258 op259 op260 op265 op266 op267 op268
theorem dedup596 : raw596.map List.eraseDups = expected596 := by
  decide +kernel
theorem source596 : lowerHistorySourcePremises path596 = expected596 := (rawSource596).trans (dedup596)
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
open Freiman
namespace M7SplitSep17
namespace BoundCompact16
set_option maxRecDepth 30000

def emptyBound : CertBound :=
  ⟨true,false,⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩⟩

theorem bound_of_option (id : ℕ) (target : CertBound)
    (h : lowerHistoryBounds[id - 1]? = some target) :
    lowerHistoryBound id = target := by
  unfold lowerHistoryBound
  exact (congrArg (fun o : Option CertBound => o.getD emptyBound) h).trans rfl

theorem size01 : lowerHistoryBounds01.size = 200 := by rfl
theorem size02 : lowerHistoryBounds02.size = 200 := by rfl
theorem size03 : lowerHistoryBounds03.size = 200 := by rfl
theorem size04 : lowerHistoryBounds04.size = 200 := by rfl
theorem size05 : lowerHistoryBounds05.size = 200 := by rfl

theorem global_to_chunk1 (i : ℕ) (hi : i < 200) :
    lowerHistoryBounds[i]? = lowerHistoryBounds01[i]? := by
  unfold lowerHistoryBounds
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03 ++ lowerHistoryBounds04 ++ lowerHistoryBounds05)
    (by simp only [Array.size_append, size01, size02, size03, size04, size05]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03 ++ lowerHistoryBounds04)
    (by simp only [Array.size_append, size01, size02, size03, size04]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03)
    (by simp only [Array.size_append, size01, size02, size03]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02)
    (by simp only [Array.size_append, size01, size02]; omega)]
  exact Array.getElem?_append_left (by rw [size01]; omega)

theorem global_to_chunk2 (i : ℕ) (hi : i < 200) :
    lowerHistoryBounds[200 + i]? = lowerHistoryBounds02[i]? := by
  unfold lowerHistoryBounds
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03 ++ lowerHistoryBounds04 ++ lowerHistoryBounds05)
    (by simp only [Array.size_append, size01, size02, size03, size04, size05]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03 ++ lowerHistoryBounds04)
    (by simp only [Array.size_append, size01, size02, size03, size04]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03)
    (by simp only [Array.size_append, size01, size02, size03]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02)
    (by simp only [Array.size_append, size01, size02]; omega)]
  rw [Array.getElem?_append_right (xs := lowerHistoryBounds01) (by rw [size01]; omega), size01]
  exact congrArg (fun j => lowerHistoryBounds02[j]?) (by omega)

theorem global_to_chunk3 (i : ℕ) (hi : i < 200) :
    lowerHistoryBounds[400 + i]? = lowerHistoryBounds03[i]? := by
  unfold lowerHistoryBounds
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03 ++ lowerHistoryBounds04 ++ lowerHistoryBounds05)
    (by simp only [Array.size_append, size01, size02, size03, size04, size05]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03 ++ lowerHistoryBounds04)
    (by simp only [Array.size_append, size01, size02, size03, size04]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03)
    (by simp only [Array.size_append, size01, size02, size03]; omega)]
  rw [Array.getElem?_append_right (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02)
    (by simp only [Array.size_append, size01, size02]; omega)]
  simp only [Array.size_append, size01, size02]
  exact congrArg (fun j => lowerHistoryBounds03[j]?) (by omega)

theorem global_to_chunk4 (i : ℕ) (hi : i < 200) :
    lowerHistoryBounds[600 + i]? = lowerHistoryBounds04[i]? := by
  unfold lowerHistoryBounds
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03 ++ lowerHistoryBounds04 ++ lowerHistoryBounds05)
    (by simp only [Array.size_append, size01, size02, size03, size04, size05]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03 ++ lowerHistoryBounds04)
    (by simp only [Array.size_append, size01, size02, size03, size04]; omega)]
  rw [Array.getElem?_append_right (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03)
    (by simp only [Array.size_append, size01, size02, size03]; omega)]
  simp only [Array.size_append, size01, size02, size03]
  exact congrArg (fun j => lowerHistoryBounds04[j]?) (by omega)

theorem global_to_chunk5 (i : ℕ) (hi : i < 200) :
    lowerHistoryBounds[800 + i]? = lowerHistoryBounds05[i]? := by
  unfold lowerHistoryBounds
  rw [Array.getElem?_append_left (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03 ++ lowerHistoryBounds04 ++ lowerHistoryBounds05)
    (by simp only [Array.size_append, size01, size02, size03, size04, size05]; omega)]
  rw [Array.getElem?_append_right (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03 ++ lowerHistoryBounds04)
    (by simp only [Array.size_append, size01, size02, size03, size04]; omega)]
  simp only [Array.size_append, size01, size02, size03, size04]
  exact congrArg (fun j => lowerHistoryBounds05[j]?) (by omega)

theorem global_to_chunk6 (i : ℕ) :
    lowerHistoryBounds[1000 + i]? = lowerHistoryBounds06[i]? := by
  unfold lowerHistoryBounds
  rw [Array.getElem?_append_right (xs := lowerHistoryBounds01 ++ lowerHistoryBounds02 ++ lowerHistoryBounds03 ++ lowerHistoryBounds04 ++ lowerHistoryBounds05)
    (by simp only [Array.size_append, size01, size02, size03, size04, size05]; omega)]
  simp only [Array.size_append, size01, size02, size03, size04, size05]
  exact congrArg (fun j => lowerHistoryBounds06[j]?) (by omega)

end BoundCompact16
namespace PremiseCompact50

variable {α : Type} (a b c d e f : Array α)
  (ha : a.size = 200) (hb : b.size = 200) (hc : c.size = 200)
  (hd : d.size = 200) (he : e.size = 200)
include ha hb hc hd he

theorem lookup_chunk1 (i : ℕ) (hi : i < 200) :
    (a ++ b ++ c ++ d ++ e ++ f)[i]? = a[i]? := by
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d ++ e)
    (by simp only [Array.size_append, ha, hb, hc, hd, he]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d)
    (by simp only [Array.size_append, ha, hb, hc, hd]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b ++ c)
    (by simp only [Array.size_append, ha, hb, hc]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b)
    (by simp only [Array.size_append, ha, hb]; omega)]
  exact Array.getElem?_append_left (xs := a) (by omega)

theorem lookup_chunk2 (i : ℕ) (hi : i < 200) :
    (a ++ b ++ c ++ d ++ e ++ f)[200 + i]? = b[i]? := by
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d ++ e)
    (by simp only [Array.size_append, ha, hb, hc, hd, he]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d)
    (by simp only [Array.size_append, ha, hb, hc, hd]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b ++ c)
    (by simp only [Array.size_append, ha, hb, hc]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b)
    (by simp only [Array.size_append, ha, hb]; omega)]
  rw [Array.getElem?_append_right (xs := a) (by omega), ha]
  exact congrArg (fun j => b[j]?) (by omega)

end PremiseCompact50
namespace WitnessCompact16
set_option maxRecDepth 30000

def witnessShape (w : CertWitness) : CertBound × CertBound × CertRectangle :=
  (w.lowerBound, w.upperBound, w.rectangle)

def emptyWitness : CertWitness :=
  ⟨lowerHistoryBound 0, lowerHistoryBound 0, ⟨0,1,0,1⟩,
    fun _ _ => ⟨0,0,0,0⟩, fun _ _ => 0⟩

theorem lowerHistoryWitness_def (id : ℕ) :
    lowerHistoryWitness id =
      (lowerHistoryWitnesses[id - 1]?).getD emptyWitness := by
  rfl

theorem projections_of_shape (w : CertWitness) (l u : CertBound)
    (r : CertRectangle) (h : witnessShape w = (l, u, r)) :
    w.lowerBound = l ∧ w.upperBound = u ∧ w.rectangle = r := by
  simpa only [witnessShape, Prod.mk.injEq] using h

theorem shape_of_global_option (id : ℕ)
    (target : CertBound × CertBound × CertRectangle)
    (h : (lowerHistoryWitnesses[id - 1]?).map witnessShape = some target) :
    witnessShape (lowerHistoryWitness id) = target := by
  have hs : witnessShape ((lowerHistoryWitnesses[id - 1]?).getD emptyWitness) =
      target := by
    cases ho : lowerHistoryWitnesses[id - 1]? <;> simp_all
  exact (congrArg witnessShape (lowerHistoryWitness_def id)).trans hs

theorem projection_of_global_option (id : ℕ)
    (l u : CertBound) (r : CertRectangle)
    (h : (lowerHistoryWitnesses[id - 1]?).map witnessShape = some (l, u, r)) :
    (lowerHistoryWitness id).lowerBound = l ∧
    (lowerHistoryWitness id).upperBound = u ∧
    (lowerHistoryWitness id).rectangle = r := by
  exact projections_of_shape _ _ _ _ (shape_of_global_option id (l, u, r) h)

theorem size01 : lowerHistoryWitnesses01.size = 200 := by rfl
theorem size02 : lowerHistoryWitnesses02.size = 200 := by rfl
theorem size03 : lowerHistoryWitnesses03.size = 200 := by rfl
theorem size04 : lowerHistoryWitnesses04.size = 200 := by rfl
theorem size05 : lowerHistoryWitnesses05.size = 200 := by rfl

theorem global_to_chunk5 (i : ℕ) (hi : i < 200) :
    lowerHistoryWitnesses[800 + i]? = lowerHistoryWitnesses05[i]? := by
  unfold lowerHistoryWitnesses
  rw [Array.getElem?_append_left (xs := lowerHistoryWitnesses01 ++ lowerHistoryWitnesses02 ++ lowerHistoryWitnesses03 ++ lowerHistoryWitnesses04 ++ lowerHistoryWitnesses05)
    (by simp only [Array.size_append, size01, size02, size03, size04, size05]; omega)]
  rw [Array.getElem?_append_right (xs := lowerHistoryWitnesses01 ++ lowerHistoryWitnesses02 ++ lowerHistoryWitnesses03 ++ lowerHistoryWitnesses04)
    (by simp only [Array.size_append, size01, size02, size03, size04]; omega)]
  simp only [Array.size_append, size01, size02, size03, size04]
  exact congrArg (fun j => lowerHistoryWitnesses05[j]?) (by omega)

theorem global_to_chunk6 (i : ℕ) :
    lowerHistoryWitnesses[1000 + i]? = lowerHistoryWitnesses06[i]? := by
  unfold lowerHistoryWitnesses
  rw [Array.getElem?_append_right (xs := lowerHistoryWitnesses01 ++ lowerHistoryWitnesses02 ++ lowerHistoryWitnesses03 ++ lowerHistoryWitnesses04 ++ lowerHistoryWitnesses05)
    (by simp only [Array.size_append, size01, size02, size03, size04, size05]; omega)]
  simp only [Array.size_append, size01, size02, size03, size04, size05]
  exact congrArg (fun j => lowerHistoryWitnesses06[j]?) (by omega)

end WitnessCompact16
namespace BindingIds19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def extras (p : LowerHistoryPath) (branch : Nat) : List CertBound :=
  let comp := (lowerHistoryEndpointComparisons p)[branch]?.getD ([],.automatic)
  comp.1 ++ (match comp.2 with | .bound b => [lowerHistoryComplement b] | _ => [])

def residualIds (src ext : List (List Nat)) (r : LowerHistoryRecord) : List Nat :=
  if r.endpointBranch < 0 then src[r.alternative]?.getD []
  else src[r.alternative]?.getD [] ++ ext[r.endpointBranch.toNat]?.getD []

instance survivorDecidable (p : LowerHistoryPath) : Decidable (lowerHistorySurvivor p) := by
  unfold lowerHistorySurvivor
  infer_instance

def recordCheck (p : LowerHistoryPath) (src ext : List (List Nat))
    (wids : Nat → Nat × Nat) (preIDs : Nat → List Nat) (np nw : Nat) (r : LowerHistoryRecord) : Bool :=
  if r.survivor then decide (lowerHistorySurvivor p ∧ r.alternative = 0) else
  decide (0 < r.premiseId ∧ r.premiseId ≤ np ∧
    0 < r.witnessId ∧ r.witnessId ≤ nw ∧
    (r.endpointBranch < 0 ∨ r.endpointBranch.toNat < ext.length) ∧
    (preIDs r.premiseId).toFinset = (residualIds src ext r).toFinset ∧
    (wids r.witnessId).1 ∈ preIDs r.premiseId ∧
    (wids r.witnessId).2 ∈ preIDs r.premiseId)

theorem map_getD (xs : List (List Nat)) (i : Nat) :
    ((xs.map (List.map lowerHistoryBound))[i]?).getD [] =
      (xs[i]?.getD []).map lowerHistoryBound := by
  cases h : xs[i]? <;> simp [List.getElem?_map, h]

theorem mapped_finset_congr (a b : List Nat) (h : a.toFinset = b.toFinset) :
    (a.map lowerHistoryBound).toFinset = (b.map lowerHistoryBound).toFinset := by
  have hm : ∀ x, x ∈ a ↔ x ∈ b := by
    intro x
    simpa only [List.mem_toFinset] using
      (Iff.of_eq (congrArg (fun s : Finset Nat => x ∈ s) h))
  ext x
  simp only [List.mem_toFinset, List.mem_map, hm]

theorem residual_values (p : LowerHistoryPath) (src ext : List (List Nat))
    (r : LowerHistoryRecord)
    (hs : lowerHistorySourcePremises p = src.map (List.map lowerHistoryBound))
    (he : (List.range ext.length).map (extras p) = ext.map (List.map lowerHistoryBound))
    (hb : r.endpointBranch < 0 ∨ r.endpointBranch.toNat < ext.length) :
    (lowerHistoryResidual p r.alternative r.endpointBranch).toFinset =
      ((residualIds src ext r).map lowerHistoryBound).toFinset := by
  by_cases hn : r.endpointBranch < 0
  · simp only [lowerHistoryResidual, residualIds, hn, ↓reduceIte, hs, map_getD]
  · have hbi : r.endpointBranch.toNat < ext.length := hb.resolve_left hn
    have hget : extras p r.endpointBranch.toNat =
        (ext[r.endpointBranch.toNat]?.getD []).map lowerHistoryBound := by
      have hm := congrArg (fun bs : List (List CertBound) => bs[r.endpointBranch.toNat]?.getD []) he
      simpa [List.getElem?_map, List.getElem?_range, hbi, map_getD] using hm
    have hdup (bs : List CertBound) : bs.eraseDups.toFinset = bs.toFinset := by
      ext b
      simp only [List.mem_toFinset, List.mem_eraseDups]
    simp only [lowerHistoryResidual, hn, ↓reduceIte]
    rw [hdup]
    rw [List.append_assoc]
    change ((lowerHistorySourcePremises p)[r.alternative]?.getD [] ++
      extras p r.endpointBranch.toNat).toFinset = _
    rw [hs, map_getD, hget]
    simp only [residualIds, hn, ↓reduceIte, List.map_append]

theorem recordCheck_sound (p : LowerHistoryPath) (src ext : List (List Nat))
    (wids : Nat → Nat × Nat) (preIDs : Nat → List Nat) (np nw : Nat) (r : LowerHistoryRecord)
    (hz : lowerHistoryPremises.size = np ∧ lowerHistoryWitnesses.size = nw)
    (hs : lowerHistorySourcePremises p = src.map (List.map lowerHistoryBound))
    (he : (List.range ext.length).map (extras p) = ext.map (List.map lowerHistoryBound))
    (hprem : r.survivor = false → lowerHistoryPremise r.premiseId =
      (preIDs r.premiseId).map lowerHistoryBound)
    (hw : r.survivor = false →
      (lowerHistoryWitness r.witnessId).lowerBound = lowerHistoryBound (wids r.witnessId).1 ∧
      (lowerHistoryWitness r.witnessId).upperBound = lowerHistoryBound (wids r.witnessId).2 ∧
      (lowerHistoryWitness r.witnessId).rectangle = p.rectangle)
    (hc : recordCheck p src ext wids preIDs np nw r = true) : lowerHistoryRecordBinding p r := by
  cases hr : r.survivor
  · simp only [recordCheck, hr, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
    rcases hc with ⟨hp, hps, hwpos, hws, hb, hf, hl, hu⟩
    have hres := residual_values p src ext r hs he hb
    have hw' := hw hr
    have hpre := hprem hr
    simp only [lowerHistoryRecordBinding, hr, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hp, ?_, hwpos, ?_, ?_, ?_, ?_, hw'.2.2⟩
    · rwa [hz.1]
    · rwa [hz.2]
    · rw [hpre]
      exact (mapped_finset_congr _ _ hf).trans hres.symm
    · rw [hw'.1, hpre]
      exact List.mem_map.mpr ⟨_, hl, rfl⟩
    · rw [hw'.2.1, hpre]
      exact List.mem_map.mpr ⟨_, hu, rfl⟩
  · simpa only [recordCheck, lowerHistoryRecordBinding, hr, ↓reduceIte, decide_eq_true_eq] using hc

theorem pathBinding_from_ids (p : LowerHistoryPath) (src ext : List (List Nat))
    (rs : List LowerHistoryRecord) (wids : Nat → Nat × Nat) (preIDs : Nat → List Nat) (np nw : Nat)
    (hz : lowerHistoryPremises.size = np ∧ lowerHistoryWitnesses.size = nw)
    (hs : lowerHistorySourcePremises p = src.map (List.map lowerHistoryBound))
    (he : (List.range ext.length).map (extras p) = ext.map (List.map lowerHistoryBound))
    (hrs : lowerHistoryRecordsFor p = rs) (hlen : p.alternatives = src.length)
    (hprem : ∀ r ∈ rs, r.survivor = false → lowerHistoryPremise r.premiseId =
      (preIDs r.premiseId).map lowerHistoryBound)
    (hw : ∀ r ∈ rs, r.survivor = false →
      (lowerHistoryWitness r.witnessId).lowerBound = lowerHistoryBound (wids r.witnessId).1 ∧
      (lowerHistoryWitness r.witnessId).upperBound = lowerHistoryBound (wids r.witnessId).2 ∧
      (lowerHistoryWitness r.witnessId).rectangle = p.rectangle)
    (hcheck : rs.all (recordCheck p src ext wids preIDs np nw) = true)
    (hcover : lowerHistoryRecordCoverage p) : lowerHistoryPathBinding p := by
  refine ⟨?_, ?_, hcover⟩
  · simpa [hs] using hlen
  · intro r hr
    rw [hrs] at hr
    exact recordCheck_sound p src ext wids preIDs np nw r hz hs he (hprem r hr) (hw r hr)
      ((List.all_eq_true.mp hcheck) r hr)
end BindingIds19
namespace BatchCoverage15

def coverageCheck (p : LowerHistoryPath) (rs : List LowerHistoryRecord) (ai : ℕ) : Bool :=
  rs.any (fun r => decide (r.alternative = ai ∧ r.endpointBranch < 0)) ||
    (decide (p.catalog ≠ .initial ∧ p.row ≠ 4) &&
      ((lowerHistoryEndpointComparisons p).zipIdx.all fun (cg,bi) =>
        decide (cg.2 = .automatic) || rs.any fun r =>
          decide (r.alternative = ai ∧ r.endpointBranch = (bi : ℤ) ∧ r.survivor = false)))

theorem coverage_sound (p : LowerHistoryPath) (rs : List LowerHistoryRecord)
    (hrs : lowerHistoryRecordsFor p = rs)
    (hlen : p.alternatives = (lowerHistorySourcePremises p).length)
    (hcheck : (List.range p.alternatives).all (coverageCheck p rs) = true) :
    lowerHistoryRecordCoverage p := by
  intro ai hai
  have hai' : ai < p.alternatives := by rwa [hlen]
  have ha := (List.all_eq_true.mp hcheck) ai (List.mem_range.mpr hai')
  simp only [coverageCheck, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    List.all_eq_true, decide_eq_true_eq] at ha
  rcases ha with ha | ⟨⟨hi,hr⟩,hc⟩
  · left
    obtain ⟨r,hm,halt,hbranch⟩ := ha
    exact ⟨r,Eq.mpr (congrArg (fun zs : List LowerHistoryRecord => r ∈ zs) hrs) hm,
      halt,hbranch⟩
  · right
    refine ⟨hi,hr,?_⟩
    intro bi cs g hget hna
    have hm : ((cs,g),bi) ∈ (lowerHistoryEndpointComparisons p).zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr hget
    rcases hc ((cs,g),bi) hm with hauto | hw
    · exact False.elim (hna hauto)
    · obtain ⟨r,hm,hrest⟩ := hw
      exact ⟨r,Eq.mpr (congrArg (fun zs : List LowerHistoryRecord => r ∈ zs) hrs) hm,hrest⟩

end BatchCoverage15
namespace BatchLookup20
theorem nonleft_catalogs :
  (∀ r ∈ lowerHistoryRecordsR.toList, r.catalog ≠ .left) ∧
  (∀ r ∈ lowerHistoryRecordsM.toList, r.catalog ≠ .left) ∧
  (∀ r ∈ lowerHistoryRecordsX.toList, r.catalog ≠ .left) ∧
  (∀ r ∈ lowerHistoryRecordsH.toList, r.catalog ≠ .left) := by
  decide +kernel
theorem filter_nonleft (xs : List LowerHistoryRecord)
    (h : ∀ r ∈ xs, r.catalog ≠ .left) (id : Nat) :
    xs.filter (fun r => decide (r.catalog = .left ∧ r.pathId = id)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  simpa only [decide_eq_true_eq] using (show ¬ (r.catalog = .left ∧ r.pathId = id) from fun hri => h r hr hri.1)
theorem left_filter (id : Nat) :
    lowerHistoryRecordsFor (⟨.left,id,[],([],[]),false,[],([],[]),(false,false),false,0,⟨0,0,0,0⟩,0⟩ : LowerHistoryPath) =
      lowerHistoryRecordsL.toList.filter (fun r => decide (r.catalog = .left ∧ r.pathId = id)) := by
  unfold lowerHistoryRecordsFor lowerHistoryRecords
  simp only [Array.toList_append, List.filter_append]
  rw [filter_nonleft _ nonleft_catalogs.1,
      filter_nonleft _ nonleft_catalogs.2.1,
      filter_nonleft _ nonleft_catalogs.2.2.1,
      filter_nonleft _ nonleft_catalogs.2.2.2]
  simp only [List.append_nil]
end BatchLookup20
theorem premise_size : lowerHistoryPremises.size = 1025 := by
  simp only [lowerHistoryPremises, Array.size_append]
  rfl
theorem witness_size : lowerHistoryWitnesses.size = 1194 := by
  simp only [lowerHistoryWitnesses, Array.size_append]
  rfl
end M7SplitSep17

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
theorem bound3 : lowerHistoryBound 3 = bv3 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds01[2]? = some bv3 := Eq.refl (some bv3)
  exact (BoundCompact16.global_to_chunk1 2 (by decide)).trans hl
theorem bound5 : lowerHistoryBound 5 = bv5 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds01[4]? = some bv5 := Eq.refl (some bv5)
  exact (BoundCompact16.global_to_chunk1 4 (by decide)).trans hl
theorem bound7 : lowerHistoryBound 7 = bv7 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds01[6]? = some bv7 := Eq.refl (some bv7)
  exact (BoundCompact16.global_to_chunk1 6 (by decide)).trans hl
theorem bound8 : lowerHistoryBound 8 = bv8 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds01[7]? = some bv8 := Eq.refl (some bv8)
  exact (BoundCompact16.global_to_chunk1 7 (by decide)).trans hl
theorem bound19 : lowerHistoryBound 19 = bv19 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds01[18]? = some bv19 := Eq.refl (some bv19)
  exact (BoundCompact16.global_to_chunk1 18 (by decide)).trans hl
theorem bound21 : lowerHistoryBound 21 = bv21 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds01[20]? = some bv21 := Eq.refl (some bv21)
  exact (BoundCompact16.global_to_chunk1 20 (by decide)).trans hl
theorem bound34 : lowerHistoryBound 34 = bv34 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds01[33]? = some bv34 := Eq.refl (some bv34)
  exact (BoundCompact16.global_to_chunk1 33 (by decide)).trans hl
theorem bound44 : lowerHistoryBound 44 = bv44 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds01[43]? = some bv44 := Eq.refl (some bv44)
  exact (BoundCompact16.global_to_chunk1 43 (by decide)).trans hl
theorem bound170 : lowerHistoryBound 170 = bv170 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds01[169]? = some bv170 := Eq.refl (some bv170)
  exact (BoundCompact16.global_to_chunk1 169 (by decide)).trans hl
theorem bound191 : lowerHistoryBound 191 = bv191 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds01[190]? = some bv191 := Eq.refl (some bv191)
  exact (BoundCompact16.global_to_chunk1 190 (by decide)).trans hl
theorem bound239 : lowerHistoryBound 239 = bv239 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds02[38]? = some bv239 := Eq.refl (some bv239)
  exact (BoundCompact16.global_to_chunk2 38 (by decide)).trans hl
theorem bound250 : lowerHistoryBound 250 = bv250 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds02[49]? = some bv250 := Eq.refl (some bv250)
  exact (BoundCompact16.global_to_chunk2 49 (by decide)).trans hl
theorem bound259 : lowerHistoryBound 259 = bv259 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds02[58]? = some bv259 := Eq.refl (some bv259)
  exact (BoundCompact16.global_to_chunk2 58 (by decide)).trans hl
theorem bound260 : lowerHistoryBound 260 = bv260 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds02[59]? = some bv260 := Eq.refl (some bv260)
  exact (BoundCompact16.global_to_chunk2 59 (by decide)).trans hl
theorem bound267 : lowerHistoryBound 267 = bv267 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds02[66]? = some bv267 := Eq.refl (some bv267)
  exact (BoundCompact16.global_to_chunk2 66 (by decide)).trans hl
theorem bound271 : lowerHistoryBound 271 = bv271 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds02[70]? = some bv271 := Eq.refl (some bv271)
  exact (BoundCompact16.global_to_chunk2 70 (by decide)).trans hl
theorem bound275 : lowerHistoryBound 275 = bv275 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds02[74]? = some bv275 := Eq.refl (some bv275)
  exact (BoundCompact16.global_to_chunk2 74 (by decide)).trans hl
theorem bound283 : lowerHistoryBound 283 = bv283 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds02[82]? = some bv283 := Eq.refl (some bv283)
  exact (BoundCompact16.global_to_chunk2 82 (by decide)).trans hl
theorem bound284 : lowerHistoryBound 284 = bv284 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds02[83]? = some bv284 := Eq.refl (some bv284)
  exact (BoundCompact16.global_to_chunk2 83 (by decide)).trans hl
theorem bound371 : lowerHistoryBound 371 = bv371 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds02[170]? = some bv371 := Eq.refl (some bv371)
  exact (BoundCompact16.global_to_chunk2 170 (by decide)).trans hl
theorem bound416 : lowerHistoryBound 416 = bv416 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds03[15]? = some bv416 := Eq.refl (some bv416)
  exact (BoundCompact16.global_to_chunk3 15 (by decide)).trans hl
theorem bound420 : lowerHistoryBound 420 = bv420 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds03[19]? = some bv420 := Eq.refl (some bv420)
  exact (BoundCompact16.global_to_chunk3 19 (by decide)).trans hl
theorem bound422 : lowerHistoryBound 422 = bv422 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds03[21]? = some bv422 := Eq.refl (some bv422)
  exact (BoundCompact16.global_to_chunk3 21 (by decide)).trans hl
theorem bound425 : lowerHistoryBound 425 = bv425 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds03[24]? = some bv425 := Eq.refl (some bv425)
  exact (BoundCompact16.global_to_chunk3 24 (by decide)).trans hl
theorem bound429 : lowerHistoryBound 429 = bv429 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds03[28]? = some bv429 := Eq.refl (some bv429)
  exact (BoundCompact16.global_to_chunk3 28 (by decide)).trans hl
theorem bound436 : lowerHistoryBound 436 = bv436 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds03[35]? = some bv436 := Eq.refl (some bv436)
  exact (BoundCompact16.global_to_chunk3 35 (by decide)).trans hl
theorem bound440 : lowerHistoryBound 440 = bv440 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds03[39]? = some bv440 := Eq.refl (some bv440)
  exact (BoundCompact16.global_to_chunk3 39 (by decide)).trans hl
theorem bound442 : lowerHistoryBound 442 = bv442 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds03[41]? = some bv442 := Eq.refl (some bv442)
  exact (BoundCompact16.global_to_chunk3 41 (by decide)).trans hl
theorem bound665 : lowerHistoryBound 665 = bv665 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds04[64]? = some bv665 := Eq.refl (some bv665)
  exact (BoundCompact16.global_to_chunk4 64 (by decide)).trans hl
theorem bound711 : lowerHistoryBound 711 = bv711 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds04[110]? = some bv711 := Eq.refl (some bv711)
  exact (BoundCompact16.global_to_chunk4 110 (by decide)).trans hl
theorem bound735 : lowerHistoryBound 735 = bv735 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds04[134]? = some bv735 := Eq.refl (some bv735)
  exact (BoundCompact16.global_to_chunk4 134 (by decide)).trans hl
theorem bound746 : lowerHistoryBound 746 = bv746 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds04[145]? = some bv746 := Eq.refl (some bv746)
  exact (BoundCompact16.global_to_chunk4 145 (by decide)).trans hl
theorem bound751 : lowerHistoryBound 751 = bv751 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds04[150]? = some bv751 := Eq.refl (some bv751)
  exact (BoundCompact16.global_to_chunk4 150 (by decide)).trans hl
theorem bound772 : lowerHistoryBound 772 = bv772 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds04[171]? = some bv772 := Eq.refl (some bv772)
  exact (BoundCompact16.global_to_chunk4 171 (by decide)).trans hl
theorem bound780 : lowerHistoryBound 780 = bv780 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds04[179]? = some bv780 := Eq.refl (some bv780)
  exact (BoundCompact16.global_to_chunk4 179 (by decide)).trans hl
theorem bound781 : lowerHistoryBound 781 = bv781 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds04[180]? = some bv781 := Eq.refl (some bv781)
  exact (BoundCompact16.global_to_chunk4 180 (by decide)).trans hl
theorem bound807 : lowerHistoryBound 807 = bv807 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[6]? = some bv807 := Eq.refl (some bv807)
  exact (BoundCompact16.global_to_chunk5 6 (by decide)).trans hl
theorem bound814 : lowerHistoryBound 814 = bv814 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[13]? = some bv814 := Eq.refl (some bv814)
  exact (BoundCompact16.global_to_chunk5 13 (by decide)).trans hl
theorem bound817 : lowerHistoryBound 817 = bv817 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[16]? = some bv817 := Eq.refl (some bv817)
  exact (BoundCompact16.global_to_chunk5 16 (by decide)).trans hl
theorem bound819 : lowerHistoryBound 819 = bv819 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[18]? = some bv819 := Eq.refl (some bv819)
  exact (BoundCompact16.global_to_chunk5 18 (by decide)).trans hl
theorem bound821 : lowerHistoryBound 821 = bv821 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[20]? = some bv821 := Eq.refl (some bv821)
  exact (BoundCompact16.global_to_chunk5 20 (by decide)).trans hl
theorem bound834 : lowerHistoryBound 834 = bv834 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[33]? = some bv834 := Eq.refl (some bv834)
  exact (BoundCompact16.global_to_chunk5 33 (by decide)).trans hl
theorem bound836 : lowerHistoryBound 836 = bv836 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[35]? = some bv836 := Eq.refl (some bv836)
  exact (BoundCompact16.global_to_chunk5 35 (by decide)).trans hl
theorem bound841 : lowerHistoryBound 841 = bv841 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[40]? = some bv841 := Eq.refl (some bv841)
  exact (BoundCompact16.global_to_chunk5 40 (by decide)).trans hl
theorem bound843 : lowerHistoryBound 843 = bv843 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[42]? = some bv843 := Eq.refl (some bv843)
  exact (BoundCompact16.global_to_chunk5 42 (by decide)).trans hl
theorem bound856 : lowerHistoryBound 856 = bv856 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[55]? = some bv856 := Eq.refl (some bv856)
  exact (BoundCompact16.global_to_chunk5 55 (by decide)).trans hl
theorem bound876 : lowerHistoryBound 876 = bv876 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[75]? = some bv876 := Eq.refl (some bv876)
  exact (BoundCompact16.global_to_chunk5 75 (by decide)).trans hl
theorem bound880 : lowerHistoryBound 880 = bv880 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[79]? = some bv880 := Eq.refl (some bv880)
  exact (BoundCompact16.global_to_chunk5 79 (by decide)).trans hl
theorem bound884 : lowerHistoryBound 884 = bv884 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[83]? = some bv884 := Eq.refl (some bv884)
  exact (BoundCompact16.global_to_chunk5 83 (by decide)).trans hl
theorem bound885 : lowerHistoryBound 885 = bv885 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[84]? = some bv885 := Eq.refl (some bv885)
  exact (BoundCompact16.global_to_chunk5 84 (by decide)).trans hl
theorem bound893 : lowerHistoryBound 893 = bv893 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[92]? = some bv893 := Eq.refl (some bv893)
  exact (BoundCompact16.global_to_chunk5 92 (by decide)).trans hl
theorem bound895 : lowerHistoryBound 895 = bv895 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[94]? = some bv895 := Eq.refl (some bv895)
  exact (BoundCompact16.global_to_chunk5 94 (by decide)).trans hl
theorem bound896 : lowerHistoryBound 896 = bv896 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds05[95]? = some bv896 := Eq.refl (some bv896)
  exact (BoundCompact16.global_to_chunk5 95 (by decide)).trans hl
theorem bound1131 : lowerHistoryBound 1131 = bv1131 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds06[130]? = some bv1131 := Eq.refl (some bv1131)
  exact (BoundCompact16.global_to_chunk6 130).trans hl
theorem bound1139 : lowerHistoryBound 1139 = bv1139 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds06[138]? = some bv1139 := Eq.refl (some bv1139)
  exact (BoundCompact16.global_to_chunk6 138).trans hl
theorem bound1146 : lowerHistoryBound 1146 = bv1146 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds06[145]? = some bv1146 := Eq.refl (some bv1146)
  exact (BoundCompact16.global_to_chunk6 145).trans hl
theorem bound1149 : lowerHistoryBound 1149 = bv1149 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds06[148]? = some bv1149 := Eq.refl (some bv1149)
  exact (BoundCompact16.global_to_chunk6 148).trans hl
theorem bound1153 : lowerHistoryBound 1153 = bv1153 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds06[152]? = some bv1153 := Eq.refl (some bv1153)
  exact (BoundCompact16.global_to_chunk6 152).trans hl
theorem bound1157 : lowerHistoryBound 1157 = bv1157 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds06[156]? = some bv1157 := Eq.refl (some bv1157)
  exact (BoundCompact16.global_to_chunk6 156).trans hl
theorem bound1175 : lowerHistoryBound 1175 = bv1175 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds06[174]? = some bv1175 := Eq.refl (some bv1175)
  exact (BoundCompact16.global_to_chunk6 174).trans hl
theorem bound1177 : lowerHistoryBound 1177 = bv1177 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds06[176]? = some bv1177 := Eq.refl (some bv1177)
  exact (BoundCompact16.global_to_chunk6 176).trans hl
theorem bound1179 : lowerHistoryBound 1179 = bv1179 := by
  apply BoundCompact16.bound_of_option
  have hl : lowerHistoryBounds06[178]? = some bv1179 := Eq.refl (some bv1179)
  exact (BoundCompact16.global_to_chunk6 178).trans hl
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
open Freiman
namespace M7ContinueSep17.CatalogueGeneral

def catalogRecords : LowerHistoryCatalog → List LowerHistoryRecord
  | .left => lowerHistoryRecordsL.toList
  | .right => lowerHistoryRecordsR.toList
  | .mixed => lowerHistoryRecordsM.toList
  | .rightMixed => lowerHistoryRecordsX.toList
  | .initial => lowerHistoryRecordsH.toList

theorem records_catalog (c : LowerHistoryCatalog) :
    ∀ r ∈ catalogRecords c, r.catalog = c := by
  cases c <;> decide +kernel

theorem filter_other (c d : LowerHistoryCatalog) (hne : c ≠ d) (id : Nat) :
    (catalogRecords c).filter (fun r => decide (r.catalog = d ∧ r.pathId = id)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  simp only [decide_eq_true_eq]
  intro h
  exact hne ((records_catalog c r hr).symm.trans h.1)

theorem records_partition : lowerHistoryRecords.toList =
    catalogRecords .left ++ catalogRecords .right ++ catalogRecords .mixed ++
    catalogRecords .rightMixed ++ catalogRecords .initial := by
  simp only [lowerHistoryRecords, Array.toList_append, catalogRecords]

theorem records_for_catalog (p : LowerHistoryPath) : lowerHistoryRecordsFor p =
    (catalogRecords p.catalog).filter (fun r => decide (r.catalog = p.catalog ∧ r.pathId = p.id)) := by
  unfold lowerHistoryRecordsFor
  rw [records_partition]
  simp only [List.filter_append]
  cases hc : p.catalog
  · rw [filter_other .right .left (by decide), filter_other .mixed .left (by decide),
      filter_other .rightMixed .left (by decide), filter_other .initial .left (by decide)]
    simp only [List.append_nil]
  · rw [filter_other .left .right (by decide), filter_other .mixed .right (by decide),
      filter_other .rightMixed .right (by decide), filter_other .initial .right (by decide)]
    simp only [List.append_nil, List.nil_append]
  · rw [filter_other .left .mixed (by decide), filter_other .right .mixed (by decide),
      filter_other .rightMixed .mixed (by decide), filter_other .initial .mixed (by decide)]
    simp only [List.append_nil, List.nil_append]
  · rw [filter_other .left .rightMixed (by decide), filter_other .right .rightMixed (by decide),
      filter_other .mixed .rightMixed (by decide), filter_other .initial .rightMixed (by decide)]
    simp only [List.append_nil, List.nil_append]
  · rw [filter_other .left .initial (by decide), filter_other .right .initial (by decide),
      filter_other .mixed .initial (by decide), filter_other .rightMixed .initial (by decide)]
    simp only [List.nil_append]
end M7ContinueSep17.CatalogueGeneral

set_option maxRecDepth 100000
open Freiman
namespace M7ContinueSep17.CatalogueGeneral
theorem catalogListR : catalogRecords .right = [
⟨.right,1,0,(-1),false,233,1114⟩,
⟨.right,2,0,(-1),false,154,1126⟩,
⟨.right,3,0,(-1),false,344,638⟩,
⟨.right,4,0,(-1),false,234,770⟩,
⟨.right,5,0,(-1),false,284,674⟩,
⟨.right,5,1,(-1),false,282,674⟩,
⟨.right,5,2,(-1),false,283,674⟩,
⟨.right,5,3,(-1),false,281,674⟩,
⟨.right,6,0,(-1),false,155,1048⟩,
⟨.right,6,1,0,false,152,1020⟩,
⟨.right,6,1,1,false,140,1020⟩,
⟨.right,6,1,2,false,146,544⟩,
⟨.right,6,1,3,false,148,1020⟩,
⟨.right,6,1,4,false,137,1036⟩,
⟨.right,6,1,5,false,134,794⟩,
⟨.right,6,1,6,false,135,530⟩,
⟨.right,6,1,7,false,136,794⟩,
⟨.right,6,1,8,false,150,322⟩,
⟨.right,6,1,9,false,138,302⟩,
⟨.right,6,1,10,false,142,534⟩,
⟨.right,6,1,11,false,143,310⟩,
⟨.right,6,1,12,false,151,1036⟩,
⟨.right,6,1,13,false,139,803⟩,
⟨.right,6,1,14,false,144,538⟩,
⟨.right,6,1,15,false,145,807⟩,
⟨.right,7,0,(-1),false,194,716⟩,
⟨.right,7,1,(-1),false,193,98⟩,
⟨.right,8,0,0,false,90,798⟩,
⟨.right,8,0,1,false,84,183⟩,
⟨.right,8,0,2,false,86,1058⟩,
⟨.right,8,0,3,false,88,252⟩,
⟨.right,8,0,4,false,54,1054⟩,
⟨.right,8,0,5,false,51,193⟩,
⟨.right,8,0,6,false,52,1068⟩,
⟨.right,8,0,7,false,53,262⟩,
⟨.right,8,0,8,false,82,318⟩,
⟨.right,8,0,9,false,76,183⟩,
⟨.right,8,0,10,false,78,1058⟩,
⟨.right,8,0,11,false,79,252⟩,
⟨.right,8,0,12,false,83,811⟩,
⟨.right,8,0,13,false,77,187⟩,
⟨.right,8,0,14,false,80,1062⟩,
⟨.right,8,0,15,false,81,256⟩,
⟨.right,9,0,(-1),false,385,758⟩,
⟨.right,9,1,(-1),false,384,758⟩,
⟨.right,9,2,(-1),false,386,758⟩,
⟨.right,10,0,(-1),false,321,680⟩,
⟨.right,11,0,(-1),false,36,788⟩,
⟨.right,12,0,(-1),false,387,758⟩,
⟨.right,13,0,(-1),false,322,680⟩,
⟨.right,14,0,(-1),false,170,716⟩,
⟨.right,15,0,(-1),false,12,215⟩,
⟨.right,16,0,(-1),false,233,1113⟩,
⟨.right,17,0,(-1),false,154,1125⟩,
⟨.right,18,0,(-1),false,344,637⟩,
⟨.right,19,0,(-1),false,234,769⟩,
⟨.right,20,0,(-1),false,284,673⟩,
⟨.right,20,1,(-1),false,282,673⟩,
⟨.right,20,2,(-1),false,283,673⟩,
⟨.right,20,3,(-1),false,281,673⟩,
⟨.right,21,0,(-1),false,155,1047⟩,
⟨.right,21,1,0,false,152,1019⟩,
⟨.right,21,1,1,false,140,1019⟩,
⟨.right,21,1,2,false,146,543⟩,
⟨.right,21,1,3,false,148,1019⟩,
⟨.right,21,1,4,false,137,1035⟩,
⟨.right,21,1,5,false,134,793⟩,
⟨.right,21,1,6,false,135,529⟩,
⟨.right,21,1,7,false,136,793⟩,
⟨.right,21,1,8,false,150,321⟩,
⟨.right,21,1,9,false,138,301⟩,
⟨.right,21,1,10,false,142,533⟩,
⟨.right,21,1,11,false,143,309⟩,
⟨.right,21,1,12,false,151,1035⟩,
⟨.right,21,1,13,false,139,802⟩,
⟨.right,21,1,14,false,144,537⟩,
⟨.right,21,1,15,false,145,806⟩,
⟨.right,22,0,(-1),false,194,715⟩,
⟨.right,22,1,(-1),false,193,97⟩,
⟨.right,23,0,0,false,90,797⟩,
⟨.right,23,0,1,false,84,182⟩,
⟨.right,23,0,2,false,86,1057⟩,
⟨.right,23,0,3,false,88,251⟩,
⟨.right,23,0,4,false,54,1053⟩,
⟨.right,23,0,5,false,51,192⟩,
⟨.right,23,0,6,false,52,1067⟩,
⟨.right,23,0,7,false,53,261⟩,
⟨.right,23,0,8,false,82,317⟩,
⟨.right,23,0,9,false,76,182⟩,
⟨.right,23,0,10,false,78,1057⟩,
⟨.right,23,0,11,false,79,251⟩,
⟨.right,23,0,12,false,83,810⟩,
⟨.right,23,0,13,false,77,186⟩,
⟨.right,23,0,14,false,80,1061⟩,
⟨.right,23,0,15,false,81,255⟩,
⟨.right,24,0,(-1),false,385,757⟩,
⟨.right,24,1,(-1),false,384,757⟩,
⟨.right,24,2,(-1),false,386,757⟩,
⟨.right,25,0,(-1),false,321,679⟩,
⟨.right,26,0,(-1),false,36,787⟩,
⟨.right,27,0,(-1),false,387,757⟩,
⟨.right,28,0,(-1),false,322,679⟩,
⟨.right,29,0,(-1),false,170,715⟩,
⟨.right,30,0,(-1),false,12,214⟩,
⟨.right,31,0,(-1),false,233,1111⟩,
⟨.right,32,0,(-1),false,154,1123⟩,
⟨.right,33,0,(-1),false,344,635⟩,
⟨.right,34,0,(-1),false,234,767⟩,
⟨.right,35,0,(-1),false,284,671⟩,
⟨.right,35,1,(-1),false,282,671⟩,
⟨.right,35,2,(-1),false,283,671⟩,
⟨.right,35,3,(-1),false,281,671⟩,
⟨.right,36,0,(-1),false,155,1045⟩,
⟨.right,36,1,0,false,152,1017⟩,
⟨.right,36,1,1,false,140,1017⟩,
⟨.right,36,1,2,false,146,541⟩,
⟨.right,36,1,3,false,148,1017⟩,
⟨.right,36,1,4,false,137,1033⟩,
⟨.right,36,1,5,false,134,791⟩,
⟨.right,36,1,6,false,135,527⟩,
⟨.right,36,1,7,false,136,791⟩,
⟨.right,36,1,8,false,150,319⟩,
⟨.right,36,1,9,false,138,299⟩,
⟨.right,36,1,10,false,142,531⟩,
⟨.right,36,1,11,false,143,307⟩,
⟨.right,36,1,12,false,151,1033⟩,
⟨.right,36,1,13,false,139,800⟩,
⟨.right,36,1,14,false,144,535⟩,
⟨.right,36,1,15,false,145,804⟩,
⟨.right,37,0,(-1),false,194,713⟩,
⟨.right,37,1,(-1),false,193,95⟩,
⟨.right,38,0,0,false,90,795⟩,
⟨.right,38,0,1,false,84,180⟩,
⟨.right,38,0,2,false,86,1055⟩,
⟨.right,38,0,3,false,88,249⟩,
⟨.right,38,0,4,false,54,1051⟩,
⟨.right,38,0,5,false,51,190⟩,
⟨.right,38,0,6,false,52,1065⟩,
⟨.right,38,0,7,false,53,259⟩,
⟨.right,38,0,8,false,82,315⟩,
⟨.right,38,0,9,false,76,180⟩,
⟨.right,38,0,10,false,78,1055⟩,
⟨.right,38,0,11,false,79,249⟩,
⟨.right,38,0,12,false,83,808⟩,
⟨.right,38,0,13,false,77,184⟩,
⟨.right,38,0,14,false,80,1059⟩,
⟨.right,38,0,15,false,81,253⟩,
⟨.right,39,0,(-1),false,385,755⟩,
⟨.right,39,1,(-1),false,384,755⟩,
⟨.right,39,2,(-1),false,386,755⟩,
⟨.right,40,0,(-1),false,321,677⟩,
⟨.right,41,0,(-1),false,36,785⟩,
⟨.right,42,0,(-1),false,387,755⟩,
⟨.right,43,0,(-1),false,322,677⟩,
⟨.right,44,0,(-1),false,170,713⟩,
⟨.right,45,0,(-1),false,12,212⟩,
⟨.right,46,0,(-1),false,233,1115⟩,
⟨.right,47,0,(-1),false,154,1127⟩,
⟨.right,48,0,(-1),false,344,639⟩,
⟨.right,49,0,(-1),false,234,771⟩,
⟨.right,50,0,(-1),false,284,675⟩,
⟨.right,50,1,(-1),false,282,675⟩,
⟨.right,50,2,(-1),false,283,675⟩,
⟨.right,50,3,(-1),false,281,675⟩,
⟨.right,51,0,(-1),false,155,1049⟩,
⟨.right,51,1,0,false,153,1037⟩,
⟨.right,51,1,1,false,141,1008⟩,
⟨.right,51,1,2,false,147,539⟩,
⟨.right,51,1,3,false,149,1000⟩,
⟨.right,52,0,(-1),false,194,717⟩,
⟨.right,52,1,(-1),false,193,99⟩,
⟨.right,53,0,0,false,91,812⟩,
⟨.right,53,0,1,false,85,188⟩,
⟨.right,53,0,2,false,87,1063⟩,
⟨.right,53,0,3,false,89,257⟩,
⟨.right,54,0,(-1),false,385,759⟩,
⟨.right,54,1,(-1),false,384,759⟩,
⟨.right,54,2,(-1),false,386,759⟩,
⟨.right,55,0,(-1),false,321,681⟩,
⟨.right,56,0,(-1),false,36,789⟩,
⟨.right,57,0,(-1),false,387,759⟩,
⟨.right,58,0,(-1),false,322,681⟩,
⟨.right,59,0,(-1),false,170,717⟩,
⟨.right,60,0,(-1),false,12,216⟩,
⟨.right,61,0,(-1),false,233,1112⟩,
⟨.right,62,0,(-1),false,154,1124⟩,
⟨.right,63,0,(-1),false,344,636⟩,
⟨.right,64,0,(-1),false,234,768⟩,
⟨.right,65,0,(-1),false,284,672⟩,
⟨.right,65,1,(-1),false,282,672⟩,
⟨.right,65,2,(-1),false,283,672⟩,
⟨.right,65,3,(-1),false,281,672⟩,
⟨.right,66,0,(-1),false,155,1046⟩,
⟨.right,66,1,0,false,152,1018⟩,
⟨.right,66,1,1,false,140,1018⟩,
⟨.right,66,1,2,false,146,542⟩,
⟨.right,66,1,3,false,148,1018⟩,
⟨.right,66,1,4,false,137,1034⟩,
⟨.right,66,1,5,false,134,792⟩,
⟨.right,66,1,6,false,135,528⟩,
⟨.right,66,1,7,false,136,792⟩,
⟨.right,66,1,8,false,150,320⟩,
⟨.right,66,1,9,false,138,300⟩,
⟨.right,66,1,10,false,142,532⟩,
⟨.right,66,1,11,false,143,308⟩,
⟨.right,66,1,12,false,151,1034⟩,
⟨.right,66,1,13,false,139,801⟩,
⟨.right,66,1,14,false,144,536⟩,
⟨.right,66,1,15,false,145,805⟩,
⟨.right,67,0,(-1),false,194,714⟩,
⟨.right,67,1,(-1),false,193,96⟩,
⟨.right,68,0,0,false,90,796⟩,
⟨.right,68,0,1,false,84,181⟩,
⟨.right,68,0,2,false,86,1056⟩,
⟨.right,68,0,3,false,88,250⟩,
⟨.right,68,0,4,false,54,1052⟩,
⟨.right,68,0,5,false,51,191⟩,
⟨.right,68,0,6,false,52,1066⟩,
⟨.right,68,0,7,false,53,260⟩,
⟨.right,68,0,8,false,82,316⟩,
⟨.right,68,0,9,false,76,181⟩,
⟨.right,68,0,10,false,78,1056⟩,
⟨.right,68,0,11,false,79,250⟩,
⟨.right,68,0,12,false,83,809⟩,
⟨.right,68,0,13,false,77,185⟩,
⟨.right,68,0,14,false,80,1060⟩,
⟨.right,68,0,15,false,81,254⟩,
⟨.right,69,0,(-1),false,385,756⟩,
⟨.right,69,1,(-1),false,384,756⟩,
⟨.right,69,2,(-1),false,386,756⟩,
⟨.right,70,0,(-1),false,321,678⟩,
⟨.right,71,0,(-1),false,36,786⟩,
⟨.right,72,0,(-1),false,387,756⟩,
⟨.right,73,0,(-1),false,322,678⟩,
⟨.right,74,0,(-1),false,170,714⟩,
⟨.right,75,0,(-1),false,12,213⟩,
⟨.right,76,0,(-1),false,233,1116⟩,
⟨.right,77,0,(-1),false,154,1128⟩,
⟨.right,78,0,(-1),false,344,640⟩,
⟨.right,79,0,(-1),false,234,772⟩,
⟨.right,80,0,(-1),false,284,676⟩,
⟨.right,80,1,(-1),false,282,676⟩,
⟨.right,80,2,(-1),false,283,676⟩,
⟨.right,80,3,(-1),false,281,676⟩,
⟨.right,81,0,(-1),false,155,1050⟩,
⟨.right,81,1,0,false,153,1038⟩,
⟨.right,81,1,1,false,141,1009⟩,
⟨.right,81,1,2,false,147,540⟩,
⟨.right,81,1,3,false,149,1001⟩,
⟨.right,82,0,(-1),false,194,718⟩,
⟨.right,82,1,(-1),false,193,100⟩,
⟨.right,83,0,0,false,91,813⟩,
⟨.right,83,0,1,false,85,189⟩,
⟨.right,83,0,2,false,87,1064⟩,
⟨.right,83,0,3,false,89,258⟩,
⟨.right,84,0,(-1),false,385,760⟩,
⟨.right,84,1,(-1),false,384,760⟩,
⟨.right,84,2,(-1),false,386,760⟩,
⟨.right,85,0,(-1),false,321,682⟩,
⟨.right,86,0,(-1),false,36,790⟩,
⟨.right,87,0,(-1),false,387,760⟩,
⟨.right,88,0,(-1),false,322,682⟩,
⟨.right,89,0,(-1),false,170,718⟩,
⟨.right,90,0,(-1),false,12,217⟩
] := by rfl
end M7ContinueSep17.CatalogueGeneral

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
noncomputable def recs596 : List LowerHistoryRecord := [⟨.right,2,0,(-1),false,154,1126⟩]
theorem records596 : lowerHistoryRecordsFor (⟨.right,2,[1],([2],[3]),false,[(([2],[1]),false)],([1,2,2],[3,1,3,1]),(false,false),false,2,⟨(1/2),(4/5),(3/4),(4/5)⟩,1⟩ : LowerHistoryPath) = recs596 := by
  rw [M7ContinueSep17.CatalogueGeneral.records_for_catalog]
  change (M7ContinueSep17.CatalogueGeneral.catalogRecords .right).filter (fun r => decide (r.catalog = .right ∧ r.pathId = 2)) = recs596
  rw [M7ContinueSep17.CatalogueGeneral.catalogListR]
  rfl
noncomputable def recs597 : List LowerHistoryRecord := [⟨.right,3,0,(-1),false,344,638⟩]
theorem records597 : lowerHistoryRecordsFor (⟨.right,3,[1],([2],[3]),false,[(([3],[]),true),(([],[1]),false),(([1],[]),true),(([1],[]),false)],([1,2,3,1,1],[3,1,3,1]),(false,false),false,2,⟨(1/2),(4/5),(3/4),(4/5)⟩,1⟩ : LowerHistoryPath) = recs597 := by
  rw [M7ContinueSep17.CatalogueGeneral.records_for_catalog]
  change (M7ContinueSep17.CatalogueGeneral.catalogRecords .right).filter (fun r => decide (r.catalog = .right ∧ r.pathId = 3)) = recs597
  rw [M7ContinueSep17.CatalogueGeneral.catalogListR]
  rfl
noncomputable def recs598 : List LowerHistoryRecord := [⟨.right,4,0,(-1),false,234,770⟩]
theorem records598 : lowerHistoryRecordsFor (⟨.right,4,[1],([2],[3]),false,[(([3],[]),true),(([1],[]),true)],([1,2,3],[3,1,3,1]),(false,false),false,2,⟨(1/2),(4/5),(3/4),(4/5)⟩,1⟩ : LowerHistoryPath) = recs598 := by
  rw [M7ContinueSep17.CatalogueGeneral.records_for_catalog]
  change (M7ContinueSep17.CatalogueGeneral.catalogRecords .right).filter (fun r => decide (r.catalog = .right ∧ r.pathId = 4)) = recs598
  rw [M7ContinueSep17.CatalogueGeneral.catalogListR]
  rfl
noncomputable def recs599 : List LowerHistoryRecord := [⟨.right,5,0,(-1),false,284,674⟩,⟨.right,5,1,(-1),false,282,674⟩,⟨.right,5,2,(-1),false,283,674⟩,⟨.right,5,3,(-1),false,281,674⟩]
theorem records599 : lowerHistoryRecordsFor (⟨.right,5,[1],([2],[3]),false,[(([2],[]),true),(([],[1]),false),(([1],[]),true),(([1],[]),false)],([1,2,2,1,1],[3,1,3,1]),(false,false),false,2,⟨(1/2),(4/5),(3/4),(4/5)⟩,4⟩ : LowerHistoryPath) = recs599 := by
  rw [M7ContinueSep17.CatalogueGeneral.records_for_catalog]
  change (M7ContinueSep17.CatalogueGeneral.catalogRecords .right).filter (fun r => decide (r.catalog = .right ∧ r.pathId = 5)) = recs599
  rw [M7ContinueSep17.CatalogueGeneral.catalogListR]
  rfl
noncomputable def recs600 : List LowerHistoryRecord := [⟨.right,6,0,(-1),false,155,1048⟩,⟨.right,6,1,0,false,152,1020⟩,⟨.right,6,1,1,false,140,1020⟩,⟨.right,6,1,2,false,146,544⟩,⟨.right,6,1,3,false,148,1020⟩,⟨.right,6,1,4,false,137,1036⟩,⟨.right,6,1,5,false,134,794⟩,⟨.right,6,1,6,false,135,530⟩,⟨.right,6,1,7,false,136,794⟩,⟨.right,6,1,8,false,150,322⟩,⟨.right,6,1,9,false,138,302⟩,⟨.right,6,1,10,false,142,534⟩,⟨.right,6,1,11,false,143,310⟩,⟨.right,6,1,12,false,151,1036⟩,⟨.right,6,1,13,false,139,803⟩,⟨.right,6,1,14,false,144,538⟩,⟨.right,6,1,15,false,145,807⟩]
theorem records600 : lowerHistoryRecordsFor (⟨.right,6,[1],([2],[3]),false,[(([2],[]),true),(([1],[]),true)],([1,2,2],[3,1,3,1]),(false,false),false,2,⟨(1/2),(4/5),(3/4),(4/5)⟩,2⟩ : LowerHistoryPath) = recs600 := by
  rw [M7ContinueSep17.CatalogueGeneral.records_for_catalog]
  change (M7ContinueSep17.CatalogueGeneral.catalogRecords .right).filter (fun r => decide (r.catalog = .right ∧ r.pathId = 6)) = recs600
  rw [M7ContinueSep17.CatalogueGeneral.catalogListR]
  rfl
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
namespace M7SplitSep17

theorem premise_lookup_chunk3 {α : Type} (a b c d e f : Array α)
    (ha : a.size = 200) (hb : b.size = 200) (hc : c.size = 200)
    (hd : d.size = 200) (he : e.size = 200) (i : ℕ) (hi : i < 200) :
    (a ++ b ++ c ++ d ++ e ++ f)[400+i]? = c[i]? := by
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d ++ e)
    (by simp only [Array.size_append, ha, hb, hc, hd, he]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d)
    (by simp only [Array.size_append, ha, hb, hc, hd]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b ++ c)
    (by simp only [Array.size_append, ha, hb, hc]; omega)]
  rw [Array.getElem?_append_right (xs := a ++ b)
    (by simp only [Array.size_append, ha, hb]; omega)]
  simp only [Array.size_append, ha, hb]
  exact congrArg (fun j => c[j]?) (by omega)

theorem preSize1 : lowerHistoryPremises01.size = 200 := by rfl
theorem preSize2 : lowerHistoryPremises02.size = 200 := by rfl
theorem preSize3 : lowerHistoryPremises03.size = 200 := by rfl
theorem preSize4 : lowerHistoryPremises04.size = 200 := by rfl
theorem preSize5 : lowerHistoryPremises05.size = 200 := by rfl
theorem premise222 : lowerHistoryPremises[221]? = some ([3,7,21,177,260,371,392,399,425,440,627,650,718,751,814,843,856,984,1067,1107,1153] : List Nat) := by
  unfold lowerHistoryPremises
  rw [show 221 = 200+21 by decide]
  rw [PremiseCompact50.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 preSize1 preSize2 preSize3 preSize4 preSize5 21 (by decide)]
  rfl
theorem premise333 : lowerHistoryPremises[332]? = some ([3,19,21,44,127,156,170,260,371,372,378,422,425,440,518,527,547,599,618,665,735,751,807,820,843,856,942,1014,1131,1153] : List Nat) := by
  unfold lowerHistoryPremises
  rw [show 332 = 200+132 by decide]
  rw [PremiseCompact50.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 preSize1 preSize2 preSize3 preSize4 preSize5 132 (by decide)]
  rfl
theorem premise334 : lowerHistoryPremises[333]? = some ([3,19,21,44,127,156,260,371,372,378,422,425,440,518,527,547,599,618,665,735,751,807,843,856,942,1007,1014,1131,1153] : List Nat) := by
  unfold lowerHistoryPremises
  rw [show 333 = 200+133 by decide]
  rw [PremiseCompact50.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 preSize1 preSize2 preSize3 preSize4 preSize5 133 (by decide)]
  rfl
theorem premise335 : lowerHistoryPremises[334]? = some ([3,19,21,44,127,170,260,371,372,378,422,425,440,518,547,618,665,735,751,807,820,843,856,942,993,1131,1153] : List Nat) := by
  unfold lowerHistoryPremises
  rw [show 334 = 200+134 by decide]
  rw [PremiseCompact50.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 preSize1 preSize2 preSize3 preSize4 preSize5 134 (by decide)]
  rfl
theorem premise336 : lowerHistoryPremises[335]? = some ([3,19,21,44,127,260,371,372,378,422,425,440,518,547,618,665,735,751,807,843,856,942,993,1007,1131,1153] : List Nat) := by
  unfold lowerHistoryPremises
  rw [show 335 = 200+135 by decide]
  rw [PremiseCompact50.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 preSize1 preSize2 preSize3 preSize4 preSize5 135 (by decide)]
  rfl
theorem premise337 : lowerHistoryPremises[336]? = some ([3,19,21,44,133,168,189,260,371,374,422,425,440,552,582,636,662,665,685,735,751,807,843,856,965,1060,1131,1153] : List Nat) := by
  unfold lowerHistoryPremises
  rw [show 336 = 200+136 by decide]
  rw [PremiseCompact50.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 preSize1 preSize2 preSize3 preSize4 preSize5 136 (by decide)]
  rfl
theorem premise338 : lowerHistoryPremises[337]? = some ([3,19,21,44,133,168,260,371,374,422,425,440,552,636,665,685,735,751,807,843,856,965,1035,1131,1153] : List Nat) := by
  unfold lowerHistoryPremises
  rw [show 337 = 200+137 by decide]
  rw [PremiseCompact50.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 preSize1 preSize2 preSize3 preSize4 preSize5 137 (by decide)]
  rfl
theorem premise339 : lowerHistoryPremises[338]? = some ([3,19,21,44,135,260,371,375,380,422,425,440,509,521,583,665,735,751,807,843,856,929,971,1007,1131,1153] : List Nat) := by
  unfold lowerHistoryPremises
  rw [show 338 = 200+138 by decide]
  rw [PremiseCompact50.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 preSize1 preSize2 preSize3 preSize4 preSize5 138 (by decide)]
  rfl
theorem premise421 : lowerHistoryPremises[420]? = some ([3,21,207,251,260,264,371,404,422,425,440,699,729,735,751,788,793,803,843,856,1065,1131,1143,1153] : List Nat) := by
  unfold lowerHistoryPremises
  rw [show 420 = 400+20 by decide]
  rw [premise_lookup_chunk3 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 preSize1 preSize2 preSize3 preSize4 preSize5 20 (by decide)]
  rfl
theorem premise422 : lowerHistoryPremises[421]? = some ([3,21,207,260,264,371,404,422,425,440,699,735,751,788,803,843,856,1065,1126,1131,1153] : List Nat) := by
  unfold lowerHistoryPremises
  rw [show 421 = 400+21 by decide]
  rw [premise_lookup_chunk3 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 preSize1 preSize2 preSize3 preSize4 preSize5 21 (by decide)]
  rfl
end M7SplitSep17

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
namespace M7ContinueSep17.Finish50.Six
theorem lookup_chunk1 {α : Type} (a b c d e f : Array α)
    (ha : a.size = 200) (hb : b.size = 200) (hc : c.size = 200) (hd : d.size = 200) (he : e.size = 200)
    (i : Nat) (hi : i < 200) : (a ++ b ++ c ++ d ++ e ++ f)[0 + i]? = a[i]? := by
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d ++ e) (by simp only [Array.size_append, ha, hb, hc, hd, he]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d) (by simp only [Array.size_append, ha, hb, hc, hd]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b ++ c) (by simp only [Array.size_append, ha, hb, hc]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b) (by simp only [Array.size_append, ha, hb]; omega)]
  rw [Array.getElem?_append_left (xs := a) (by simp only [Array.size_append, ha]; omega)]
  simp only [Nat.zero_add]
theorem lookup_chunk2 {α : Type} (a b c d e f : Array α)
    (ha : a.size = 200) (hb : b.size = 200) (hc : c.size = 200) (hd : d.size = 200) (he : e.size = 200)
    (i : Nat) (hi : i < 200) : (a ++ b ++ c ++ d ++ e ++ f)[200 + i]? = b[i]? := by
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d ++ e) (by simp only [Array.size_append, ha, hb, hc, hd, he]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d) (by simp only [Array.size_append, ha, hb, hc, hd]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b ++ c) (by simp only [Array.size_append, ha, hb, hc]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b) (by simp only [Array.size_append, ha, hb]; omega)]
  rw [Array.getElem?_append_right (xs := a) (by simp only [Array.size_append, ha]; omega)]
  simp only [Array.size_append, ha]
  exact congrArg (fun j => b[j]?) (by omega)
theorem lookup_chunk3 {α : Type} (a b c d e f : Array α)
    (ha : a.size = 200) (hb : b.size = 200) (hc : c.size = 200) (hd : d.size = 200) (he : e.size = 200)
    (i : Nat) (hi : i < 200) : (a ++ b ++ c ++ d ++ e ++ f)[400 + i]? = c[i]? := by
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d ++ e) (by simp only [Array.size_append, ha, hb, hc, hd, he]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d) (by simp only [Array.size_append, ha, hb, hc, hd]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b ++ c) (by simp only [Array.size_append, ha, hb, hc]; omega)]
  rw [Array.getElem?_append_right (xs := a ++ b) (by simp only [Array.size_append, ha, hb]; omega)]
  simp only [Array.size_append, ha, hb]
  exact congrArg (fun j => c[j]?) (by omega)
theorem lookup_chunk4 {α : Type} (a b c d e f : Array α)
    (ha : a.size = 200) (hb : b.size = 200) (hc : c.size = 200) (hd : d.size = 200) (he : e.size = 200)
    (i : Nat) (hi : i < 200) : (a ++ b ++ c ++ d ++ e ++ f)[600 + i]? = d[i]? := by
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d ++ e) (by simp only [Array.size_append, ha, hb, hc, hd, he]; omega)]
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d) (by simp only [Array.size_append, ha, hb, hc, hd]; omega)]
  rw [Array.getElem?_append_right (xs := a ++ b ++ c) (by simp only [Array.size_append, ha, hb, hc]; omega)]
  simp only [Array.size_append, ha, hb, hc]
  exact congrArg (fun j => d[j]?) (by omega)
theorem lookup_chunk5 {α : Type} (a b c d e f : Array α)
    (ha : a.size = 200) (hb : b.size = 200) (hc : c.size = 200) (hd : d.size = 200) (he : e.size = 200)
    (i : Nat) (hi : i < 200) : (a ++ b ++ c ++ d ++ e ++ f)[800 + i]? = e[i]? := by
  rw [Array.getElem?_append_left (xs := a ++ b ++ c ++ d ++ e) (by simp only [Array.size_append, ha, hb, hc, hd, he]; omega)]
  rw [Array.getElem?_append_right (xs := a ++ b ++ c ++ d) (by simp only [Array.size_append, ha, hb, hc, hd]; omega)]
  simp only [Array.size_append, ha, hb, hc, hd]
  exact congrArg (fun j => e[j]?) (by omega)
theorem lookup_chunk6 {α : Type} (a b c d e f : Array α)
    (ha : a.size = 200) (hb : b.size = 200) (hc : c.size = 200) (hd : d.size = 200) (he : e.size = 200)
    (i : Nat) (hi : i < 200) : (a ++ b ++ c ++ d ++ e ++ f)[1000 + i]? = f[i]? := by
  rw [Array.getElem?_append_right (xs := a ++ b ++ c ++ d ++ e) (by simp only [Array.size_append, ha, hb, hc, hd, he]; omega)]
  simp only [Array.size_append, ha, hb, hc, hd, he]
  exact congrArg (fun j => f[j]?) (by omega)
end M7ContinueSep17.Finish50.Six

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
theorem premise134 : lowerHistoryPremises[133]? = some ([3,5,21,250,259,260,271,275,371,420,440,780,817,834,836,843,856,876,1175] : List Nat) := by
  have hg : lowerHistoryPremises[133]? = lowerHistoryPremises01[133]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 133 (by decide)
  exact hg.trans (by rfl)
theorem premise135 : lowerHistoryPremises[134]? = some ([3,5,21,250,259,260,275,283,371,420,436,440,780,817,836,843,856,876,1179] : List Nat) := by
  have hg : lowerHistoryPremises[134]? = lowerHistoryPremises01[134]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 134 (by decide)
  exact hg.trans (by rfl)
theorem premise136 : lowerHistoryPremises[135]? = some ([3,5,21,250,259,260,275,283,371,420,440,780,817,836,841,843,856,876,1177] : List Nat) := by
  have hg : lowerHistoryPremises[135]? = lowerHistoryPremises01[135]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 135 (by decide)
  exact hg.trans (by rfl)
theorem premise137 : lowerHistoryPremises[136]? = some ([3,5,21,250,259,260,275,371,420,440,780,817,834,836,843,856,876,1149,1179] : List Nat) := by
  have hg : lowerHistoryPremises[136]? = lowerHistoryPremises01[136]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 136 (by decide)
  exact hg.trans (by rfl)
theorem premise138 : lowerHistoryPremises[137]? = some ([3,5,21,250,260,271,275,284,371,420,429,440,780,817,834,843,856,876,880] : List Nat) := by
  have hg : lowerHistoryPremises[137]? = lowerHistoryPremises01[137]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 137 (by decide)
  exact hg.trans (by rfl)
theorem premise139 : lowerHistoryPremises[138]? = some ([3,5,21,250,260,271,275,284,371,420,440,780,817,819,834,843,856,876,893] : List Nat) := by
  have hg : lowerHistoryPremises[138]? = lowerHistoryPremises01[138]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 138 (by decide)
  exact hg.trans (by rfl)
theorem premise140 : lowerHistoryPremises[139]? = some ([3,5,21,250,260,271,275,371,420,440,780,817,834,836,843,856,876,880,1139] : List Nat) := by
  have hg : lowerHistoryPremises[139]? = lowerHistoryPremises01[139]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 139 (by decide)
  exact hg.trans (by rfl)
theorem premise142 : lowerHistoryPremises[141]? = some ([3,5,21,250,260,275,283,284,371,420,429,436,440,780,817,843,856,876,884] : List Nat) := by
  have hg : lowerHistoryPremises[141]? = lowerHistoryPremises01[141]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 141 (by decide)
  exact hg.trans (by rfl)
theorem premise143 : lowerHistoryPremises[142]? = some ([3,5,21,250,260,275,283,284,371,420,429,440,780,817,841,843,856,876,885] : List Nat) := by
  have hg : lowerHistoryPremises[142]? = lowerHistoryPremises01[142]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 142 (by decide)
  exact hg.trans (by rfl)
theorem premise144 : lowerHistoryPremises[143]? = some ([3,5,21,250,260,275,283,284,371,420,436,440,780,817,819,843,856,876,895] : List Nat) := by
  have hg : lowerHistoryPremises[143]? = lowerHistoryPremises01[143]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 143 (by decide)
  exact hg.trans (by rfl)
theorem premise145 : lowerHistoryPremises[144]? = some ([3,5,21,250,260,275,283,284,371,420,440,780,817,819,841,843,856,876,896] : List Nat) := by
  have hg : lowerHistoryPremises[144]? = lowerHistoryPremises01[144]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 144 (by decide)
  exact hg.trans (by rfl)
theorem premise146 : lowerHistoryPremises[145]? = some ([3,5,21,250,260,275,283,371,420,436,440,780,817,836,843,856,876,884,1139] : List Nat) := by
  have hg : lowerHistoryPremises[145]? = lowerHistoryPremises01[145]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 145 (by decide)
  exact hg.trans (by rfl)
theorem premise148 : lowerHistoryPremises[147]? = some ([3,5,21,250,260,275,283,371,420,440,780,817,836,841,843,856,876,885,1139] : List Nat) := by
  have hg : lowerHistoryPremises[147]? = lowerHistoryPremises01[147]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 147 (by decide)
  exact hg.trans (by rfl)
theorem premise150 : lowerHistoryPremises[149]? = some ([3,5,21,250,260,275,284,371,420,429,440,780,817,834,843,856,876,884,1149] : List Nat) := by
  have hg : lowerHistoryPremises[149]? = lowerHistoryPremises01[149]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 149 (by decide)
  exact hg.trans (by rfl)
theorem premise151 : lowerHistoryPremises[150]? = some ([3,5,21,250,260,275,284,371,420,440,780,817,819,834,843,856,876,895,1149] : List Nat) := by
  have hg : lowerHistoryPremises[150]? = lowerHistoryPremises01[150]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 150 (by decide)
  exact hg.trans (by rfl)
theorem premise152 : lowerHistoryPremises[151]? = some ([3,5,21,250,260,275,371,420,440,780,817,834,836,843,856,876,884,1139,1149] : List Nat) := by
  have hg : lowerHistoryPremises[151]? = lowerHistoryPremises01[151]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 151 (by decide)
  exact hg.trans (by rfl)
theorem premise154 : lowerHistoryPremises[153]? = some ([3,5,21,250,260,275,371,440,442,817,843,856] : List Nat) := by
  have hg : lowerHistoryPremises[153]? = lowerHistoryPremises01[153]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 153 (by decide)
  exact hg.trans (by rfl)
theorem premise155 : lowerHistoryPremises[154]? = some ([3,5,21,250,260,371,420,440,780,817,843,856,1153] : List Nat) := by
  have hg : lowerHistoryPremises[154]? = lowerHistoryPremises01[154]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk1 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 154 (by decide)
  exact hg.trans (by rfl)
theorem premise234 : lowerHistoryPremises[233]? = some ([3,7,21,239,260,371,425,440,751,814,843,856,1153] : List Nat) := by
  have hg : lowerHistoryPremises[233]? = lowerHistoryPremises02[33]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 33 (by decide)
  exact hg.trans (by rfl)
theorem premise281 : lowerHistoryPremises[280]? = some ([3,8,21,34,191,260,267,275,371,416,420,440,711,746,772,780,781,821,843,856,876,1157] : List Nat) := by
  have hg : lowerHistoryPremises[280]? = lowerHistoryPremises02[80]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 80 (by decide)
  exact hg.trans (by rfl)
theorem premise282 : lowerHistoryPremises[281]? = some ([3,8,21,34,191,260,267,371,416,420,440,711,746,772,780,781,821,843,856,1153,1157] : List Nat) := by
  have hg : lowerHistoryPremises[281]? = lowerHistoryPremises02[81]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 81 (by decide)
  exact hg.trans (by rfl)
theorem premise283 : lowerHistoryPremises[282]? = some ([3,8,21,34,191,260,275,371,416,420,440,711,746,780,781,843,856,876,1146] : List Nat) := by
  have hg : lowerHistoryPremises[282]? = lowerHistoryPremises02[82]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 82 (by decide)
  exact hg.trans (by rfl)
theorem premise284 : lowerHistoryPremises[283]? = some ([3,8,21,34,191,260,371,416,420,440,711,746,780,781,843,856,1146,1153] : List Nat) := by
  have hg : lowerHistoryPremises[283]? = lowerHistoryPremises02[83]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 83 (by decide)
  exact hg.trans (by rfl)
theorem premise344 : lowerHistoryPremises[343]? = some ([3,19,21,44,170,260,371,422,425,440,665,735,751,807,843,856,1131,1153] : List Nat) := by
  have hg : lowerHistoryPremises[343]? = lowerHistoryPremises02[143]? := by
    unfold lowerHistoryPremises
    exact M7ContinueSep17.Finish50.Six.lookup_chunk2 lowerHistoryPremises01 lowerHistoryPremises02 lowerHistoryPremises03 lowerHistoryPremises04 lowerHistoryPremises05 lowerHistoryPremises06 M7SplitSep17.preSize1 M7SplitSep17.preSize2 M7SplitSep17.preSize3 M7SplitSep17.preSize4 M7SplitSep17.preSize5 143 (by decide)
  exact hg.trans (by rfl)
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
attribute [local irreducible] Freiman.lowerHistoryBound
namespace M7ContinueSep17.Noninitial20260918.B595_600
theorem witness302_projection : (lowerHistoryWitness 302).lowerBound = lowerHistoryBound 429 ∧ (lowerHistoryWitness 302).upperBound = lowerHistoryBound 880 ∧ (lowerHistoryWitness 302).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses02[101]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 429, lowerHistoryBound 880, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 429, lowerHistoryBound 880, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[301]? = lowerHistoryWitnesses02[101]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk2 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 101 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness310_projection : (lowerHistoryWitness 310).lowerBound = lowerHistoryBound 429 ∧ (lowerHistoryWitness 310).upperBound = lowerHistoryBound 885 ∧ (lowerHistoryWitness 310).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses02[109]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 429, lowerHistoryBound 885, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 429, lowerHistoryBound 885, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[309]? = lowerHistoryWitnesses02[109]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk2 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 109 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness322_projection : (lowerHistoryWitness 322).lowerBound = lowerHistoryBound 429 ∧ (lowerHistoryWitness 322).upperBound = lowerHistoryBound 1149 ∧ (lowerHistoryWitness 322).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses02[121]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 429, lowerHistoryBound 1149, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 429, lowerHistoryBound 1149, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[321]? = lowerHistoryWitnesses02[121]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk2 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 121 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness530_projection : (lowerHistoryWitness 530).lowerBound = lowerHistoryBound 436 ∧ (lowerHistoryWitness 530).upperBound = lowerHistoryBound 836 ∧ (lowerHistoryWitness 530).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses03[129]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 436, lowerHistoryBound 836, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 436, lowerHistoryBound 836, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[529]? = lowerHistoryWitnesses03[129]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk3 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 129 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness534_projection : (lowerHistoryWitness 534).lowerBound = lowerHistoryBound 436 ∧ (lowerHistoryWitness 534).upperBound = lowerHistoryBound 884 ∧ (lowerHistoryWitness 534).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses03[133]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 436, lowerHistoryBound 884, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 436, lowerHistoryBound 884, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[533]? = lowerHistoryWitnesses03[133]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk3 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 133 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness538_projection : (lowerHistoryWitness 538).lowerBound = lowerHistoryBound 436 ∧ (lowerHistoryWitness 538).upperBound = lowerHistoryBound 895 ∧ (lowerHistoryWitness 538).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses03[137]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 436, lowerHistoryBound 895, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 436, lowerHistoryBound 895, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[537]? = lowerHistoryWitnesses03[137]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk3 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 137 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness544_projection : (lowerHistoryWitness 544).lowerBound = lowerHistoryBound 436 ∧ (lowerHistoryWitness 544).upperBound = lowerHistoryBound 1139 ∧ (lowerHistoryWitness 544).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses03[143]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 436, lowerHistoryBound 1139, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 436, lowerHistoryBound 1139, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[543]? = lowerHistoryWitnesses03[143]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk3 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 143 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness638_projection : (lowerHistoryWitness 638).lowerBound = lowerHistoryBound 440 ∧ (lowerHistoryWitness 638).upperBound = lowerHistoryBound 665 ∧ (lowerHistoryWitness 638).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses04[37]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 440, lowerHistoryBound 665, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 440, lowerHistoryBound 665, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[637]? = lowerHistoryWitnesses04[37]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk4 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 37 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness674_projection : (lowerHistoryWitness 674).lowerBound = lowerHistoryBound 440 ∧ (lowerHistoryWitness 674).upperBound = lowerHistoryBound 711 ∧ (lowerHistoryWitness 674).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses04[73]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 440, lowerHistoryBound 711, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 440, lowerHistoryBound 711, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[673]? = lowerHistoryWitnesses04[73]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk4 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 73 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness770_projection : (lowerHistoryWitness 770).lowerBound = lowerHistoryBound 440 ∧ (lowerHistoryWitness 770).upperBound = lowerHistoryBound 814 ∧ (lowerHistoryWitness 770).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses04[169]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 440, lowerHistoryBound 814, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 440, lowerHistoryBound 814, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[769]? = lowerHistoryWitnesses04[169]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk4 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 169 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness794_projection : (lowerHistoryWitness 794).lowerBound = lowerHistoryBound 440 ∧ (lowerHistoryWitness 794).upperBound = lowerHistoryBound 836 ∧ (lowerHistoryWitness 794).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses04[193]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 440, lowerHistoryBound 836, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 440, lowerHistoryBound 836, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[793]? = lowerHistoryWitnesses04[193]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk4 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 193 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness803_projection : (lowerHistoryWitness 803).lowerBound = lowerHistoryBound 440 ∧ (lowerHistoryWitness 803).upperBound = lowerHistoryBound 893 ∧ (lowerHistoryWitness 803).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses05[2]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 440, lowerHistoryBound 893, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 440, lowerHistoryBound 893, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[802]? = lowerHistoryWitnesses05[2]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk5 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 2 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness807_projection : (lowerHistoryWitness 807).lowerBound = lowerHistoryBound 440 ∧ (lowerHistoryWitness 807).upperBound = lowerHistoryBound 896 ∧ (lowerHistoryWitness 807).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses05[6]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 440, lowerHistoryBound 896, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 440, lowerHistoryBound 896, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[806]? = lowerHistoryWitnesses05[6]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk5 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 6 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness1020_projection : (lowerHistoryWitness 1020).lowerBound = lowerHistoryBound 440 ∧ (lowerHistoryWitness 1020).upperBound = lowerHistoryBound 1139 ∧ (lowerHistoryWitness 1020).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses06[19]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 440, lowerHistoryBound 1139, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 440, lowerHistoryBound 1139, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[1019]? = lowerHistoryWitnesses06[19]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk6 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 19 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness1036_projection : (lowerHistoryWitness 1036).lowerBound = lowerHistoryBound 440 ∧ (lowerHistoryWitness 1036).upperBound = lowerHistoryBound 1149 ∧ (lowerHistoryWitness 1036).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses06[35]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 440, lowerHistoryBound 1149, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 440, lowerHistoryBound 1149, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[1035]? = lowerHistoryWitnesses06[35]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk6 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 35 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness1048_projection : (lowerHistoryWitness 1048).lowerBound = lowerHistoryBound 440 ∧ (lowerHistoryWitness 1048).upperBound = lowerHistoryBound 1153 ∧ (lowerHistoryWitness 1048).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses06[47]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 440, lowerHistoryBound 1153, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 440, lowerHistoryBound 1153, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[1047]? = lowerHistoryWitnesses06[47]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk6 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 47 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
theorem witness1126_projection : (lowerHistoryWitness 1126).lowerBound = lowerHistoryBound 442 ∧ (lowerHistoryWitness 1126).upperBound = lowerHistoryBound 817 ∧ (lowerHistoryWitness 1126).rectangle = (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle) := by
  apply WitnessCompact16.projection_of_global_option
  have hl : (lowerHistoryWitnesses06[125]?).map WitnessCompact16.witnessShape = some (lowerHistoryBound 442, lowerHistoryBound 817, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)) := Eq.refl (some (lowerHistoryBound 442, lowerHistoryBound 817, (⟨(1/2),(4/5),(3/4),(4/5)⟩ : CertRectangle)))
  have hg : lowerHistoryWitnesses[1125]? = lowerHistoryWitnesses06[125]? := by
    unfold lowerHistoryWitnesses
    exact M7ContinueSep17.Finish50.Six.lookup_chunk6 lowerHistoryWitnesses01 lowerHistoryWitnesses02 lowerHistoryWitnesses03 lowerHistoryWitnesses04 lowerHistoryWitnesses05 lowerHistoryWitnesses06 WitnessCompact16.size01 WitnessCompact16.size02 WitnessCompact16.size03 WitnessCompact16.size04 WitnessCompact16.size05 125 (by decide)
  exact (congrArg (Option.map WitnessCompact16.witnessShape) hg).trans hl
noncomputable def blockWids : Nat → Nat × Nat
  | 302 => (429,880)
  | 310 => (429,885)
  | 322 => (429,1149)
  | 530 => (436,836)
  | 534 => (436,884)
  | 538 => (436,895)
  | 544 => (436,1139)
  | 638 => (440,665)
  | 674 => (440,711)
  | 770 => (440,814)
  | 794 => (440,836)
  | 803 => (440,893)
  | 807 => (440,896)
  | 1020 => (440,1139)
  | 1036 => (440,1149)
  | 1048 => (440,1153)
  | 1126 => (442,817)
  | _ => (0,0)
noncomputable def blockPreIDs : Nat → List Nat
  | 134 => [3,5,21,250,259,260,271,275,371,420,440,780,817,834,836,843,856,876,1175]
  | 135 => [3,5,21,250,259,260,275,283,371,420,436,440,780,817,836,843,856,876,1179]
  | 136 => [3,5,21,250,259,260,275,283,371,420,440,780,817,836,841,843,856,876,1177]
  | 137 => [3,5,21,250,259,260,275,371,420,440,780,817,834,836,843,856,876,1149,1179]
  | 138 => [3,5,21,250,260,271,275,284,371,420,429,440,780,817,834,843,856,876,880]
  | 139 => [3,5,21,250,260,271,275,284,371,420,440,780,817,819,834,843,856,876,893]
  | 140 => [3,5,21,250,260,271,275,371,420,440,780,817,834,836,843,856,876,880,1139]
  | 142 => [3,5,21,250,260,275,283,284,371,420,429,436,440,780,817,843,856,876,884]
  | 143 => [3,5,21,250,260,275,283,284,371,420,429,440,780,817,841,843,856,876,885]
  | 144 => [3,5,21,250,260,275,283,284,371,420,436,440,780,817,819,843,856,876,895]
  | 145 => [3,5,21,250,260,275,283,284,371,420,440,780,817,819,841,843,856,876,896]
  | 146 => [3,5,21,250,260,275,283,371,420,436,440,780,817,836,843,856,876,884,1139]
  | 148 => [3,5,21,250,260,275,283,371,420,440,780,817,836,841,843,856,876,885,1139]
  | 150 => [3,5,21,250,260,275,284,371,420,429,440,780,817,834,843,856,876,884,1149]
  | 151 => [3,5,21,250,260,275,284,371,420,440,780,817,819,834,843,856,876,895,1149]
  | 152 => [3,5,21,250,260,275,371,420,440,780,817,834,836,843,856,876,884,1139,1149]
  | 154 => [3,5,21,250,260,275,371,440,442,817,843,856]
  | 155 => [3,5,21,250,260,371,420,440,780,817,843,856,1153]
  | 234 => [3,7,21,239,260,371,425,440,751,814,843,856,1153]
  | 281 => [3,8,21,34,191,260,267,275,371,416,420,440,711,746,772,780,781,821,843,856,876,1157]
  | 282 => [3,8,21,34,191,260,267,371,416,420,440,711,746,772,780,781,821,843,856,1153,1157]
  | 283 => [3,8,21,34,191,260,275,371,416,420,440,711,746,780,781,843,856,876,1146]
  | 284 => [3,8,21,34,191,260,371,416,420,440,711,746,780,781,843,856,1146,1153]
  | 344 => [3,19,21,44,170,260,371,422,425,440,665,735,751,807,843,856,1131,1153]
  | _ => []
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
noncomputable def src596 : List (List Nat) := [[371,843,260,440,3,856,21,275,442,817,5,250]]
theorem sourceIDs596 : lowerHistorySourcePremises path596 = src596.map (List.map lowerHistoryBound) := by
  have hb : src596.map (List.map lowerHistoryBound) = expected596 := by
    simp only [src596, expected596, List.map_cons, List.map_nil, bound3, bound5, bound21, bound250, bound260, bound275, bound371, bound440, bound442, bound817, bound843, bound856]
  exact source596.trans hb.symm
theorem length596 : path596.alternatives = (lowerHistorySourcePremises path596).length := by
  rw [sourceIDs596]
  rfl
theorem binding596 : lowerHistoryPathBinding path596 := by
  apply BindingIds19.pathBinding_from_ids path596 src596 [] recs596 blockWids blockPreIDs 1025 1194
    ⟨premise_size, witness_size⟩ sourceIDs596 rfl records596 rfl
  · intro r hr _
    simp only [recs596, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise154)
  · intro r hr _
    simp only [recs596, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    · simpa only [blockWids, path596] using witness1126_projection
  · decide +kernel
  · exact BatchCoverage15.coverage_sound path596 recs596 records596 length596 (by decide +kernel)
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
open BindingNumeric20
theorem op271 : lowerHistoryNecessary ⟨⟨([1,2,3],[3,1,3]),(false,true)⟩,true,false,some (false,([3],[]),true)⟩ ([2,3],[3]) = some [bv751] := by
  decide +kernel
theorem op272 : lowerHistoryPull (lowerHistoryH2) ([2,3],[3]) true = bv1131 := by
  norm_num [bv1131, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op273 : lowerHistoryNormalization ([2,3,1],[3]) true true = bv422 := by
  norm_num [bv422, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op274 : lowerHistoryNecessary ⟨⟨([1,2,3,1],[3,1,3]),(true,true)⟩,true,false,some (true,([],[1]),false)⟩ ([2,3,1],[3]) = some [bv735] := by
  decide +kernel
theorem op275 : lowerHistoryNormalization ([2,3,1],[3,1]) false false = bv807 := by
  norm_num [bv807, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op276 : lowerHistoryNecessary ⟨⟨([1,2,3,1],[3,1,3,1]),(true,false)⟩,false,true,some (true,([1],[]),true)⟩ ([2,3,1],[3,1]) = some [bv19] := by
  decide +kernel
theorem op277 : lowerHistoryNormalization ([2,3,1,1],[3,1]) false false = bv665 := by
  norm_num [bv665, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op278 : lowerHistoryNecessary ⟨⟨([1,2,3,1,1],[3,1,3,1]),(false,false)⟩,false,true,some (false,([1],[]),false)⟩ ([2,3,1,1],[3,1]) = some [bv44] := by
  decide +kernel
theorem op279 : lowerHistoryPull (lowerHistoryH7) ([2,3,1,1],[3,1]) false = bv170 := by
  norm_num [bv170, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op280 : lowerHistoryPull (lowerHistoryHN) ([2,3,1,1],[3,1]) false = bv665 := by
  norm_num [bv665, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op261 : lowerHistoryNormalization ([2,3],[3,1]) false false = bv814 := by
  norm_num [bv814, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op281 : lowerHistoryNecessary ⟨⟨([1,2,3],[3,1,3,1]),(false,false)⟩,false,true,some (true,([1],[]),true)⟩ ([2,3],[3,1]) = some [bv7] := by
  decide +kernel
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
noncomputable def path597 : LowerHistoryPath := ⟨.right,3,[1],([2],[3]),false,[(([3],[]),true),(([],[1]),false),(([1],[]),true),(([1],[]),false)],([1,2,3,1,1],[3,1,3,1]),(false,false),false,2,⟨(1/2),(4/5),(3/4),(4/5)⟩,1⟩
noncomputable def raw597 : List (List CertBound) := [[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv1153,bv425,bv751,bv1131,bv422,bv735,bv807,bv19,bv665,bv44,bv170,bv665]]
noncomputable def expected597 : List (List CertBound) := [[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv1153,bv425,bv751,bv1131,bv422,bv735,bv807,bv19,bv665,bv44,bv170]]
theorem structural597 (ops : RootOps19.SourceOps) (b3 b19 b21 b44 b170 b260 b371 b422 b425 b440 b665 b735 b751 b807 b843 b856 b1131 b1153 : CertBound)
    (h0 : [lowerHistoryZero,lowerHistoryHN,lowerHistoryH7,lowerHistoryComplement lowerHistoryH9] = [b371,b843,b260,b440])
    (h257 : ops.relaxed ⟨([1],[3,1]),(false,false)⟩ = some [b3])
    (h2 : ops.normalization ([2],[3]) false false = b856)
    (h258 : ops.necessary ⟨⟨([1,2],[3,1,3]),(true,true)⟩,false,false,none⟩ ([2],[3]) = some [b21])
    (h269 : ops.pull ((lowerHistoryComplement lowerHistoryH7)) ([2],[3]) false = b1153)
    (h270 : ops.normalization ([2,3],[3]) true true = b425)
    (h271 : ops.necessary ⟨⟨([1,2,3],[3,1,3]),(false,true)⟩,true,false,some (false,([3],[]),true)⟩ ([2,3],[3]) = some [b751])
    (h272 : ops.pull (lowerHistoryH2) ([2,3],[3]) true = b1131)
    (h273 : ops.normalization ([2,3,1],[3]) true true = b422)
    (h274 : ops.necessary ⟨⟨([1,2,3,1],[3,1,3]),(true,true)⟩,true,false,some (true,([],[1]),false)⟩ ([2,3,1],[3]) = some [b735])
    (h275 : ops.normalization ([2,3,1],[3,1]) false false = b807)
    (h276 : ops.necessary ⟨⟨([1,2,3,1],[3,1,3,1]),(true,false)⟩,false,true,some (true,([1],[]),true)⟩ ([2,3,1],[3,1]) = some [b19])
    (h277 : ops.normalization ([2,3,1,1],[3,1]) false false = b665)
    (h278 : ops.necessary ⟨⟨([1,2,3,1,1],[3,1,3,1]),(false,false)⟩,false,true,some (false,([1],[]),false)⟩ ([2,3,1,1],[3,1]) = some [b44])
    (h279 : ops.pull (lowerHistoryH7) ([2,3,1,1],[3,1]) false = b170)
    (h280 : ops.pull (lowerHistoryHN) ([2,3,1,1],[3,1]) false = b665)
    : RootOps19.eval ops path597 = ([[b371,b843,b260,b440,b3,b856,b21,b1153,b425,b751,b1131,b422,b735,b807,b19,b665,b44,b170,b665]] : List (List CertBound)).map List.eraseDups := by
  have hc0 : lowerHistorySourceChoices ⟨⟨([1,2],[3,1,3]),(true,true)⟩,false,false,none⟩ ([3],[]) = [[(lowerHistoryComplement lowerHistoryH7)]] := by rfl
  have hc1 : lowerHistorySourceChoices ⟨⟨([1,2,3],[3,1,3]),(false,true)⟩,true,false,some (false,([3],[]),true)⟩ ([],[1]) = [[lowerHistoryH2]] := by rfl
  have hc2 : lowerHistorySourceChoices ⟨⟨([1,2,3,1],[3,1,3]),(true,true)⟩,true,false,some (true,([],[1]),false)⟩ ([1],[]) = [[]] := by rfl
  have hc3 : lowerHistorySourceChoices ⟨⟨([1,2,3,1],[3,1,3,1]),(true,false)⟩,false,true,some (true,([1],[]),true)⟩ ([1],[]) = [[]] := by rfl
  have hf0 : decide ((([3],[]) : LowerLabel) ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])]) = true := by decide
  have hf1 : decide ((([],[1]) : LowerLabel) ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])]) = true := by decide
  have hf2 : decide ((([1],[]) : LowerLabel) ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])]) = false := by decide
  have hf3 : decide ((([1],[]) : LowerLabel) ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])]) = false := by decide
  have he0 : decide (([3] : List ℕ+) ≠ []) = true := rfl
  have he1 : decide (([1] : List ℕ+) ≠ []) = true := rfl
  have he2 : decide (([] : List ℕ+) ≠ []) = false := rfl
  have hidpure (x : List (List CertBound)) : (pure x : Id _).run = x := rfl
  simp only [RootOps19.eval, path597, h0, h257, h2, h258, h269, h270, h271, h272, h273, h274, h275, h276, h277, h278, h279, h280, hc0, hc1, hc2, hc3, hf0, hf1, hf2, hf3, he0, he1, he2, reduceCtorEq, show (2 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 2 from by decide, show (4 : ℕ) ≠ 1 from by decide, show (4 : ℕ) ≠ 2 from by decide, Bool.decide_and, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, decide_false, decide_true, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true, Bool.false_or, Bool.true_or, or_false, true_or, or_true, eq_self_iff_true, List.reverseAux_cons, List.reverseAux_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.length, List.forIn_cons, List.forIn_nil, pure_bind, lowerHistoryFinalCuts, lowerHistoryInitialState, lowerHistoryRawStep, lowerHistoryAdvance, lowerHistoryOrient, List.map, List.flatMap, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, hidpure]
theorem rawSource597 : lowerHistorySourcePremises path597 = raw597.map List.eraseDups := by
  rw [← RootOps19.actual_eval]
  exact structural597 RootOps19.actualOps bv3 bv19 bv21 bv44 bv170 bv260 bv371 bv422 bv425 bv440 bv665 bv735 bv751 bv807 bv843 bv856 bv1131 bv1153 op0 op257 op2 op258 op269 op270 op271 op272 op273 op274 op275 op276 op277 op278 op279 op280
theorem dedup597 : raw597.map List.eraseDups = expected597 := by
  decide +kernel
theorem source597 : lowerHistorySourcePremises path597 = expected597 := (rawSource597).trans (dedup597)
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
noncomputable def src597 : List (List Nat) := [[371,843,260,440,3,856,21,1153,425,751,1131,422,735,807,19,665,44,170]]
theorem sourceIDs597 : lowerHistorySourcePremises path597 = src597.map (List.map lowerHistoryBound) := by
  have hb : src597.map (List.map lowerHistoryBound) = expected597 := by
    simp only [src597, expected597, List.map_cons, List.map_nil, bound3, bound19, bound21, bound44, bound170, bound260, bound371, bound422, bound425, bound440, bound665, bound735, bound751, bound807, bound843, bound856, bound1131, bound1153]
  exact source597.trans hb.symm
theorem length597 : path597.alternatives = (lowerHistorySourcePremises path597).length := by
  rw [sourceIDs597]
  rfl
theorem binding597 : lowerHistoryPathBinding path597 := by
  apply BindingIds19.pathBinding_from_ids path597 src597 [] recs597 blockWids blockPreIDs 1025 1194
    ⟨premise_size, witness_size⟩ sourceIDs597 rfl records597 rfl
  · intro r hr _
    simp only [recs597, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise344)
  · intro r hr _
    simp only [recs597, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    · simpa only [blockWids, path597] using witness638_projection
  · decide +kernel
  · exact BatchCoverage15.coverage_sound path597 recs597 records597 length597 (by decide +kernel)
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
open BindingNumeric20
theorem op263 : lowerHistoryPull (lowerHistoryH7) ([2,3],[3,1]) false = bv239 := by
  norm_num [bv239, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op264 : lowerHistoryPull (lowerHistoryHN) ([2,3],[3,1]) false = bv814 := by
  norm_num [bv814, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op282 : lowerHistoryPull (lowerHistoryH9) ([2],[3]) false = bv876 := by
  norm_num [bv876, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op283 : lowerHistoryNormalization ([2,2],[3]) true true = bv420 := by
  norm_num [bv420, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op284 : lowerHistoryNecessary ⟨⟨([1,2,2],[3,1,3]),(false,true)⟩,true,false,some (false,([2],[]),true)⟩ ([2,2],[3]) = some [bv780] := by
  decide +kernel
theorem op285 : lowerHistoryPull (lowerHistoryH2) ([2,2],[3]) true = bv1146 := by
  norm_num [bv1146, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op286 : lowerHistoryPull ((lowerHistoryComplement lowerHistoryH2)) ([2,2],[3]) true = bv267 := by
  norm_num [bv267, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op287 : lowerHistoryPull ((lowerHistoryComplement lowerHistoryH5)) ([2,2],[3]) true = bv821 := by
  norm_num [bv821, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op288 : lowerHistoryPull ((lowerHistoryComplement lowerHistoryH21)) ([2,2],[3]) true = bv772 := by
  norm_num [bv772, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op289 : lowerHistoryPull (lowerHistoryH23) ([2,2],[3]) true = bv1157 := by
  norm_num [bv1157, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op290 : lowerHistoryNormalization ([2,2,1],[3]) true true = bv416 := by
  norm_num [bv416, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op291 : lowerHistoryNecessary ⟨⟨([1,2,2,1],[3,1,3]),(true,true)⟩,true,false,some (true,([],[1]),false)⟩ ([2,2,1],[3]) = some [bv746] := by
  decide +kernel
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
noncomputable def path598 : LowerHistoryPath := ⟨.right,4,[1],([2],[3]),false,[(([3],[]),true),(([1],[]),true)],([1,2,3],[3,1,3,1]),(false,false),false,2,⟨(1/2),(4/5),(3/4),(4/5)⟩,1⟩
noncomputable def raw598 : List (List CertBound) := [[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv1153,bv425,bv751,bv814,bv7,bv239,bv814]]
noncomputable def expected598 : List (List CertBound) := [[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv1153,bv425,bv751,bv814,bv7,bv239]]
theorem structural598 (ops : RootOps19.SourceOps) (b3 b7 b21 b239 b260 b371 b425 b440 b751 b814 b843 b856 b1153 : CertBound)
    (h0 : [lowerHistoryZero,lowerHistoryHN,lowerHistoryH7,lowerHistoryComplement lowerHistoryH9] = [b371,b843,b260,b440])
    (h257 : ops.relaxed ⟨([1],[3,1]),(false,false)⟩ = some [b3])
    (h2 : ops.normalization ([2],[3]) false false = b856)
    (h258 : ops.necessary ⟨⟨([1,2],[3,1,3]),(true,true)⟩,false,false,none⟩ ([2],[3]) = some [b21])
    (h269 : ops.pull ((lowerHistoryComplement lowerHistoryH7)) ([2],[3]) false = b1153)
    (h270 : ops.normalization ([2,3],[3]) true true = b425)
    (h271 : ops.necessary ⟨⟨([1,2,3],[3,1,3]),(false,true)⟩,true,false,some (false,([3],[]),true)⟩ ([2,3],[3]) = some [b751])
    (h261 : ops.normalization ([2,3],[3,1]) false false = b814)
    (h281 : ops.necessary ⟨⟨([1,2,3],[3,1,3,1]),(false,false)⟩,false,true,some (true,([1],[]),true)⟩ ([2,3],[3,1]) = some [b7])
    (h263 : ops.pull (lowerHistoryH7) ([2,3],[3,1]) false = b239)
    (h264 : ops.pull (lowerHistoryHN) ([2,3],[3,1]) false = b814)
    : RootOps19.eval ops path598 = ([[b371,b843,b260,b440,b3,b856,b21,b1153,b425,b751,b814,b7,b239,b814]] : List (List CertBound)).map List.eraseDups := by
  have hc0 : lowerHistorySourceChoices ⟨⟨([1,2],[3,1,3]),(true,true)⟩,false,false,none⟩ ([3],[]) = [[(lowerHistoryComplement lowerHistoryH7)]] := by rfl
  have hc1 : lowerHistorySourceChoices ⟨⟨([1,2,3],[3,1,3]),(false,true)⟩,true,false,some (false,([3],[]),true)⟩ ([1],[]) = [[]] := by rfl
  have hf0 : decide ((([3],[]) : LowerLabel) ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])]) = true := by decide
  have hf1 : decide ((([1],[]) : LowerLabel) ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])]) = false := by decide
  have he0 : decide (([3] : List ℕ+) ≠ []) = true := rfl
  have he1 : decide (([1] : List ℕ+) ≠ []) = true := rfl
  have he2 : decide (([] : List ℕ+) ≠ []) = false := rfl
  have hidpure (x : List (List CertBound)) : (pure x : Id _).run = x := rfl
  simp only [RootOps19.eval, path598, h0, h257, h2, h258, h269, h270, h271, h261, h281, h263, h264, hc0, hc1, hf0, hf1, he0, he1, he2, reduceCtorEq, show (2 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 2 from by decide, show (4 : ℕ) ≠ 1 from by decide, show (4 : ℕ) ≠ 2 from by decide, Bool.decide_and, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, decide_false, decide_true, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true, Bool.false_or, Bool.true_or, or_false, true_or, or_true, eq_self_iff_true, List.reverseAux_cons, List.reverseAux_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.length, List.forIn_cons, List.forIn_nil, pure_bind, lowerHistoryFinalCuts, lowerHistoryInitialState, lowerHistoryRawStep, lowerHistoryAdvance, lowerHistoryOrient, List.map, List.flatMap, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, hidpure]
theorem rawSource598 : lowerHistorySourcePremises path598 = raw598.map List.eraseDups := by
  rw [← RootOps19.actual_eval]
  exact structural598 RootOps19.actualOps bv3 bv7 bv21 bv239 bv260 bv371 bv425 bv440 bv751 bv814 bv843 bv856 bv1153 op0 op257 op2 op258 op269 op270 op271 op261 op281 op263 op264
theorem dedup598 : raw598.map List.eraseDups = expected598 := by
  decide +kernel
theorem source598 : lowerHistorySourcePremises path598 = expected598 := (rawSource598).trans (dedup598)
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
noncomputable def src598 : List (List Nat) := [[371,843,260,440,3,856,21,1153,425,751,814,7,239]]
theorem sourceIDs598 : lowerHistorySourcePremises path598 = src598.map (List.map lowerHistoryBound) := by
  have hb : src598.map (List.map lowerHistoryBound) = expected598 := by
    simp only [src598, expected598, List.map_cons, List.map_nil, bound3, bound7, bound21, bound239, bound260, bound371, bound425, bound440, bound751, bound814, bound843, bound856, bound1153]
  exact source598.trans hb.symm
theorem length598 : path598.alternatives = (lowerHistorySourcePremises path598).length := by
  rw [sourceIDs598]
  rfl
theorem binding598 : lowerHistoryPathBinding path598 := by
  apply BindingIds19.pathBinding_from_ids path598 src598 [] recs598 blockWids blockPreIDs 1025 1194
    ⟨premise_size, witness_size⟩ sourceIDs598 rfl records598 rfl
  · intro r hr _
    simp only [recs598, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise234)
  · intro r hr _
    simp only [recs598, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    · simpa only [blockWids, path598] using witness770_projection
  · decide +kernel
  · exact BatchCoverage15.coverage_sound path598 recs598 records598 length598 (by decide +kernel)
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
open BindingNumeric20
theorem op292 : lowerHistoryNormalization ([2,2,1],[3,1]) false false = bv781 := by
  norm_num [bv781, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op293 : lowerHistoryNecessary ⟨⟨([1,2,2,1],[3,1,3,1]),(true,false)⟩,false,true,some (true,([1],[]),true)⟩ ([2,2,1],[3,1]) = some [bv8] := by
  decide +kernel
theorem op294 : lowerHistoryNormalization ([2,2,1,1],[3,1]) false false = bv711 := by
  norm_num [bv711, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op295 : lowerHistoryNecessary ⟨⟨([1,2,2,1,1],[3,1,3,1]),(false,false)⟩,false,true,some (false,([1],[]),false)⟩ ([2,2,1,1],[3,1]) = some [bv34] := by
  decide +kernel
theorem op296 : lowerHistoryPull (lowerHistoryH7) ([2,2,1,1],[3,1]) false = bv191 := by
  norm_num [bv191, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op297 : lowerHistoryPull (lowerHistoryHN) ([2,2,1,1],[3,1]) false = bv711 := by
  norm_num [bv711, lowerHistoryPull, lowerHistoryComplement, h2, h5, h6, h7, h7m, h9, h21, h23, hn, bh2, bh5, bh6, bh7, bh7m, bh9, bh21, bh23, bhn, lowerHistoryNormalization, lowerHistoryWH, lowerHistoryCF, lowerHistoryMatrix, lowerHistoryThreshold, lowerHistorySort, lowerHistoryLex, lowerHistoryAbs, lowerHistoryDiv, RootInv18.quadratic_three, RootInv18.quadratic_twenty_one, lowerHistorySign, lowerHistoryQuadSign, lowerHistoryRatSign, lowerHistoryNeg, lowerHistoryAlpha, lowerHistoryBeta, lowerHistoryTau, lowerHistoryRat, certFieldScale, certFieldMul, certFieldAdd, certFieldSub]
theorem op298 : lowerHistoryNecessary ⟨⟨([1,2,2],[3,1,3,1]),(false,false)⟩,false,true,some (true,([1],[]),true)⟩ ([2,2],[3,1]) = some [bv5] := by
  decide +kernel
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
noncomputable def path599 : LowerHistoryPath := ⟨.right,5,[1],([2],[3]),false,[(([2],[]),true),(([],[1]),false),(([1],[]),true),(([1],[]),false)],([1,2,2,1,1],[3,1,3,1]),(false,false),false,2,⟨(1/2),(4/5),(3/4),(4/5)⟩,4⟩
noncomputable def raw599 : List (List CertBound) := [[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv1153,bv420,bv780,bv1146,bv416,bv746,bv781,bv8,bv711,bv34,bv191,bv711],[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv1153,bv420,bv780,bv267,bv821,bv772,bv1157,bv416,bv746,bv781,bv8,bv711,bv34,bv191,bv711],[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv275,bv876,bv420,bv780,bv1146,bv416,bv746,bv781,bv8,bv711,bv34,bv191,bv711],[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv275,bv876,bv420,bv780,bv267,bv821,bv772,bv1157,bv416,bv746,bv781,bv8,bv711,bv34,bv191,bv711]]
noncomputable def expected599 : List (List CertBound) := [[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv1153,bv420,bv780,bv1146,bv416,bv746,bv781,bv8,bv711,bv34,bv191],[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv1153,bv420,bv780,bv267,bv821,bv772,bv1157,bv416,bv746,bv781,bv8,bv711,bv34,bv191],[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv275,bv876,bv420,bv780,bv1146,bv416,bv746,bv781,bv8,bv711,bv34,bv191],[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv275,bv876,bv420,bv780,bv267,bv821,bv772,bv1157,bv416,bv746,bv781,bv8,bv711,bv34,bv191]]
theorem structural599 (ops : RootOps19.SourceOps) (b3 b8 b21 b34 b191 b260 b267 b275 b371 b416 b420 b440 b711 b746 b772 b780 b781 b821 b843 b856 b876 b1146 b1153 b1157 : CertBound)
    (h0 : [lowerHistoryZero,lowerHistoryHN,lowerHistoryH7,lowerHistoryComplement lowerHistoryH9] = [b371,b843,b260,b440])
    (h257 : ops.relaxed ⟨([1],[3,1]),(false,false)⟩ = some [b3])
    (h2 : ops.normalization ([2],[3]) false false = b856)
    (h258 : ops.necessary ⟨⟨([1,2],[3,1,3]),(true,true)⟩,false,false,none⟩ ([2],[3]) = some [b21])
    (h269 : ops.pull ((lowerHistoryComplement lowerHistoryH7)) ([2],[3]) false = b1153)
    (h259 : ops.pull (lowerHistoryH7) ([2],[3]) false = b275)
    (h282 : ops.pull (lowerHistoryH9) ([2],[3]) false = b876)
    (h283 : ops.normalization ([2,2],[3]) true true = b420)
    (h284 : ops.necessary ⟨⟨([1,2,2],[3,1,3]),(false,true)⟩,true,false,some (false,([2],[]),true)⟩ ([2,2],[3]) = some [b780])
    (h285 : ops.pull (lowerHistoryH2) ([2,2],[3]) true = b1146)
    (h286 : ops.pull ((lowerHistoryComplement lowerHistoryH2)) ([2,2],[3]) true = b267)
    (h287 : ops.pull ((lowerHistoryComplement lowerHistoryH5)) ([2,2],[3]) true = b821)
    (h288 : ops.pull ((lowerHistoryComplement lowerHistoryH21)) ([2,2],[3]) true = b772)
    (h289 : ops.pull (lowerHistoryH23) ([2,2],[3]) true = b1157)
    (h290 : ops.normalization ([2,2,1],[3]) true true = b416)
    (h291 : ops.necessary ⟨⟨([1,2,2,1],[3,1,3]),(true,true)⟩,true,false,some (true,([],[1]),false)⟩ ([2,2,1],[3]) = some [b746])
    (h292 : ops.normalization ([2,2,1],[3,1]) false false = b781)
    (h293 : ops.necessary ⟨⟨([1,2,2,1],[3,1,3,1]),(true,false)⟩,false,true,some (true,([1],[]),true)⟩ ([2,2,1],[3,1]) = some [b8])
    (h294 : ops.normalization ([2,2,1,1],[3,1]) false false = b711)
    (h295 : ops.necessary ⟨⟨([1,2,2,1,1],[3,1,3,1]),(false,false)⟩,false,true,some (false,([1],[]),false)⟩ ([2,2,1,1],[3,1]) = some [b34])
    (h296 : ops.pull (lowerHistoryH7) ([2,2,1,1],[3,1]) false = b191)
    (h297 : ops.pull (lowerHistoryHN) ([2,2,1,1],[3,1]) false = b711)
    : RootOps19.eval ops path599 = ([[b371,b843,b260,b440,b3,b856,b21,b1153,b420,b780,b1146,b416,b746,b781,b8,b711,b34,b191,b711],[b371,b843,b260,b440,b3,b856,b21,b1153,b420,b780,b267,b821,b772,b1157,b416,b746,b781,b8,b711,b34,b191,b711],[b371,b843,b260,b440,b3,b856,b21,b275,b876,b420,b780,b1146,b416,b746,b781,b8,b711,b34,b191,b711],[b371,b843,b260,b440,b3,b856,b21,b275,b876,b420,b780,b267,b821,b772,b1157,b416,b746,b781,b8,b711,b34,b191,b711]] : List (List CertBound)).map List.eraseDups := by
  have hc0 : lowerHistorySourceChoices ⟨⟨([1,2],[3,1,3]),(true,true)⟩,false,false,none⟩ ([2],[]) = [[(lowerHistoryComplement lowerHistoryH7)],[lowerHistoryH7,lowerHistoryH9]] := by rfl
  have hc1 : lowerHistorySourceChoices ⟨⟨([1,2,2],[3,1,3]),(false,true)⟩,true,false,some (false,([2],[]),true)⟩ ([],[1]) = [[lowerHistoryH2],[(lowerHistoryComplement lowerHistoryH2),(lowerHistoryComplement lowerHistoryH5),(lowerHistoryComplement lowerHistoryH21),lowerHistoryH23]] := by rfl
  have hc2 : lowerHistorySourceChoices ⟨⟨([1,2,2,1],[3,1,3]),(true,true)⟩,true,false,some (true,([],[1]),false)⟩ ([1],[]) = [[]] := by rfl
  have hc3 : lowerHistorySourceChoices ⟨⟨([1,2,2,1],[3,1,3,1]),(true,false)⟩,false,true,some (true,([1],[]),true)⟩ ([1],[]) = [[]] := by rfl
  have hf0 : decide ((([2],[]) : LowerLabel) ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])]) = true := by decide
  have hf1 : decide ((([],[1]) : LowerLabel) ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])]) = true := by decide
  have hf2 : decide ((([1],[]) : LowerLabel) ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])]) = false := by decide
  have hf3 : decide ((([1],[]) : LowerLabel) ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])]) = false := by decide
  have he0 : decide (([3] : List ℕ+) ≠ []) = true := rfl
  have he1 : decide (([1] : List ℕ+) ≠ []) = true := rfl
  have he2 : decide (([] : List ℕ+) ≠ []) = false := rfl
  have hidpure (x : List (List CertBound)) : (pure x : Id _).run = x := rfl
  simp only [RootOps19.eval, path599, h0, h257, h2, h258, h269, h259, h282, h283, h284, h285, h286, h287, h288, h289, h290, h291, h292, h293, h294, h295, h296, h297, hc0, hc1, hc2, hc3, hf0, hf1, hf2, hf3, he0, he1, he2, reduceCtorEq, show (2 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 2 from by decide, show (4 : ℕ) ≠ 1 from by decide, show (4 : ℕ) ≠ 2 from by decide, Bool.decide_and, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, decide_false, decide_true, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true, Bool.false_or, Bool.true_or, or_false, true_or, or_true, eq_self_iff_true, List.reverseAux_cons, List.reverseAux_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.length, List.forIn_cons, List.forIn_nil, pure_bind, lowerHistoryFinalCuts, lowerHistoryInitialState, lowerHistoryRawStep, lowerHistoryAdvance, lowerHistoryOrient, List.map, List.flatMap, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, hidpure]
theorem rawSource599 : lowerHistorySourcePremises path599 = raw599.map List.eraseDups := by
  rw [← RootOps19.actual_eval]
  exact structural599 RootOps19.actualOps bv3 bv8 bv21 bv34 bv191 bv260 bv267 bv275 bv371 bv416 bv420 bv440 bv711 bv746 bv772 bv780 bv781 bv821 bv843 bv856 bv876 bv1146 bv1153 bv1157 op0 op257 op2 op258 op269 op259 op282 op283 op284 op285 op286 op287 op288 op289 op290 op291 op292 op293 op294 op295 op296 op297
theorem dedup599 : raw599.map List.eraseDups = expected599 := by
  decide +kernel
theorem source599 : lowerHistorySourcePremises path599 = expected599 := (rawSource599).trans (dedup599)
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
noncomputable def src599 : List (List Nat) := [[371,843,260,440,3,856,21,1153,420,780,1146,416,746,781,8,711,34,191],[371,843,260,440,3,856,21,1153,420,780,267,821,772,1157,416,746,781,8,711,34,191],[371,843,260,440,3,856,21,275,876,420,780,1146,416,746,781,8,711,34,191],[371,843,260,440,3,856,21,275,876,420,780,267,821,772,1157,416,746,781,8,711,34,191]]
theorem sourceIDs599 : lowerHistorySourcePremises path599 = src599.map (List.map lowerHistoryBound) := by
  have hb : src599.map (List.map lowerHistoryBound) = expected599 := by
    simp only [src599, expected599, List.map_cons, List.map_nil, bound3, bound8, bound21, bound34, bound191, bound260, bound267, bound275, bound371, bound416, bound420, bound440, bound711, bound746, bound772, bound780, bound781, bound821, bound843, bound856, bound876, bound1146, bound1153, bound1157]
  exact source599.trans hb.symm
theorem length599 : path599.alternatives = (lowerHistorySourcePremises path599).length := by
  rw [sourceIDs599]
  rfl
theorem binding599 : lowerHistoryPathBinding path599 := by
  apply BindingIds19.pathBinding_from_ids path599 src599 [] recs599 blockWids blockPreIDs 1025 1194
    ⟨premise_size, witness_size⟩ sourceIDs599 rfl records599 rfl
  · intro r hr _
    simp only [recs599, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise284)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise282)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise283)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise281)
  · intro r hr _
    simp only [recs599, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simpa only [blockWids, path599] using witness674_projection
    · simpa only [blockWids, path599] using witness674_projection
    · simpa only [blockWids, path599] using witness674_projection
    · simpa only [blockWids, path599] using witness674_projection
  · decide +kernel
  · exact BatchCoverage15.coverage_sound path599 recs599 records599 length599 (by decide +kernel)
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
noncomputable def path600 : LowerHistoryPath := ⟨.right,6,[1],([2],[3]),false,[(([2],[]),true),(([1],[]),true)],([1,2,2],[3,1,3,1]),(false,false),false,2,⟨(1/2),(4/5),(3/4),(4/5)⟩,2⟩
noncomputable def raw600 : List (List CertBound) := [[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv1153,bv420,bv780,bv817,bv5,bv250,bv817],[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv275,bv876,bv420,bv780,bv817,bv5,bv250,bv817]]
noncomputable def expected600 : List (List CertBound) := [[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv1153,bv420,bv780,bv817,bv5,bv250],[bv371,bv843,bv260,bv440,bv3,bv856,bv21,bv275,bv876,bv420,bv780,bv817,bv5,bv250]]
theorem structural600 (ops : RootOps19.SourceOps) (b3 b5 b21 b250 b260 b275 b371 b420 b440 b780 b817 b843 b856 b876 b1153 : CertBound)
    (h0 : [lowerHistoryZero,lowerHistoryHN,lowerHistoryH7,lowerHistoryComplement lowerHistoryH9] = [b371,b843,b260,b440])
    (h257 : ops.relaxed ⟨([1],[3,1]),(false,false)⟩ = some [b3])
    (h2 : ops.normalization ([2],[3]) false false = b856)
    (h258 : ops.necessary ⟨⟨([1,2],[3,1,3]),(true,true)⟩,false,false,none⟩ ([2],[3]) = some [b21])
    (h269 : ops.pull ((lowerHistoryComplement lowerHistoryH7)) ([2],[3]) false = b1153)
    (h259 : ops.pull (lowerHistoryH7) ([2],[3]) false = b275)
    (h282 : ops.pull (lowerHistoryH9) ([2],[3]) false = b876)
    (h283 : ops.normalization ([2,2],[3]) true true = b420)
    (h284 : ops.necessary ⟨⟨([1,2,2],[3,1,3]),(false,true)⟩,true,false,some (false,([2],[]),true)⟩ ([2,2],[3]) = some [b780])
    (h265 : ops.normalization ([2,2],[3,1]) false false = b817)
    (h298 : ops.necessary ⟨⟨([1,2,2],[3,1,3,1]),(false,false)⟩,false,true,some (true,([1],[]),true)⟩ ([2,2],[3,1]) = some [b5])
    (h267 : ops.pull (lowerHistoryH7) ([2,2],[3,1]) false = b250)
    (h268 : ops.pull (lowerHistoryHN) ([2,2],[3,1]) false = b817)
    : RootOps19.eval ops path600 = ([[b371,b843,b260,b440,b3,b856,b21,b1153,b420,b780,b817,b5,b250,b817],[b371,b843,b260,b440,b3,b856,b21,b275,b876,b420,b780,b817,b5,b250,b817]] : List (List CertBound)).map List.eraseDups := by
  have hc0 : lowerHistorySourceChoices ⟨⟨([1,2],[3,1,3]),(true,true)⟩,false,false,none⟩ ([2],[]) = [[(lowerHistoryComplement lowerHistoryH7)],[lowerHistoryH7,lowerHistoryH9]] := by rfl
  have hc1 : lowerHistorySourceChoices ⟨⟨([1,2,2],[3,1,3]),(false,true)⟩,true,false,some (false,([2],[]),true)⟩ ([1],[]) = [[]] := by rfl
  have hf0 : decide ((([2],[]) : LowerLabel) ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])]) = true := by decide
  have hf1 : decide ((([1],[]) : LowerLabel) ∈ [(([2],[]) : LowerLabel),([3],[]),([],[1])]) = false := by decide
  have he0 : decide (([3] : List ℕ+) ≠ []) = true := rfl
  have he1 : decide (([1] : List ℕ+) ≠ []) = true := rfl
  have he2 : decide (([] : List ℕ+) ≠ []) = false := rfl
  have hidpure (x : List (List CertBound)) : (pure x : Id _).run = x := rfl
  simp only [RootOps19.eval, path600, h0, h257, h2, h258, h269, h259, h282, h283, h284, h265, h298, h267, h268, hc0, hc1, hf0, hf1, he0, he1, he2, reduceCtorEq, show (2 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 1 from by decide, show (3 : ℕ) ≠ 2 from by decide, show (4 : ℕ) ≠ 1 from by decide, show (4 : ℕ) ≠ 2 from by decide, Bool.decide_and, Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, if_false, if_true, decide_false, decide_true, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, Bool.xor_false, Bool.xor_true, Bool.false_or, Bool.true_or, or_false, true_or, or_true, eq_self_iff_true, List.reverseAux_cons, List.reverseAux_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.length, List.forIn_cons, List.forIn_nil, pure_bind, lowerHistoryFinalCuts, lowerHistoryInitialState, lowerHistoryRawStep, lowerHistoryAdvance, lowerHistoryOrient, List.map, List.flatMap, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, hidpure]
theorem rawSource600 : lowerHistorySourcePremises path600 = raw600.map List.eraseDups := by
  rw [← RootOps19.actual_eval]
  exact structural600 RootOps19.actualOps bv3 bv5 bv21 bv250 bv260 bv275 bv371 bv420 bv440 bv780 bv817 bv843 bv856 bv876 bv1153 op0 op257 op2 op258 op269 op259 op282 op283 op284 op265 op298 op267 op268
theorem dedup600 : raw600.map List.eraseDups = expected600 := by
  decide +kernel
theorem source600 : lowerHistorySourcePremises path600 = expected600 := (rawSource600).trans (dedup600)
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
noncomputable def extraIDs600 : List (List Nat) := [[836,1139,834,1149,884],[836,1139,834,271,880],[836,1139,283,436,884],[836,1139,283,841,885],[836,259,834,1149,1179],[836,259,834,271,1175],[836,259,283,436,1179],[836,259,283,841,1177],[284,429,834,1149,884],[284,429,834,271,880],[284,429,283,436,884],[284,429,283,841,885],[284,819,834,1149,895],[284,819,834,271,893],[284,819,283,436,895],[284,819,283,841,896]]
noncomputable def extraExpected600 : List (List CertBound) := [[bv836,bv1139,bv834,bv1149,bv884],[bv836,bv1139,bv834,bv271,bv880],[bv836,bv1139,bv283,bv436,bv884],[bv836,bv1139,bv283,bv841,bv885],[bv836,bv259,bv834,bv1149,bv1179],[bv836,bv259,bv834,bv271,bv1175],[bv836,bv259,bv283,bv436,bv1179],[bv836,bv259,bv283,bv841,bv1177],[bv284,bv429,bv834,bv1149,bv884],[bv284,bv429,bv834,bv271,bv880],[bv284,bv429,bv283,bv436,bv884],[bv284,bv429,bv283,bv841,bv885],[bv284,bv819,bv834,bv1149,bv895],[bv284,bv819,bv834,bv271,bv893],[bv284,bv819,bv283,bv436,bv895],[bv284,bv819,bv283,bv841,bv896]]
theorem extraValues600 : (List.range 16).map (BindingIds19.extras path600) = extraExpected600 := by
  decide +kernel
theorem extraIDs_sound600 : (List.range extraIDs600.length).map (BindingIds19.extras path600) = extraIDs600.map (List.map lowerHistoryBound) := by
  have hb : extraIDs600.map (List.map lowerHistoryBound) = extraExpected600 := by
    simp only [extraIDs600, extraExpected600, List.map_cons, List.map_nil, bound259, bound271, bound283, bound284, bound429, bound436, bound819, bound834, bound836, bound841, bound880, bound884, bound885, bound893, bound895, bound896, bound1139, bound1149, bound1175, bound1177, bound1179]
  exact extraValues600.trans hb.symm
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
noncomputable def src600 : List (List Nat) := [[371,843,260,440,3,856,21,1153,420,780,817,5,250],[371,843,260,440,3,856,21,275,876,420,780,817,5,250]]
theorem sourceIDs600 : lowerHistorySourcePremises path600 = src600.map (List.map lowerHistoryBound) := by
  have hb : src600.map (List.map lowerHistoryBound) = expected600 := by
    simp only [src600, expected600, List.map_cons, List.map_nil, bound3, bound5, bound21, bound250, bound260, bound275, bound371, bound420, bound440, bound780, bound817, bound843, bound856, bound876, bound1153]
  exact source600.trans hb.symm
theorem length600 : path600.alternatives = (lowerHistorySourcePremises path600).length := by
  rw [sourceIDs600]
  rfl
theorem binding600 : lowerHistoryPathBinding path600 := by
  apply BindingIds19.pathBinding_from_ids path600 src600 extraIDs600 recs600 blockWids blockPreIDs 1025 1194
    ⟨premise_size, witness_size⟩ sourceIDs600 extraIDs_sound600 records600 rfl
  · intro r hr _
    simp only [recs600, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise155)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise152)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise140)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise146)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise148)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise137)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise134)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise135)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise136)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise150)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise138)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise142)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise143)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise151)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise139)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise144)
    · simpa only [blockPreIDs, lowerHistoryPremise, Nat.reduceSub, Option.getD_some] using (congrArg (fun o : Option (List Nat) => (o.getD []).map lowerHistoryBound) premise145)
  · intro r hr _
    simp only [recs600, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [blockWids, path600] using witness1048_projection
    · simpa only [blockWids, path600] using witness1020_projection
    · simpa only [blockWids, path600] using witness1020_projection
    · simpa only [blockWids, path600] using witness544_projection
    · simpa only [blockWids, path600] using witness1020_projection
    · simpa only [blockWids, path600] using witness1036_projection
    · simpa only [blockWids, path600] using witness794_projection
    · simpa only [blockWids, path600] using witness530_projection
    · simpa only [blockWids, path600] using witness794_projection
    · simpa only [blockWids, path600] using witness322_projection
    · simpa only [blockWids, path600] using witness302_projection
    · simpa only [blockWids, path600] using witness534_projection
    · simpa only [blockWids, path600] using witness310_projection
    · simpa only [blockWids, path600] using witness1036_projection
    · simpa only [blockWids, path600] using witness803_projection
    · simpa only [blockWids, path600] using witness538_projection
    · simpa only [blockWids, path600] using witness807_projection
  · decide +kernel
  · exact BatchCoverage15.coverage_sound path600 recs600 records600 length600 (by decide +kernel)
end M7ContinueSep17.Noninitial20260918.B595_600

set_option Elab.async false
set_option maxRecDepth 30000
open Freiman
namespace M7ContinueSep17.CatalogueGeneral
theorem pathSizeL : lowerHistoryPathsL.size = 594 := by rfl
theorem pathSizeR : lowerHistoryPathsR.size = 90 := by rfl
theorem pathSizeM : lowerHistoryPathsM.size = 312 := by rfl
theorem pathSizeX : lowerHistoryPathsX.size = 90 := by rfl
theorem pathSizeH : lowerHistoryPathsH.size = 406 := by rfl
theorem pathLookupL (i : Nat) (hi : i < 594) : lowerHistoryPaths[0+i]? = lowerHistoryPathsL[i]? := by
  unfold lowerHistoryPaths
  rw [Array.getElem?_append_left (xs := lowerHistoryPathsL ++ lowerHistoryPathsR ++ lowerHistoryPathsM ++ lowerHistoryPathsX) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryPathsL ++ lowerHistoryPathsR ++ lowerHistoryPathsM) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryPathsL ++ lowerHistoryPathsR) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryPathsL) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  simp only [Nat.zero_add]
theorem pathLookupR (i : Nat) (hi : i < 90) : lowerHistoryPaths[594+i]? = lowerHistoryPathsR[i]? := by
  unfold lowerHistoryPaths
  rw [Array.getElem?_append_left (xs := lowerHistoryPathsL ++ lowerHistoryPathsR ++ lowerHistoryPathsM ++ lowerHistoryPathsX) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryPathsL ++ lowerHistoryPathsR ++ lowerHistoryPathsM) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryPathsL ++ lowerHistoryPathsR) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  rw [Array.getElem?_append_right (xs := lowerHistoryPathsL) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]
  exact congrArg (fun j => lowerHistoryPathsR[j]?) (by omega)
theorem pathLookupM (i : Nat) (hi : i < 312) : lowerHistoryPaths[684+i]? = lowerHistoryPathsM[i]? := by
  unfold lowerHistoryPaths
  rw [Array.getElem?_append_left (xs := lowerHistoryPathsL ++ lowerHistoryPathsR ++ lowerHistoryPathsM ++ lowerHistoryPathsX) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  rw [Array.getElem?_append_left (xs := lowerHistoryPathsL ++ lowerHistoryPathsR ++ lowerHistoryPathsM) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  rw [Array.getElem?_append_right (xs := lowerHistoryPathsL ++ lowerHistoryPathsR) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]
  exact congrArg (fun j => lowerHistoryPathsM[j]?) (by omega)
theorem pathLookupX (i : Nat) (hi : i < 90) : lowerHistoryPaths[996+i]? = lowerHistoryPathsX[i]? := by
  unfold lowerHistoryPaths
  rw [Array.getElem?_append_left (xs := lowerHistoryPathsL ++ lowerHistoryPathsR ++ lowerHistoryPathsM ++ lowerHistoryPathsX) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  rw [Array.getElem?_append_right (xs := lowerHistoryPathsL ++ lowerHistoryPathsR ++ lowerHistoryPathsM) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]
  exact congrArg (fun j => lowerHistoryPathsX[j]?) (by omega)
theorem pathLookupH (i : Nat) (hi : i < 406) : lowerHistoryPaths[1086+i]? = lowerHistoryPathsH[i]? := by
  unfold lowerHistoryPaths
  rw [Array.getElem?_append_right (xs := lowerHistoryPathsL ++ lowerHistoryPathsR ++ lowerHistoryPathsM ++ lowerHistoryPathsX) (by simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]; omega)]
  simp only [Array.size_append, pathSizeL, pathSizeR, pathSizeM, pathSizeX, pathSizeH]
  exact congrArg (fun j => lowerHistoryPathsH[j]?) (by omega)
end M7ContinueSep17.CatalogueGeneral

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman M7SplitSep17
namespace M7ContinueSep17.Noninitial20260918.B595_600
theorem _root_.solution : lowerHistoryBindingBatch 595 600 := by
  intro i hlo hhi p hp
  interval_cases i
  · have hl : lowerHistoryPaths[595]? = some M7ContinueSep17.Noninitial20260918.B595_600.path596 := by
      rw [M7ContinueSep17.CatalogueGeneral.pathLookupR 1 (by decide)]
      rfl
    have he := Option.some.inj (hl.symm.trans hp)
    subst p
    exact binding596
  · have hl : lowerHistoryPaths[596]? = some M7ContinueSep17.Noninitial20260918.B595_600.path597 := by
      rw [M7ContinueSep17.CatalogueGeneral.pathLookupR 2 (by decide)]
      rfl
    have he := Option.some.inj (hl.symm.trans hp)
    subst p
    exact binding597
  · have hl : lowerHistoryPaths[597]? = some M7ContinueSep17.Noninitial20260918.B595_600.path598 := by
      rw [M7ContinueSep17.CatalogueGeneral.pathLookupR 3 (by decide)]
      rfl
    have he := Option.some.inj (hl.symm.trans hp)
    subst p
    exact binding598
  · have hl : lowerHistoryPaths[598]? = some M7ContinueSep17.Noninitial20260918.B595_600.path599 := by
      rw [M7ContinueSep17.CatalogueGeneral.pathLookupR 4 (by decide)]
      rfl
    have he := Option.some.inj (hl.symm.trans hp)
    subst p
    exact binding599
  · have hl : lowerHistoryPaths[599]? = some M7ContinueSep17.Noninitial20260918.B595_600.path600 := by
      rw [M7ContinueSep17.CatalogueGeneral.pathLookupR 5 (by decide)]
      rfl
    have he := Option.some.inj (hl.symm.trans hp)
    subst p
    exact binding600
end M7ContinueSep17.Noninitial20260918.B595_600

#print axioms solution
