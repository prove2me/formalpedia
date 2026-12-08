-- Prove2me | solution 1 for PPSLattice.PolyTimeOn.encNat_add_tuple4
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T21:21:26.090888+00:00
-- url     : https://prove2.me/submissions/196afe0f-24f4-4e33-9132-12a56d74464b

import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_75.hex_f1.Def_PPSLattice_PolyTimeOn
import Theorems.hex_d3.hex_6c.Thm_Turing_SubsequentialTransducer_tm2_polytime
import Theorems.hex_2b.hex_08.Thm_Turing_TM2ComputableInPolyTime_tee
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime

open QAlgorithms.Complexity Turing
set_option autoImplicit false

namespace PPSLattice

private abbrev FrameState := Fin 5 × Option Bool

private def previous (remaining : Fin 5) : Fin 5 :=
  ⟨remaining.val - 1, (Nat.sub_le _ _).trans_lt remaining.isLt⟩

/-- Before four tuple fields have ended, copy all bits in prefix mode and discard them in
sum mode. After the four fields, copy only `true` bits in sum mode. -/
private def frameStep (sumMode : Bool) (state : FrameState) (b : Bool) : FrameState × Str :=
  if state.1 = 0 then (state, if sumMode && b then [true] else [])
  else
    let n := match state.2 with
      | some false => if b then previous state.1 else state.1
      | _ => state.1
    let phase := match state.2 with
      | none => some b
      | some _ => none
    ((n, phase), if sumMode then [] else [b])

private def frameFinish (sumMode : Bool) (_ : FrameState) : Str := if sumMode then [false] else []

private def frameRun (sumMode : Bool) (remaining : Fin 5) : Str → Str :=
  SubsequentialTransducer.run (frameStep sumMode) (frameFinish sumMode) (remaining, none)

private theorem frameRun_field (sumMode : Bool) (remaining : Fin 5) (h : remaining ≠ 0)
    (field tail : Str) :
    frameRun sumMode remaining (BeyondDS.selfDelim field ++ tail) =
      (if sumMode then [] else BeyondDS.selfDelim field) ++ frameRun sumMode (previous remaining) tail := by
  induction field with
  | nil => cases sumMode <;> simp [frameRun, frameStep, h, BeyondDS.selfDelim, SubsequentialTransducer.run]
  | cons b field ih =>
    change frameRun sumMode remaining (b :: b :: (BeyondDS.selfDelim field ++ tail)) = _
    cases sumMode <;> cases b <;>
      simp [frameRun, frameStep, h, BeyondDS.selfDelim, SubsequentialTransducer.run] at ih ⊢ <;>
      simp [ih]

private theorem frameRun_zero (sumMode : Bool) (tail : Str) :
    frameRun sumMode 0 tail = if sumMode then tail.filter id ++ [false] else [] := by
  induction tail with
  | nil => cases sumMode <;> rfl
  | cons b tail ih =>
    cases sumMode <;> cases b <;>
      simpa [frameRun, frameStep, SubsequentialTransducer.run] using ih

private def prefixFour : Str → Str := frameRun false 4
private def sumAfterFour : Str → Str := frameRun true 4

private theorem prefixFour_tuple (a b c d tail : Str) :
    prefixFour (BeyondDS.tup [a, b, c, d] ++ tail) = BeyondDS.tup [a, b, c, d] := by
  let sd := BeyondDS.selfDelim
  unfold prefixFour
  simp only [BeyondDS.tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [frameRun_field false 4 (by decide)]
  change sd a ++ frameRun false 3 _ = _
  rw [frameRun_field false 3 (by decide)]
  change sd a ++ (sd b ++ frameRun false 2 _) = _
  rw [frameRun_field false 2 (by decide)]
  change sd a ++ (sd b ++ (sd c ++ frameRun false 1 _)) = _
  rw [frameRun_field false 1 (by decide)]
  change sd a ++ (sd b ++ (sd c ++ (sd d ++ frameRun false 0 tail))) = _
  rw [frameRun_zero]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
  rfl

private theorem sumAfterFour_tuple (a b c d : Str) (x y : ℕ) :
    sumAfterFour ((BeyondDS.tup [a, b, c, d] ++ encNat x) ++ encNat y) = encNat (x + y) := by
  unfold sumAfterFour
  simp only [BeyondDS.tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [frameRun_field true 4 (by decide)]
  change frameRun true 3 _ = _
  rw [frameRun_field true 3 (by decide)]
  change frameRun true 2 _ = _
  rw [frameRun_field true 2 (by decide)]
  change frameRun true 1 _ = _
  rw [frameRun_field true 1 (by decide)]
  change frameRun true 0 (encNat x ++ encNat y) = _
  rw [frameRun_zero]
  simp [encNat, List.filter_append]

private theorem frame_polyTime (sumMode : Bool) (remaining : Fin 5) :
    PolyTimeComputable (frameRun sumMode remaining) :=
  SubsequentialTransducer.tm2_polytime (frameStep sumMode) (frameFinish sumMode) (remaining, none)

private def materializeOutput {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) f (id : Str → Str)) :
    TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) f where
  toTM2ComputableAux := M.toTM2ComputableAux
  time := M.time
  outputsFun := M.outputsFun

/-- Two unary-output machines on the same four-field tuple can compute their summed output
in polynomial time. Preserve the tuple while running the first machine, recover it for the
second machine, then retain the tally bits of both outputs and write one final delimiter. -/
theorem _root_.solution {ι : Type} (a b c d : ι → Str) (f g : ι → ℕ)
    (h₁ : PolyTimeOn (fun i => BeyondDS.tup [a i, b i, c i, d i]) (fun i => encNat (f i)))
    (h₂ : PolyTimeOn (fun i => BeyondDS.tup [a i, b i, c i, d i]) (fun i => encNat (g i))) :
    PolyTimeOn (fun i => BeyondDS.tup [a i, b i, c i, d i]) (fun i => encNat (f i + g i)) := by
  obtain ⟨m₁, ⟨M₁⟩, e₁⟩ := h₁
  obtain ⟨m₂, ⟨M₂⟩, e₂⟩ := h₂
  obtain ⟨T₁⟩ := M₁.tee
  obtain ⟨Pr⟩ := frame_polyTime false 4
  obtain ⟨S⟩ := Pr.comp_of_polytime M₂
  obtain ⟨T₂⟩ := S.tee
  obtain ⟨Staged⟩ := (materializeOutput T₁).comp_of_polytime (materializeOutput T₂)
  obtain ⟨Finisher⟩ := frame_polyTime true 4
  obtain ⟨Final⟩ := Staged.comp_of_polytime Finisher
  refine ⟨_, ⟨Final⟩, ?_⟩
  intro i
  let w := BeyondDS.tup [a i, b i, c i, d i]
  change sumAfterFour ((w ++ m₁ w) ++ m₂ (prefixFour (w ++ m₁ w))) = encNat (f i + g i)
  rw [e₁ i]
  have hp : prefixFour (w ++ encNat (f i)) = w := prefixFour_tuple _ _ _ _ _
  rw [hp, e₂ i]
  exact sumAfterFour_tuple _ _ _ _ _ _

#print axioms solution

end PPSLattice
