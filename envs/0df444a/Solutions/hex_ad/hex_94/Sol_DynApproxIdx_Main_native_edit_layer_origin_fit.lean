-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_layer_origin_fit
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T19:32:54.6564+00:00
-- url     : https://prove2.me/submissions/5b2549c2-1967-4f20-b467-9ee0ae48fc3b

import Definitions.hex_20.hex_19.Def_DynApproxIdx_Main_NativeEditLayerOriginFit

namespace DynApproxIdx.Main
open NativeEditLayerOriginFit NativeEditFringes

private theorem parseRuns_length_le (xs : List ParseSymbol) : (parseRuns xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [parseRuns]
  | cons x xs ih =>
      cases h : parseRuns xs with
      | nil => simp [parseRuns, h]
      | cons q rest =>
          rcases q with ⟨y, n⟩
          by_cases hxy : x = y
          · simp [parseRuns, h, hxy]
            have := ih
            simp [h] at this
            omega
          · simp [parseRuns, h, hxy]
            have := ih
            simp [h] at this
            omega

private theorem runLevel_length_le (xs : List ParseSymbol) : (FragmentPass.apply .runs xs).length ≤ xs.length := by
  simpa [FragmentPass.apply, runLevel] using parseRuns_length_le xs

private theorem halfLevel_length_le (L : Finset ParseSymbol) (xs : List ParseSymbol) :
    (halfLevel L xs).length ≤ xs.length := by
  induction xs using List.twoStepInduction with
  | nil => simp [halfLevel]
  | singleton x => simp [halfLevel]
  | cons_cons x y xs ih ih' =>
      by_cases h : x ∈ L ∧ y ∉ L
      · simp [halfLevel, h]
        have htail : (halfLevel L xs).length ≤ xs.length := ih
        omega
      · simp [halfLevel, h]
        have htail : (halfLevel L (y :: xs)).length ≤ (y :: xs).length := ih' y
        omega

private theorem apply_length_le (op : FragmentPass) (xs : List ParseSymbol) :
    (op.apply xs).length ≤ xs.length := by
  cases op with
  | runs => exact runLevel_length_le xs
  | half L => exact halfLevel_length_le L xs

theorem solution_impl : NativeEditLayerOriginFit.Spec := by
  intro op xs cut R hcut
  have happly := apply_length_le op (xs.take cut)
  unfold NativeEditFringes.origin MeasuredParseEndpoints.info
  have hparents : (MeasuredParseEndpoints.info op (xs.take cut)).parents ≤ (xs.take cut).length := by
    simpa [MeasuredParseEndpoints.info] using happly
  have horigin : (MeasuredParseEndpoints.info op (xs.take cut)).parents -
      (MeasuredParseEndpoints.descriptor op true (MeasuredParseEndpoints.info op (xs.take cut))).toList.length ≤
      (xs.take cut).length := (Nat.sub_le _ _).trans hparents
  exact horigin.trans_lt (lt_of_le_of_lt (List.length_take_le _ _) hcut)
end DynApproxIdx.Main

theorem solution : DynApproxIdx.Main.NativeEditLayerOriginFit.Spec := DynApproxIdx.Main.solution_impl
