-- Prove2me | solution 1 for DynApproxIdx.Main.fixed_scale_anchor_ram
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:53:43.539759+00:00
-- url     : https://prove2.me/submissions/a78b6bff-b929-4417-ab67-1052d9b182a3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_b5.hex_5d.Def_DynApproxIdx_Main_AnchorRAM
import Definitions.hex_f1.hex_5a.Def_DynApproxIdx_Main_NativeFixedScaleHandlers
import Theorems.hex_cc.hex_9c.Thm_DynApproxIdx_Main_fixed_scale_native_edit_and_query_handlers
import Theorems.hex_48.hex_c3.Thm_DynApproxIdx_Main_native_restricted_index_from_operation_invariant
import Theorems.hex_2c.hex_a0.Thm_DynApproxIdx_Main_restricted_index_supplies_anchor_ram
import Theorems.hex_d2.hex_f9.Thm_DynApproxIdx_Main_native_assemble_fixed_scale_coin_invariant
import Theorems.hex_31.hex_37.Thm_DynApproxIdx_Main_native_preserve_fixed_scale_direct_query_invariant
import Theorems.hex_f9.hex_43.Thm_DynApproxIdx_Main_native_initialize_fixed_scale_operation_invariant

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleController (initProgram)
open DynApproxIdx.Main.FixedScaleDispatch (machine startPc endPc)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Invariant)
open DynApproxIdx.Main.NativeRestrictedTrace (Trace)
open DynApproxIdx.Main.NativeAssembleCoinFixedScale (Conditions)
set_option maxHeartbeats 2600000

private theorem cellsMono {n : ℕ∞} {a b : ℝ} (le : a ≤ b) (ok : LeReal n a) : LeReal n b := by
  obtain ⟨i,rfl,cap⟩:=ok
  exact ⟨i,rfl,cap.trans le⟩

private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

private theorem atRead (b p : ℕ) (u q : ℕ→Program) :
    (machine b p u q)[startPc b p]?=some (.read 0) := by
  let e:=startPc b p
  let a:=endPc e
  let h:=a+(u a).length
  let F:=(initProgram b p).emit.code 0
  let G:=FixedScaleDispatch.routine e a h
  let rest:=G++(u a++q h)
  have fsize : F.length=e := blen _ _
  have shape : machine b p u q=F++rest := by simp only [machine,F,rest,G,h,a,e,List.append_assoc]
  have at_ : At (machine b p u q) e G := by
    intro j small;rw [shape,←fsize,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact List.getElem?_append_left small
  exact (at_ 0 (by unfold G FixedScaleDispatch.routine;rw [List.length_append];simp)).trans (by rfl)

private theorem assemble : NativeFixedScaleHandlers.UniformSupport →
    ∃ c : ℝ,1<c ∧ ∃ e : ℕ,∀ b : ℝ,0<b →
      ∃ (R : Program) (K : ℝ) (d : ℕ),NativeRestrictedTrace.MachineContract c e b R K d := by
  intro supported
  obtain ⟨c,large,e,build⟩:=supported
  refine ⟨c,large,e,?_⟩
  intro b positive
  obtain ⟨levels,power,programs⟩:=build b positive
  obtain ⟨d₀,C₀,cInitPos,boot⟩:=native_initialize_fixed_scale_operation_invariant levels power
  obtain ⟨updates,queries,K,d,Laws⟩:=programs d₀ C₀ cInitPos
  let R:=machine levels power updates queries
  let entry:=startPc levels power
  let upd:=endPc entry
  let hard:=upd+(updates upd).length
  refine ⟨R,K,d,native_assemble_fixed_scale_coin_invariant c e b levels power updates queries K d ?_⟩
  obtain ⟨kPositive,bootD,minWidth,bootC,laws⟩:=Laws
  refine ⟨kPositive,minWidth,atRead levels power updates queries,?_⟩
  intro k hk s σ allowed w width
  let L:=Real.logb 2 s
  let F:=c^k*L^k/(Nat.factorial k : ℝ)
  let space:=K*s*F*L^e
  obtain ⟨initSpace,scalarFit,lookupFit,good,image,risk,stable,empty,operations⟩:=laws k hk s σ allowed w width
  let I:=fun η=>Invariant (image η) σ k entry
  refine ⟨good,I,risk,?_,?_⟩
  · intro η
    have kLe : k ≤ s := (Nat.lt_two_pow_self (n:=k)).le.trans allowed.2.1
    have sLe : 2 ≤ s := (Nat.pow_le_pow_right (by decide : 0 < 2) hk : 2^1 ≤ 2^k).trans allowed.2.1
    have smallLog : Nat.clog 2 (s+3) ≤ Nat.clog 2 (s+maxLen k σ+maxWord σ+3) :=
      Nat.clog_mono_right 2 (by omega)
    have initWidth := (Nat.mul_le_mul bootD smallLog).trans width
    obtain ⟨n,z,cost,trace,goodImage⟩:=boot s k w updates queries σ (image η) η sLe kLe initWidth (empty η)
    refine ⟨n,z,⟨trace.completion,trace.time,fun j hj=>cellsMono initSpace (trace.space j hj)⟩,goodImage,?_⟩
    exact fun _=>(by exact_mod_cast cost : (n : ℝ) ≤ (C₀:ℝ)*s).trans
      (mul_le_mul_of_nonneg_right bootC (by positivity))
  · intro η i o v present established
    have casesReady:=operations η i o v present established
    refine ⟨established.1,established.2.2.1,casesReady.dispatchRoom,casesReady.edit,casesReady.query,?_⟩
    intro κ pat count eq direct u h
    subst o
    obtain ⟨next,bound⟩:=native_preserve_fixed_scale_direct_query_invariant w (image η) σ k entry upd hard i κ pat count
      space F (K*L^e) v u (stable η) present direct established h scalarFit lookupFit
    exact ⟨next,fun _=>bound.trans_eq (by ring)⟩

theorem solution : ∃ c : ℝ, 1 < c ∧ ∃ e : ℕ, ∀ b : ℝ, 0 < b →
      ∃ (R : DynBrooks.Program) (K : ℝ) (d : ℕ), FixedScaleAnchorRAM c e b R K d := by
  obtain ⟨c,large,e,build⟩:=assemble fixed_scale_native_edit_and_query_handlers
  refine ⟨c,large,e+2,?_⟩
  intro b positive
  obtain ⟨R,K,d,trace⟩:=build b positive
  have indexed := native_restricted_index_from_operation_invariant c e b R K d trace
  exact ⟨R,23*K,d,restricted_index_supplies_anchor_ram c e b R K d large indexed⟩
