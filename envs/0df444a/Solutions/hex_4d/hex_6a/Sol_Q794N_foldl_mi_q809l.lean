-- Prove2me | solution 1 for Q794N.foldl_mi_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:51.323438+00:00
-- url     : https://prove2.me/submissions/65acf5e9-1fb3-4f09-972d-60af45121bd6

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q783.ChNohwBase
/-!
# q783 `ChaCha20_ctr32_nohw`: instruction steps in the `Vw`/`mk` style
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only instructions as data -/

theorem op_sp_m : ∀ (op : Op) (W : Vw), (op.f W).sp = W.sp ∧ (op.f W).m = W.m := by
  intro op W; cases op <;> exact ⟨rfl, rfl⟩

/-! ## Memory instructions -/

/-! ## Other register and control instructions -/

end Q783.ChN
end

section
-- module Solutions.Q809L.Q794N.MixOp
/-!
# q794n: straight-line blocks of register-only scalar instructions (`Op`) and vector instructions
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem op_v : ∀ (op : Op) (W : Vw), (op.f W).v = W.v ∧ (op.f W).ps = W.ps := by
  intro op W; cases op <;> exact ⟨rfl, rfl⟩

theorem foldl_op_r (l : List Op) (V W : Vw) (hr : V.r = W.r) (hs : V.sp = W.sp) :
    (l.foldl (fun V op => op.f V) V).r = (l.foldl (fun V op => op.f V) W).r := by
  induction l generalizing V W with
  | nil => exact hr
  | cons o l ih =>
    simp only [List.foldl_cons]
    refine ih _ _ ?_ (by rw [(op_sp_m o V).1, (op_sp_m o W).1, hs])
    cases o <;> simp only [Op.f, setR, hr, hs]

/-- The view after a block: the scalar ops on the registers, the vector ops on the vector
registers. -/
theorem foldl_mi_q809l_oai (l : List MI) (V : Vw) :
    l.foldl (fun V x => x.f V) V = ⟨((MI.sops l).foldl (fun V op => op.f V) V).r, V.sp, V.ps, V.m,
      vrun (MI.vops l) V.v⟩ := by
  induction l generalizing V with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases x with
    | s o =>
      simp only [MI.sops, MI.vops, MI.f, List.foldl_cons, (op_v o V).1, (op_sp_m o V).1,
        (op_sp_m o V).2, (op_v o V).2]
    | v i =>
      simp only [MI.sops, MI.vops, MI.f]
      split
      · rename_i o ho
        simp only [ho]
        rw [foldl_op_r (MI.sops l) ⟨V.r, V.sp, V.ps, V.m, o.f V.v⟩ V rfl rfl]
        rfl
      · rename_i ho; simp only [ho]

end Q794N
end

theorem solution : type_of% @Q794N.foldl_mi_q809l_oai := @Q794N.foldl_mi_q809l_oai
