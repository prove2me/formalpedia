-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.value_eq_source_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:24:17.372355+00:00
-- url     : https://prove2.me/submissions/007a281b-8a43-4f38-9ffd-9aa8dd009fc7

module
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Theorems.hex_cc.hex_f5.Thm_LeanPool_DrossFractionalTriangleDecomposition_sum_Ghat

set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) :
    F.value = ∑ e : Sym2 V, F.f Ghat.src (Ghat.edge e) := by
  have h1 : F.f Ghat.src Ghat.src = 0 := by
    have := F.skew Ghat.src Ghat.src
    linarith
  have h2 : F.f Ghat.src Ghat.snk = 0 := by
    have hle : F.f Ghat.src Ghat.snk ≤ 0 := F.capacitated Ghat.src Ghat.snk
    have hge : F.f Ghat.snk Ghat.src ≤ 0 := F.capacitated Ghat.snk Ghat.src
    have hsk := F.skew Ghat.src Ghat.snk
    linarith
  change ∑ v, F.f Ghat.src v = _
  rw [sum_Ghat (fun v => F.f Ghat.src v), h1, h2]
  ring
end LeanPool.DrossFractionalTriangleDecomposition
