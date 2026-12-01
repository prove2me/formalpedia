-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.value_eq_sink_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:24:17.759626+00:00
-- url     : https://prove2.me/submissions/40692a3d-9eb6-4447-ade9-ea077edb663f

module
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Theorems.hex_cc.hex_f5.Thm_LeanPool_DrossFractionalTriangleDecomposition_sum_Ghat
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) :
    F.value = ∑ e : Sym2 V, F.f (Ghat.edge e) Ghat.snk := by
  have hsrcsnk : F.f Ghat.src Ghat.snk = 0 := by
    have hle : F.f Ghat.src Ghat.snk ≤ 0 := F.capacitated Ghat.src Ghat.snk
    have hge : F.f Ghat.snk Ghat.src ≤ 0 := F.capacitated Ghat.snk Ghat.src
    have hsk := F.skew Ghat.src Ghat.snk
    linarith
  have hsnksnk : F.f Ghat.snk Ghat.snk = 0 := by
    have := F.skew Ghat.snk Ghat.snk
    linarith
  have htot : ∑ u : Ghat V, ∑ v : Ghat V, F.f u v = 0 := by
    have hSS : (∑ u : Ghat V, ∑ v : Ghat V, F.f u v) =
        - ∑ u : Ghat V, ∑ v : Ghat V, F.f u v := by
      calc ∑ u : Ghat V, ∑ v : Ghat V, F.f u v
          = ∑ u : Ghat V, ∑ v : Ghat V, - F.f v u :=
            Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => F.skew u v))
        _ = ∑ v : Ghat V, ∑ u : Ghat V, - F.f v u := Finset.sum_comm
        _ = - ∑ v : Ghat V, ∑ u : Ghat V, F.f v u := by
            simp only [Finset.sum_neg_distrib]
    linarith
  have hrows : ∑ u : Ghat V, ∑ v : Ghat V, F.f u v =
      (∑ v, F.f Ghat.src v) + (∑ v, F.f Ghat.snk v) +
        ∑ e : Sym2 V, ∑ v, F.f (Ghat.edge e) v :=
    sum_Ghat (fun u => ∑ v, F.f u v)
  have hedgesum0 : ∑ e : Sym2 V, ∑ v, F.f (Ghat.edge e) v = 0 :=
    Finset.sum_eq_zero (fun e _ =>
      F.conserved (Ghat.edge e) (by simp [drossNet]) (by simp [drossNet]))
  have hsnkrow : ∑ v, F.f Ghat.snk v =
      - ∑ e : Sym2 V, F.f (Ghat.edge e) Ghat.snk := by
    rw [sum_Ghat (fun v => F.f Ghat.snk v)]
    have h1 : F.f Ghat.snk Ghat.src = - F.f Ghat.src Ghat.snk :=
      F.skew Ghat.snk Ghat.src
    rw [h1, hsrcsnk, hsnksnk, ← Finset.sum_neg_distrib]
    simp only [neg_zero, add_zero, zero_add]
    exact Finset.sum_congr rfl (fun e _ => F.skew Ghat.snk (Ghat.edge e))
  rw [hrows, hedgesum0, hsnkrow, add_zero] at htot
  have hval : F.value = ∑ v, F.f Ghat.src v := rfl
  rw [hval]
  linarith
end LeanPool.DrossFractionalTriangleDecomposition
