-- Prove2me | solution 1 for RamanujanNested.limitVal_functional_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:05:07.126143+00:00
-- url     : https://prove2.me/submissions/3974119f-ada7-4bae-8d87-b0264464220c

module
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
public import Theorems.hex_91.hex_1c.Thm_RamanujanNested_limitVal_tendsto
public import Theorems.hex_bc.hex_36.Thm_RamanujanNested_rollUp_succ

section
namespace RamanujanNested
open Filter Topology
section Basic
end Basic
private theorem step_identity (N : ℝ) (d : ℕ) :
    truncRadical (classicalCoeff N) (d + 1) =
      Real.sqrt (1 + (N - 1) * truncRadical (classicalCoeff (N + 1)) d) := by
  have hshift : (fun k => classicalCoeff N (k + 1)) = classicalCoeff (N + 1) := by
    funext k; unfold classicalCoeff; push_cast; ring
  have ha1 : classicalCoeff N 1 = N - 1 := by
    unfold classicalCoeff; push_cast; ring
  unfold truncRadical
  rw [rollUp_succ, ha1, hshift]
private theorem tendsto_succ_atTop : Tendsto (fun d : ℕ => d + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr (fun b => ⟨b, fun a ha => by omega⟩)
end RamanujanNested
end

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {N : ℝ} (hN : 2 ≤ N) :
    limitVal N = Real.sqrt (1 + (N - 1) * limitVal (N + 1)) := by
  have hN1 : 2 ≤ N + 1 := by linarith
  have hshift_tendsto :
      Tendsto (fun d => truncRadical (classicalCoeff N) (d + 1)) atTop (𝓝 (limitVal N)) :=
    (limitVal_tendsto hN).comp tendsto_succ_atTop
  have heq : (fun d => truncRadical (classicalCoeff N) (d + 1)) =
      (fun d => Real.sqrt (1 + (N - 1) * truncRadical (classicalCoeff (N + 1)) d)) := by
    funext d; exact step_identity N d
  rw [heq] at hshift_tendsto
  have hcont : Continuous (fun x : ℝ => Real.sqrt (1 + (N - 1) * x)) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hL4 : Tendsto (fun d => Real.sqrt (1 + (N - 1) * truncRadical (classicalCoeff (N + 1)) d))
      atTop (𝓝 (Real.sqrt (1 + (N - 1) * limitVal (N + 1)))) :=
    (hcont.tendsto (limitVal (N + 1))).comp (limitVal_tendsto hN1)
  exact tendsto_nhds_unique hshift_tendsto hL4
end RamanujanNested
