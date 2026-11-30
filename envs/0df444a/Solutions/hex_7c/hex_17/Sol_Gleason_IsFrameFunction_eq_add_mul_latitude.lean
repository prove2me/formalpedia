-- Prove2me | solution 1 for Gleason.IsFrameFunction.eq_add_mul_latitude
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:56.394727+00:00
-- url     : https://prove2.me/submissions/252a59ab-d0d4-49ab-b76c-aaac9a4a0ab1

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_dc.hex_ee.Thm_Gleason_IsFrameFunction_equator_le
public import Theorems.hex_01.hex_69.Thm_Gleason_IsFrameFunction_eq_latitude_of_normalised
public import Theorems.hex_35.hex_1d.Thm_Gleason_IsFrameFunction_const
public import Theorems.hex_42.hex_f7.Thm_Gleason_IsFrameFunction_smul
public import Theorems.hex_09.hex_cf.Thm_Gleason_IsFrameFunction_sub
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W m : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
namespace Gleason.IsFrameFunction
theorem _root_.solution (hf : IsFrameFunction ℝ f W) (hp : ‖p‖ = 1)
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ f p) (hE : ∀ e ∈ equator p, f e = m) :
    ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → f s = m + (f p - m) * latitude p s := by
  have hmin : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ f u :=
    fun u hu => hf.equator_le hp hM hE hu
  rcases eq_or_lt_of_le (hmin p hp) with hmp | hmp
  · intro s hs
    have h1 := hM s hs
    have h2 := hmin s hs
    rw [← hmp, sub_self, zero_mul, add_zero]
    linarith
  have hne : f p - m ≠ 0 := by linarith
  have hpos : 0 < f p - m := by linarith
  have hg : IsFrameFunction ℝ (fun u => (f p - m)⁻¹ * (f u - m)) ((f p - m)⁻¹ * (W - 3 * m)) := by
    have := (hf.sub (IsFrameFunction.const (𝕜 := ℝ) (n := 3) m)).smul (f p - m)⁻¹
    simpa using this
  have key := hg.eq_latitude_of_normalised hp (by simp [inv_mul_cancel₀ hne])
    (fun u hu => by
      rw [inv_mul_le_iff₀ hpos, mul_one]
      linarith [hM u hu])
    (fun e he => by simp [hE e he])
  intro s hs
  have h := key s hs
  rw [← h]
  field_simp
  ring
end Gleason.IsFrameFunction
