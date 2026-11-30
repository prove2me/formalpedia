-- Prove2me | solution 1 for Gleason.IsFrameFunction.le_of_latitude_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:31.220734+00:00
-- url     : https://prove2.me/submissions/7b7cc7a7-9d1e-4779-b798-96e5f86ca3f7

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Theorems.hex_ae.hex_5a.Thm_Gleason_latitude_le_one
public import Theorems.hex_c8.hex_b9.Thm_Gleason_latitude_self
public import Theorems.hex_19.hex_63.Thm_Gleason_IsFrameFunction_descent_le
public import Theorems.hex_a0.hex_93.Thm_Gleason_IsQuadraticLike_zero
public import Theorems.hex_65.hex_92.Thm_Gleason_exists_descent_chain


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
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ f p) (hE : ∀ e ∈ equator p, f e = m)
    {s t : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ northern p) (ht : t ∈ northern p)
    (hl : latitude p s < latitude p t) : f s ≤ f t := by
  rcases eq_or_ne t p with rfl | htp
  · exact hM s hs.1
  have hsp : s ≠ p := by
    rintro rfl
    have := latitude_le_one hp ht.1
    rw [latitude_self hp] at hl
    linarith
  obtain ⟨n, c, -, hc⟩ := exists_descent_chain hp ht htp hs hsp hl
  have key : ∀ i, i ≤ n → f (c i) ≤ f (c 0) := by
    intro i
    induction i with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      exact (hf.descent_le hp hM hE (hc.mem k (by omega)).1 (hc.mem k (by omega)).2
        (hc.step k (by omega))).trans (ih (by omega))
  have := key n le_rfl
  rwa [hc.head, hc.last] at this
end Gleason.IsFrameFunction
