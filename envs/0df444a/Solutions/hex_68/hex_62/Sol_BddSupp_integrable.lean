-- Prove2me | solution 1 for BddSupp.integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:38:25.424741+00:00
-- url     : https://prove2.me/submissions/8edd6854-05db-4aec-94ad-a80faa7e0490

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}
namespace BddSupp
theorem _root_.solution (hf : BddSupp f M ρ) : Integrable f := by
  have h : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (closedBall 0 ρ) :=
    integrableOn_const (measure_closedBall_lt_top.ne)
  have h2 := (h.integrable_indicator measurableSet_closedBall).mul_bdd hf.meas
    (c := M) (Eventually.of_forall fun x => by simpa using hf.bdd x)
  convert h2 using 1
  have := hf.eq_indicator (s := closedBall 0 ρ) subset_rfl (fun _ => 1)
  simp only [one_mul] at this
  funext η; rw [← congrFun this η]
end BddSupp
