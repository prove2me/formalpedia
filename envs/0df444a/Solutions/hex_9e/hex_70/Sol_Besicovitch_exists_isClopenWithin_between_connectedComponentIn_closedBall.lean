-- Prove2me | solution 1 for Besicovitch.exists_isClopenWithin_between_connectedComponentIn_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:58.440066+00:00
-- url     : https://prove2.me/submissions/ea3107ad-4769-4827-90b7-a197002aafe1

module
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
public import Theorems.hex_c2.hex_12.Thm_Besicovitch_exists_isClopen_between_connectedComponent

set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
namespace Besicovitch
theorem _root_.solution
    {X : Type*} [PseudoMetricSpace X] [T2Space X]
    {Q : Set X} (hQ : IsCompact Q)
    {z : X} (hzQ : z ∈ Q) {R rho : ℝ} (hR : 0 ≤ R) (hRrho : R < rho)
    (hcomponent : connectedComponentIn (Q ∩ Metric.closedBall z rho) z ⊆ Metric.ball z R) :
    ∃ H : Set X,
      connectedComponentIn (Q ∩ Metric.closedBall z rho) z ⊆ H ∧
        H ⊆ Q ∩ Metric.ball z R ∧ IsClopen ((↑) ⁻¹' H : Set Q) ∧ IsCompact H := by
  let K := Q ∩ Metric.closedBall z rho
  have hK : IsCompact K := hQ.inter_right Metric.isClosed_closedBall
  have hzK : z ∈ K :=
    ⟨hzQ, Metric.mem_closedBall_self (le_of_lt (hR.trans_lt hRrho))⟩
  let zK : K := ⟨z, hzK⟩
  let U : Set K := (↑) ⁻¹' Metric.ball z R
  have hU : IsOpen U := Metric.isOpen_ball.preimage continuous_subtype_val
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcomponent_subtype : connectedComponent zK ⊆ U := by
    intro x hx
    apply hcomponent
    rw [connectedComponentIn_eq_image hzK]
    exact ⟨x, hx, rfl⟩
  obtain ⟨H, hH_clopen, hcomponent_H, hH_U⟩ :=
    exists_isClopen_between_connectedComponent hU hcomponent_subtype
  let Hplane : Set X := Subtype.val '' H
  have hHplane_component : connectedComponentIn K z ⊆ Hplane := by
    rw [connectedComponentIn_eq_image hzK]
    exact image_mono hcomponent_H
  have hHplane_subset : Hplane ⊆ Q ∩ Metric.ball z R := by
    rintro x ⟨y, hyH, rfl⟩
    exact ⟨y.2.1, hH_U hyH⟩
  have hHplane_compact : IsCompact Hplane :=
    hH_clopen.isClosed.isCompact.image continuous_subtype_val
  refine ⟨Hplane, hHplane_component, hHplane_subset, ?_, hHplane_compact⟩
  constructor
  · exact hHplane_compact.isClosed.preimage continuous_subtype_val
  · rcases isOpen_induced_iff.mp hH_clopen.isOpen with ⟨O, hO, hpreimage⟩
    apply isOpen_induced_iff.mpr
    refine ⟨O ∩ Metric.ball z rho, hO.inter Metric.isOpen_ball, ?_⟩
    ext x
    constructor
    · rintro ⟨hxO, hxrho⟩
      let y : K := ⟨x, x.2, Metric.ball_subset_closedBall hxrho⟩
      have hyH : y ∈ H := by
        rw [← hpreimage]
        exact hxO
      exact ⟨y, hyH, rfl⟩
    · intro hx
      obtain ⟨y, hyH, hyx⟩ := hx
      have hyO : (y : X) ∈ O := by
        have : y ∈ Subtype.val ⁻¹' O := hpreimage.symm ▸ hyH
        exact this
      have hyR : (y : X) ∈ Metric.ball z R := hH_U hyH
      exact ⟨hyx ▸ hyO, Metric.ball_subset_ball hRrho.le (hyx ▸ hyR)⟩
end Besicovitch
