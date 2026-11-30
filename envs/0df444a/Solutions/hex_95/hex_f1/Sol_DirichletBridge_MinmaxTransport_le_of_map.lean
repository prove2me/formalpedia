-- Prove2me | solution 1 for DirichletBridge.MinmaxTransport.le_of_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:30:44.49563+00:00
-- url     : https://prove2.me/submissions/fdf68a60-ce9b-4ed2-a953-747747faeee6

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
open DirichletBridge DirichletBridge.MinmaxTransport
variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
namespace DirichletBridge.MinmaxTransport
theorem _root_.solution {S : Submodule ℝ U} {T : Submodule ℝ W}
    {R : U → ENNReal} {Q : W → ENNReal} (P : U →ₗ[ℝ] W)
    (hPT : ∀ u ∈ S, P u ∈ T)
    (hinj : ∀ u ∈ S, P u = 0 → u = 0)
    (hR : ∀ u ∈ S, u ≠ 0 → Q (P u) ≤ R u) (j : ℕ) :
    minmax T Q j ≤ minmax S R j := by
  classical
  unfold minmax
  refine le_iInf fun V => le_iInf fun hV => le_iInf fun hj => ?_
  have hinjV : Function.Injective (P.domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hinj x (hV x.property) (by simpa using hx))
  let Z := LinearMap.range (P.domRestrict V)
  have hZdim : Module.finrank ℝ Z = j := by
    rw [LinearMap.finrank_range_of_inj hinjV, hj]
  have hZT : Z ≤ T := by
    rintro _ ⟨x, rfl⟩
    exact hPT x (hV x.property)
  apply (iInf_le_of_le Z (iInf_le_of_le hZT (iInf_le_of_le hZdim le_rfl))).trans
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun hv0 => ?_
  obtain ⟨x, rfl⟩ := hv
  have hx0 : (x : U) ≠ 0 := by
    rintro h
    apply hv0
    simp [h]
  exact (hR x (hV x.property) hx0).trans
    (le_iSup_of_le (x : U) (le_iSup_of_le x.property (le_iSup_of_le hx0 le_rfl)))
end DirichletBridge.MinmaxTransport
