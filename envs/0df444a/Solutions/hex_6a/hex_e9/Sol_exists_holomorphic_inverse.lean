-- Prove2me | solution 1 for exists_holomorphic_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:22:45.06915+00:00
-- url     : https://prove2.me/submissions/6863b6b2-25b5-4783-8bd6-5e166757a5e3

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ff.hex_7a.Thm_deriv_ne_zero_of_injOn
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex
theorem _root_.solution {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (hinj : InjOn f D) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (f '' D) ∧ MapsTo g (f '' D) D ∧
      (∀ z ∈ D, g (f z) = z) ∧ ∀ w ∈ f '' D, f (g w) = w := by
  classical
  set g := Function.invFunOn f D with hg
  have hgmem : ∀ w ∈ f '' D, g w ∈ D ∧ f (g w) = w := fun w hw => Function.invFunOn_pos hw
  have hgf : ∀ z ∈ D, g (f z) = z := fun z hz =>
    hinj (hgmem _ (mem_image_of_mem f hz)).1 hz (hgmem _ (mem_image_of_mem f hz)).2
  have hopen : IsOpen (f '' D) :=
    isOpen_image_of_injOn hD hDc hf hinj subset_rfl hD
  refine ⟨g, ?_, fun w hw => (hgmem w hw).1, hgf, fun w hw => (hgmem w hw).2⟩
  intro w hw
  have hwn : f '' D ∈ 𝓝 w := hopen.mem_nhds hw
  obtain ⟨hgw, hfgw⟩ := hgmem w hw
  have hcont : ContinuousAt g w := by
    rw [ContinuousAt, (nhds_basis_opens (g w)).tendsto_right_iff]
    rintro V ⟨hV, hVo⟩
    have hopen' : IsOpen (f '' (V ∩ D)) :=
      isOpen_image_of_injOn hD hDc hf hinj inter_subset_right (hVo.inter hD)
    have hmem : w ∈ f '' (V ∩ D) := ⟨g w, ⟨hV, hgw⟩, hfgw⟩
    filter_upwards [hopen'.mem_nhds hmem] with y hy
    obtain ⟨z, ⟨hzV, hzD⟩, rfl⟩ := hy
    rw [hgf z hzD]; exact hzV
  have hfder : HasDerivAt f (deriv f (g w)) (g w) :=
    (hf.differentiableAt (hD.mem_nhds hgw)).hasDerivAt
  have hne := deriv_ne_zero_of_injOn hD hf hinj hgw
  have hev : ∀ᶠ y in 𝓝 w, f (g y) = y := by
    filter_upwards [hwn] with y hy using (hgmem y hy).2
  exact (hfder.of_local_left_inverse hcont hne hev).differentiableAt.differentiableWithinAt
