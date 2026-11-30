-- Prove2me | solution 1 for riemann_mapping_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:01.57269+00:00
-- url     : https://prove2.me/submissions/30c8e0f3-6cab-436c-8bdb-00cf8418ec23

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_5e.hex_68.Thm_exists_extremal
public import Theorems.hex_c3.hex_29.Thm_surjOn_of_extremal
public import Theorems.hex_05.hex_0b.Thm_exists_inverse

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω) [SimplyConnectedSpace Ω]
    (hne : Ω ≠ univ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ InjOn G (ball 0 1) ∧
      G '' ball 0 1 = Ω := by
  have hUc : IsPreconnected Ω := isPreconnected_iff_preconnectedSpace.2 inferInstance
  obtain ⟨⟨z₀, hz₀⟩⟩ : Nonempty Ω := inferInstance
  obtain ⟨f, hf, hmax⟩ := exists_extremal hopen hne hz₀
  exact exists_inverse hopen hUc hf.1 hf.2.1 hf.2.2.1 (surjOn_of_extremal hopen hz₀ hf hmax)
