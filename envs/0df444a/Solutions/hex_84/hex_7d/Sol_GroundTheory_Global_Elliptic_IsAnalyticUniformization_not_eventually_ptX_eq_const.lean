-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.IsAnalyticUniformization.not_eventually_ptX_eq_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:30:08.473903+00:00
-- url     : https://prove2.me/submissions/a2113c54-ce4f-4334-8a23-c8b0f3222002

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
import Theorems.hex_a6.hex_dd.Thm_GroundTheory_Global_Elliptic_exists_eq_some_ptX_ptY
import Theorems.hex_ed.hex_12.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_analyticAt_ptX_ptY
import Theorems.hex_43.hex_11.Thm_GroundTheory_Global_Elliptic_eq_of_eventuallyEq_codiscrete
import Theorems.hex_67.hex_f7.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_ptY_eq_zero_of_two_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}
namespace GroundTheory.Global.Elliptic
namespace IsAnalyticUniformization
theorem _root_.solution
    (hg : IsAnalyticUniformization L.lattice g) (c : ℂ) :
    ¬ (fun z ↦ ptX (g z)) =ᶠ[codiscrete ℂ] fun _ ↦ c := by
  intro h
  have half : ∀ z, z ∉ L.lattice → 2 * z ∈ L.lattice → g z = g (L.ω₁ / 2) := by
    have key : ∀ z, z ∉ L.lattice → 2 * z ∈ L.lattice →
        ∃ hn, g z = .some c 0 hn := by
      intro z hz h2
      obtain ⟨hn, e⟩ := exists_eq_some_ptX_ptY (fun h0 ↦ hz ((hg.map_eq_zero_iff z).1 h0))
      have hx : ptX (g z) = c :=
        eq_of_eventuallyEq_codiscrete h (hg.analyticAt_ptX_ptY hz).1.continuousAt continuousAt_const
      have hy : ptY (g z) = 0 := hg.ptY_eq_zero_of_two_mul_mem hz h2
      rw [e]
      exact exists_point_some_eq hn hx.symm hy.symm |>.imp fun _ h ↦ h
    intro z hz h2
    obtain ⟨h₁, e₁⟩ := key z hz h2
    obtain ⟨h₂, e₂⟩ := key (L.ω₁ / 2) L.ω₁_div_two_notMem_lattice (by
      rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₁_mem_lattice)
    rw [e₁, e₂]
  have e := half (L.ω₂ / 2) L.ω₂_div_two_notMem_lattice (by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice)
  have hmem : L.ω₂ / 2 - L.ω₁ / 2 ∈ L.lattice := by
    rw [← hg.map_eq_zero_iff, map_sub, e, sub_self]
  have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := -1 / 2) (β := 1 / 2)).1 (by
    convert hmem using 1
    push_cast
    ring)
  norm_num at this
end IsAnalyticUniformization
end GroundTheory.Global.Elliptic
