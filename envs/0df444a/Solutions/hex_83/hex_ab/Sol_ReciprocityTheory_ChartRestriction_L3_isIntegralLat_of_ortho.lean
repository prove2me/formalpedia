-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L3.isIntegralLat_of_ortho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T13:41:42.166682+00:00
-- url     : https://prove2.me/submissions/399b6780-082a-4b7b-ab73-221316e1695b

import Definitions.hex_83.hex_2e.Def_Formalism_PeriodIntegrals_HermitianGenusExtension_SemilocalHermitianLattices_MassSt
import Definitions.hex_df.hex_21.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassBasic
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_c5.hex_0e.Def_Formalism_PeriodIntegrals_HermitianGenusExtension_SemilocalHermitianLattices_FiniteDimensionalOfOrtho
import Theorems.hex_b4.hex_bd.Thm_ReciprocityTheory_ChartRestriction_L3_StandardSymmetricSums_form_sum
import Theorems.hex_29.hex_2f.Thm_ReciprocityTheory_ChartRestriction_L3_StandardSymmetricSums_star_int
import Theorems.hex_55.hex_b5.Thm_ReciprocityTheory_ChartRestriction_L3_StandardSymmetricSums_mem_lat_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L3
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
open StandardSymmetricSums
namespace ReciprocityTheory.ChartRestriction.L3
theorem _root_.solution {h : V →ₗ⋆[K] V →ₗ[K] K} {L : Submodule (𝓞 K) V} {n : ℕ}
    (hL : Formalism.HermitianLatticesTheory.IsOrthoLattice h L n) : Formalism.HermitianLatticesTheory.IsIntegralLat h L := by
  obtain ⟨e, hli, hsp, rfl, he⟩ := hL
  intro x hx y hy
  obtain ⟨c, rfl⟩ := (mem_lat_iff x).1 hx
  obtain ⟨d, rfl⟩ := (mem_lat_iff y).1 hy
  rw [form_sum he]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨t, ht⟩ := star_int (c i)
  rw [← ht, ← map_mul]
  exact Submodule.mem_one.2 ⟨_, rfl⟩
end ReciprocityTheory.ChartRestriction.L3
