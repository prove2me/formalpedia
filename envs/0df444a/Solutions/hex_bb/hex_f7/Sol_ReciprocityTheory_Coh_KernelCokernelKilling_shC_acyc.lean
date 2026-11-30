-- Prove2me | solution 1 for ReciprocityTheory.Coh.KernelCokernelKilling.shC_acyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T15:00:38.722457+00:00
-- url     : https://prove2.me/submissions/1ded802d-223b-4185-a7e6-834490d1786f

import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
import Definitions.hex_3b.hex_e4.Def_ReciprocityTheory_GroupCohomology_ConnNatHolds
import Definitions.hex_00.hex_06.Def_ReciprocityTheory_GroupCohomology_PairHomFCoeOfId
import Definitions.hex_fa.hex_a0.Def_ReciprocityTheory_GroupCohomology_Shapiro
import Definitions.hex_dc.hex_12.Def_ReciprocityTheory_GroupCohomology_ShiftA
import Theorems.hex_76.hex_6c.Thm_ReciprocityTheory_Coh_KernelCokernelKilling_triv_H_sub
import Theorems.hex_85.hex_93.Thm_ReciprocityTheory_Coh_coindEv_isCoind
import Theorems.hex_63.hex_71.Thm_ReciprocityTheory_Coh_shapiro_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open ReciprocityTheory.Gal Cx Function
noncomputable section
universe u
open ReciprocityTheory.Coh.KernelCokernelKilling
variable {R : Type u} [CommRing R] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (M : TRep R G) [DiscreteTopology M.V]
namespace ReciprocityTheory.Coh.KernelCokernelKilling
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) : Subsingleton ((shC M).H k) := by
  have hq := shapiro_holds R G (⊥ : Subgroup G) (M.resSub ⊥) (shC M) (coindEv _ _)
    (coindEv_isCoind _ _) ⟨fun _ => 1, continuous_const, fun x g => Subsingleton.elim _ _⟩
  have := triv_H_sub (M.resSub (⊥ : Subgroup G)) k hk
  exact (hq k).1.subsingleton
end ReciprocityTheory.Coh.KernelCokernelKilling
