-- Prove2me | solution 1 for GlobalTheory.Mass.Hyperplane.coe_mem_locId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:36:33.599284+00:00
-- url     : https://prove2.me/submissions/0c9a20f5-cb33-46f9-8b84-d19da1563e2b

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_b9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarMemLocR
import Theorems.hex_a0.hex_0c.Thm_GlobalTheory_Mass_Hyperplane_mem_hcompl
import Theorems.hex_29.hex_94.Thm_GlobalTheory_Mass_Hyperplane_mem_locId
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Hyperplane
variable {K : Type} [Field K] [StarRing K]
namespace GlobalTheory.Mass.Hyperplane
theorem _root_.solution {P : Ideal (𝓞 K)} (hP : P.IsPrime) {r : 𝓞 K} : algebraMap _ K r ∈ locId P ↔ r ∈ P := by
  rw [mem_locId]
  constructor
  · rintro ⟨s, hs, q, hq, e⟩
    rw [← map_mul] at e
    rw [RingOfIntegers.coe_injective e] at hq
    exact (hP.mem_or_mem hq).resolve_left ((mem_hcompl hP s).1 hs).1
  · exact fun hr => ⟨1, Submonoid.one_mem _, r, hr, by simp⟩
end GlobalTheory.Mass.Hyperplane
