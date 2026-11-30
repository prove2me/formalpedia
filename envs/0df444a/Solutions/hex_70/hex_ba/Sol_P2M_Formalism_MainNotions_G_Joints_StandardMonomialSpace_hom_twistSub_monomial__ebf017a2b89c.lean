-- Prove2me | solution 1 for P2M_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_twistSub_monomial__ebf017a2b89c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:00:31.310364+00:00
-- url     : https://prove2.me/submissions/39369f41-e134-4d6b-b13d-25a3c2b88baa

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_d4.hex_0b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_twistSub_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {R : Type} [CommRing R] {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)
    (m : ι × Fin n →₀ ℕ) (a : R) :
    twistSub LL S j (monomial m a) ∈ Pol (GLLaurent R n) n (fun i => multideg m i) := by
  by_cases ha : a = 0
  · rw [ha, monomial_zero, map_zero]; exact Submodule.zero_mem _
  · obtain ⟨d, h1, h2⟩ := hom_twistSub_monomial LL S j m a
    unfold Pol at h1
    rw [monomial_mem_restrictSupport] at h1
    rcases h1 with h1 | h1
    · have : (fun i => multideg m i) = d := funext h1
      rwa [this]
    · exact absurd h1 ha
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
