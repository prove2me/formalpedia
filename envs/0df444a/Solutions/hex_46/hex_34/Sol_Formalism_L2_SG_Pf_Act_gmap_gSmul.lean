-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Act.gmap_gSmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:17:52.581733+00:00
-- url     : https://prove2.me/submissions/fc892ee3-654d-4743-82c4-35fb353dba7b

import Mathlib
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_71.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActFrame
import Definitions.hex_a2.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  (Λ : Submodule (𝓞 E) S.V) (g : ℕ)
namespace Formalism.L2.SG.Pf.Act
theorem _root_.solution {β : S.V ≃ₗ[E] S.V} (hβΛ : Formalism.HermitianLatticesTheory.gmap β Λ = Λ) {x : S.V}
    (hx : x ∈ Ideal.span {(g : 𝓞 E)} • Λ) : β x ∈ Ideal.span {(g : 𝓞 E)} • Λ := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha n hn
    rw [← algebraMap_smul E a n, map_smul, algebraMap_smul]
    refine Submodule.smul_mem_smul ha ?_
    rw [← hβΛ]
    exact Submodule.mem_map_of_mem hn
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
end Formalism.L2.SG.Pf.Act
