-- Prove2me | solution 1 for Formalism.L2.Pj.bar_or_piG_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:37:07.591994+00:00
-- url     : https://prove2.me/submissions/2e49ac9a-4334-4213-a31b-94c437ca24bf

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Theorems.hex_8f.hex_48.Thm_Formalism_L2_Pj_piG_mul_barE
import Theorems.hex_04.hex_db.Thm_Formalism_L2_Pj_barE_piG_mem
import Theorems.hex_64.hex_34.Thm_Formalism_L2_Pj_algebraMap_toOK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution (T : Core D) (h : LawsM T) (EX : ErrX D) (i : Fin 2) :
    barE D (EX.piG i) ∈ halfI T i ∨ EX.piG i ∈ halfI T i := by
  have hb := barE_piG_mem EX i
  have hp := EX.piG_K i
  have hinj : Function.Injective (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) := by
    intro x y hxy
    apply RingOfIntegers.ext
    apply Subtype.ext
    exact congrArg (fun z : 𝓞 D.host.E => (z : D.host.E)) hxy
  have key : algebraMap (𝓞 D.host.K) (𝓞 D.host.E) (toOK _ hb * toOK _ hp) =
      algebraMap (𝓞 D.host.K) (𝓞 D.host.E) ((D.host.g i : ℕ) : 𝓞 D.host.K) := by
    rw [map_mul, algebraMap_toOK, algebraMap_toOK, map_natCast, mul_comm, piG_mul_barE]
  have hmem : toOK _ hb * toOK _ hp ∈ (T.pb i).asIdeal := by
    rw [hinj key]; exact h.half.1 i
  rcases (T.pb i).isPrime.mem_or_mem hmem with h1 | h1
  · left
    have h3 := Ideal.mem_map_of_mem (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) h1
    rwa [algebraMap_toOK] at h3
  · right
    have h3 := Ideal.mem_map_of_mem (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) h1
    rwa [algebraMap_toOK] at h3
end Formalism.L2.Pj
