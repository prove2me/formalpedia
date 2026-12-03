-- Prove2me | solution 1 for Formalism.L2.Col.rlt_exists_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:21:33.050246+00:00
-- url     : https://prove2.me/submissions/6e109e0c-2198-49fd-b729-5e0c2ae54ceb

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_5e.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlobApprox
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Valued RestrictedProduct Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS oToS frGL intGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
local notation "𝒜" => E ⊗[F] Formalism.L2.Herm.Af F
namespace Formalism.L2.Col
theorem _root_.solution (S : Finset (Pl E)) : ∃ a : 𝓞 E, a ≠ 0 ∧ ∀ P ∈ S, a ∈ P.asIdeal := by
  classical
  choose f hf hf0 using fun P : Pl E => Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
  refine ⟨∏ P ∈ S, f P, Finset.prod_ne_zero_iff.2 fun P _ => hf0 P, fun P hP => ?_⟩
  exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem f hP) (hf P)
end Formalism.L2.Col
