-- Prove2me | solution 1 for Formalism.L2.Host.CharEx.infDiag_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:12:47.122945+00:00
-- url     : https://prove2.me/submissions/c14f972f-5e1e-4530-a5e2-09f0f6396425

import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a8.hex_f3.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExHost

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.L2.Host.CharEx
variable {L : Type} [Field L] [NumberField L]
namespace Formalism.L2.Host.CharEx
theorem _root_.solution (k : Lˣ) : infDiag k ∈ unitIdeles L := by
  unfold infDiag
  rw [MonoidHom.finset_prod_apply]
  refine Subgroup.prod_mem _ fun w _ => ?_
  show ∀ v : HeightOneSpectrum (𝓞 L),
    Valued.v (((infIdele L w (atInf w k) : Ideles L) : AdeleRing (𝓞 L) L).2 v) = 1
  intro v
  have h1 : ((infIdele L w (atInf w k) : Ideles L) : AdeleRing (𝓞 L) L).2 = 1 := rfl
  rw [h1]
  show Valued.v (1 : v.adicCompletion L) = 1
  exact map_one _
end Formalism.L2.Host.CharEx
