-- Prove2me | solution 1 for Formalism.L2.Host.CharEx.aF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:37:22.460058+00:00
-- url     : https://prove2.me/submissions/2f1b219c-69a3-4872-8227-55c199a1ed40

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
variable {L : Type} [Field L] [NumberField L] (F : Type) [Field F] [NumberField F] [Algebra F L]
namespace Formalism.L2.Host.CharEx
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (k : Fˣ) : (aF F v k : Ideles L) ∈ unitF (L := L) F :=
  Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_union_left _ ⟨(v, k), rfl⟩))
end Formalism.L2.Host.CharEx
