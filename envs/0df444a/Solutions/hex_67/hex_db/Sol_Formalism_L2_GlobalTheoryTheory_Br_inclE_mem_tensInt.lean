-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.inclE_mem_tensInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:40:22.691891+00:00
-- url     : https://prove2.me/submissions/ccbd48f0-c1ff-475b-bba6-3f83120846fa

import Definitions.hex_ab.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LatSOfMem
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_de.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_InclEMemTensInt
import Theorems.hex_2f.hex_b9.Thm_Formalism_L2_GlobalTheoryTheory_Br_tensInt_tmul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R] (S₂ : Subring R)
variable {R S₂}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (e : 𝓞 E) :
    inclE (F := F) R (algebraMap (𝓞 E) E e) ∈ tensInt (F := F) R (intOE E) S₂ :=
  tensInt_tmul_mem e S₂.one_mem
end Formalism.L2.GlobalTheoryTheory.Br
