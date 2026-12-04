-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.hle_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:20:22.81321+00:00
-- url     : https://prove2.me/submissions/49cd7e91-b0ef-416a-868e-d062181f3758

import Definitions.hex_f7.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_GramInvIntV
import Definitions.hex_6e.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RestGramW
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_cb.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOneRec
import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Theorems.hex_83.hex_48.Thm_Formalism_L2_G_RelativeIndexFlags_lcInt_of_cls
import Theorems.hex_5c.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwG_Ld_coe
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
set_option maxHeartbeats 4000000
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (T : ∀ u : D.what₂.Word, Forms0 D u) (u : D.what₂.Word) (c : (D.mem u).C.cls 0) :
    ∀ x ∈ clsCrd D u 0 (Nat.zero_le _) c,
      x ∈ dualSet (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) (clsCrd D u 0 (Nat.zero_le _) c) := by
  intro x hx
  have h := lcInt_of_cls (T u).cls0 c hx
  rw [← SetLike.mem_coe, Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwG_Ld_coe] at h
  exact h
end Formalism.L2.G.RelativeIndexFlags
