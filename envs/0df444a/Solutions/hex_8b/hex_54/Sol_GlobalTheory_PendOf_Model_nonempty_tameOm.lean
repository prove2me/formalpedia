-- Prove2me | solution 1 for GlobalTheory.PendOf.Model.nonempty_tameOm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:18:22.197404+00:00
-- url     : https://prove2.me/submissions/0bc990a7-19e5-4b81-967d-c802b0d421cd

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LabelSettingTameGenerator
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a4.hex_60.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOpenSubgroup
import Theorems.hex_33.hex_6b.Thm_GlobalTheory_PendOf_Model_exists_genFam
import Theorems.hex_d2.hex_2a.Thm_GlobalTheory_PendOf_Model_exists_tameOm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.Model
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module GlobalTheory.WeilDeligne Formalism.CyclotomicNorms
variable (D : D7)
namespace GlobalTheory.PendOf.Model
theorem _root_.solution : Nonempty (TameOm D) := by
  obtain ⟨γ, hγ⟩ := exists_genFam D
  obtain ⟨Ω, -⟩ := exists_tameOm D γ hγ
  exact ⟨Ω⟩
end GlobalTheory.PendOf.Model
