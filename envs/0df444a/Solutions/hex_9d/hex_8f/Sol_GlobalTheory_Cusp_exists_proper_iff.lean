-- Prove2me | solution 1 for GlobalTheory.Cusp.exists_proper_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:50:38.424202+00:00
-- url     : https://prove2.me/submissions/f99784bc-b994-4924-ac96-7ea948af56ea

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Theorems.hex_53.hex_dc.Thm_GlobalTheory_Cusp_IsoFlag_proper_single
import Theorems.hex_5d.hex_69.Thm_GlobalTheory_Cusp_wittIndex_pos_iff
import Theorems.hex_4c.hex_61.Thm_GlobalTheory_Cusp_IsoFlag_k_le_wittIndex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (V : HSpace E)
variable {V}
namespace GlobalTheory.Cusp
theorem _root_.solution : (∃ 𝔉 : IsoFlag V, 𝔉.Proper) ↔ 0 < wittIndex V :=
  ⟨fun ⟨𝔉, h⟩ => lt_of_lt_of_le h 𝔉.k_le_wittIndex,
    fun h => (wittIndex_pos_iff.1 h).elim fun _ hW => ⟨_, IsoFlag.proper_single hW⟩⟩
end GlobalTheory.Cusp
