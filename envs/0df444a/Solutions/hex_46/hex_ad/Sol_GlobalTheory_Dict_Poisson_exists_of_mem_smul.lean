-- Prove2me | solution 1 for GlobalTheory.Dict.Poisson.exists_of_mem_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:45:35.341644+00:00
-- url     : https://prove2.me/submissions/5d901874-9327-41a7-a9a2-f5bd6f3e459e

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_42.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FourierTranslatesVacuumRootsLevelPoints
import Theorems.hex_e8.hex_f5.Thm_GlobalTheory_Dict_Poisson_exists_of_mem_span_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Poisson
variable {O V : Type} [CommRing O] [AddCommGroup V] [Module O V] {P Q : Ideal O} {M : ℕ}
namespace GlobalTheory.Dict.Poisson
theorem _root_.solution (h : Q * P = Ideal.span {(M : O)}) {B : Submodule O V} {x : V}
    (hx : x ∈ P • B) {b : O} (hb : b ∈ Q) : ∃ u ∈ B, b • x = M • u := by
  have hm : b • x ∈ (Q * P) • B := by
    rw [Submodule.mul_smul]; exact Submodule.smul_mem_smul hb hx
  rw [h] at hm
  exact exists_of_mem_span_smul hm
end GlobalTheory.Dict.Poisson
