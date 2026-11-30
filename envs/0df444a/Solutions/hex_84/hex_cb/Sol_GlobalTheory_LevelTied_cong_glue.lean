-- Prove2me | solution 1 for GlobalTheory.LevelTied.cong_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:19:21.834583+00:00
-- url     : https://prove2.me/submissions/1cbff8af-1bb5-4e3d-8454-b211af268755

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalvesFreeAndAdjoint
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsClassicalLevelDataCoverSelfDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.LevelTied
open GlobalTheory.SW.Lev GlobalTheory.HalfPairing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
namespace GlobalTheory.LevelTied
theorem _root_.solution {𝔞 𝔟 : Ideal (𝓞 E)} (h : IsCoprime 𝔞 𝔟) {u v : Fin r → E} (H : Cong X 𝔞 u v)
    (H' : Cong X 𝔟 u v) : Cong X (𝔞 * 𝔟) u v := by
  obtain ⟨s, hs, H⟩ := H
  obtain ⟨t, ht, H'⟩ := H'
  obtain ⟨m, hm, m', hm', e⟩ := Ideal.isCoprime_iff_exists.1 h
  obtain ⟨a, x, hx, e1⟩ := cop_iff.1 hs
  obtain ⟨b, y, hy, e2⟩ := cop_iff.1 ht
  refine ⟨m' * s + m * t, IsCoprime.mul_right (cop_iff.2 ⟨a, x + a * m * (s - t), ?_, ?_⟩)
    (cop_iff.2 ⟨b, y + b * m' * (t - s), ?_, ?_⟩), ?_⟩
  · exact add_mem hx (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hm))
  · linear_combination e1 + a * s * e
  · exact add_mem hy (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hm'))
  · linear_combination e2 + b * t * e
  · rw [add_smul, mul_smul m', mul_smul m]
    refine add_mem ?_ ?_
    · rw [mul_comm, Submodule.mul_smul]; exact Submodule.smul_mem_smul hm' H
    · rw [Submodule.mul_smul]; exact Submodule.smul_mem_smul hm H'
end GlobalTheory.LevelTied
