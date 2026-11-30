-- Prove2me | solution 1 for GlobalTheory.Dict.MarkMove.comp_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:37:29.382173+00:00
-- url     : https://prove2.me/submissions/faf4a618-dddb-4f79-be05-1b061b78c5d9

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_b5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsQuotEquiv
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_1f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CmHostUnitAddConjEqOne
import Theorems.hex_48.hex_54.Thm_GlobalTheory_Dict_MarkMove_cSep_spec
import Theorems.hex_35.hex_c7.Thm_GlobalTheory_Dict_MarkMove_level_mem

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
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.MarkMove
open GlobalTheory.DatumInverseCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {r g n : ℕ}
namespace GlobalTheory.Dict.MarkMove
theorem _root_.solution {l l₂ : Geo.Tor.Level H} (hd : l.Dvd l₂) {L : Lt E r} {mk mk₂ mk₃ : Dw.La →ₗ[𝓞 E] (Fin r → E)}
    (h : IsMark l L mk) (o₂ : MarkOver l l₂ L mk mk₂) (o₃ : MarkOver l l₂ L mk mk₃) {f : Dw.La →ₗ[𝓞 E] Dw.La}
    (h2 : ∀ a ∈ (Mfr l₂ • ⊤ : Submodule (𝓞 E) Dw.La), ∃ u ∈ L, mk₂ a = mk₃ (f a) + l₂.M • u) (a : Dw.La) :
    f a - a ∈ (l.Mb • ⊤ : Submodule (𝓞 E) Dw.La) := by
  obtain ⟨⟨k, hk⟩, hb, -⟩ := hd
  have hc : ∀ a : Dw.La, cSep l₂ • a ∈ (Mfr l₂ • ⊤ : Submodule (𝓞 E) Dw.La) := fun a =>
    Submodule.smul_mem_smul (cSep_spec l₂).1 trivial
  obtain ⟨u, hu, e⟩ := h2 _ (hc a)
  obtain ⟨u₂, hu₂, e₂⟩ := o₂ _ (hc a)
  obtain ⟨u₃, hu₃, e₃⟩ := o₃ _ (hc (f a))
  rw [map_smul f, e₂, e₃, hk, mul_smul] at e
  obtain ⟨b, hb'⟩ := h.inj (cSep l₂ • (f a - a))
    (Submodule.smul_mem_smul (Ideal.map_mono hb (cSep_spec l₂).1) trivial)
    ⟨u₂ - u₃ - k • u, sub_mem (sub_mem hu₂ hu₃) (nsmul_mem hu k), by
      rw [smul_sub, map_sub, smul_sub, smul_sub, eq_sub_of_add_eq e]; abel⟩
  have : f a - a = l.M • b - (cSep l₂ - 1) • (f a - a) := by
    rw [← hb', sub_smul, one_smul, sub_sub_cancel]
  rw [this, ← Nat.cast_smul_eq_nsmul (𝓞 E)]
  exact sub_mem (Submodule.smul_mem_smul (level_mem l).1 trivial)
    (Submodule.smul_mem_smul (hb (cSep_spec l₂).2) trivial)
end GlobalTheory.Dict.MarkMove
