-- Prove2me | solution 1 for GlobalTheory.CompPhase.compFun_of_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:55:47.810796+00:00
-- url     : https://prove2.me/submissions/6934b6d7-eb8b-42c7-94b1-63b0db09aa2a

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatiblePhaseExists
import Theorems.hex_b9.hex_5a.Thm_GlobalTheory_ParahoricCompact_isOpen_comap_lev
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5a.hex_a6.Thm_GlobalTheory_UnitarySplit_real_finite_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompPhase
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace GlobalTheory.CompPhase
theorem _root_.solution (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank) {u : GA D V → ℂ}
    (h1 : ∀ γ ∈ GQ V, ∀ h, u (γ * h) = u h) (h2 : ∀ g ∈ GinfC V, ∀ h, u (h * g) = u h)
    (h3 : ∀ k ∈ Lev.levG V β L, ∀ h, u (h * k) = u h) : CompFun V u := by
  refine ⟨h1, h2, _, GlobalTheory.ParahoricCompact.isOpen_comap_lev V β L, fun k hk g => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := (GlobalTheory.UnitarySplit.real_finite_split D V).1 k
  have e : Lev.finE V (a * b) = Lev.finE V b := by
    have : finHom V a = 1 := ha
    rw [map_mul, Lev.finE, MonoidHom.comp_apply, this, map_one, one_mul]
  rw [← mul_assoc, h3 b ⟨hb, (e ▸ hk : Lev.finE V b ∈ lev D.sp.cm V.gram β L)⟩, h2 a ha]
end GlobalTheory.CompPhase
