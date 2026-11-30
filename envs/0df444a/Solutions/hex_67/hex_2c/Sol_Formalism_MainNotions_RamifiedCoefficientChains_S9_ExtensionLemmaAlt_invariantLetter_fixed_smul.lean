-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.invariantLetter_fixed_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:42:47.529903+00:00
-- url     : https://prove2.me/submissions/c3de75fd-0493-4502-be50-ee14dd23c44a

import Definitions.hex_fb.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_CocyclesToWachVectorsBoundOfExtTool
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_08.hex_4e.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantLetterPolynomialDerivation
import Theorems.hex_9d.hex_f7.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_smul_comm_letA_EE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
theorem _root_.solution {c : ZMod n} (e : W.EE) (he : ∀ δ ∈ W.DelF, W.γE δ e = e) {x : W.DD T}
    (h : Formalism.MainNotions.CrystallineLiftingInputs.DL W T c x) : Formalism.MainNotions.CrystallineLiftingInputs.DL W T c (e • x) := by
  refine ⟨?_, fun δ hδ => ?_⟩
  · rw [smul_comm_letA_EE, h.1]
  · rw [W.γD_smul, he δ hδ, h.2 δ hδ]
end Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
