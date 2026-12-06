-- Prove2me | solution 1 for GlobalTheory.UnitPerp.unitVectorPerpOver
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:37:12.171992+00:00
-- url     : https://prove2.me/submissions/48364473-b5fb-4a6c-b6cb-843512c627fb

import Mathlib
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnitVectorOrthogonal
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_3b.hex_59.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__LandherrStIffLandherr_9fec213082f17e18
import Definitions.hex_15.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasComplementOfBasis
import Theorems.hex_59.hex_19.Thm_GlobalTheory_UnitPerp_exists_isometry
import Theorems.hex_d2.hex_9f.Thm_GlobalTheory_UnitPerp_over_of_bases
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.BasicNotions.Examples₂
open NumberField
open scoped TensorProduct
open IsDedekindDomain
section Diag
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Diag
end Formalism.BasicNotions.Examples₂
end
end
section
noncomputable section
namespace Formalism.BasicNotions.Examples₂
open NumberField
open scoped TensorProduct
open IsDedekindDomain
section Diag
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Diag
end Formalism.BasicNotions.Examples₂
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.Examples₂ GlobalTheory.IndefiniteRowSideFullHecke.UnitVectorOrthogonal
open scoped Matrix
open GlobalTheory GlobalTheory.UnitPerp
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.LocalConjugacy
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
theorem solution (hc : Formalism.HermitianLatticesTheory.IsCMUnram E) : UnitVectorPerpOver E := by
  refine over_of_bases fun W M P Q hW => ?_
  obtain rfl := hW.1
  obtain ⟨e, he⟩ := exists_isometry hc W hW
  refine ⟨(Pi.basisFun E (Fin W.rank)).map e.symm, fun i j => ?_⟩
  rw [← he]
  simp only [Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  exact diagForm_single _ _ i j
