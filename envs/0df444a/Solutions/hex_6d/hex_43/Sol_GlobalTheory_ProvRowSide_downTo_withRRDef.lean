-- Prove2me | solution 1 for GlobalTheory.ProvRowSide.downTo_withRRDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:33:11.555437+00:00
-- url     : https://prove2.me/submissions/a0785ac8-2632-4101-b36a-9b3c91c23a05

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField
open GlobalTheory GlobalTheory.ProvRowSide
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
namespace GlobalTheory.ProvRowSide
theorem _root_.solution (S : RowSide D EE) (μ : D.what₂.Tup) :
    ∀ j, (withRRDef S).downTo μ j = S.downTo μ j
  | 0 => rfl
  | j + 1 => by
    show ((withRRDef S).downTo μ j).comp (S.io μ j) = (S.downTo μ j).comp (S.io μ j)
    rw [solution S μ j]; rfl
end GlobalTheory.ProvRowSide
