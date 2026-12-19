-- Prove2me | solution 1 for UpperTheory.V.Cj.A.Idx.smul_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:42:20.9037+00:00
-- url     : https://prove2.me/submissions/58ff5163-a2c7-429a-9f54-9dc287a60d2d

import Definitions.hex_3d.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PairFactsAlt
import Definitions.hex_42.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_IntegralityGoodReduction
import Definitions.hex_99.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartitionSolutions_SplitFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Geo
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Cj UpperTheory.V.Cj.A
namespace UpperTheory.V.Cj.A
namespace Idx
theorem _root_.solution {Γ J : Type} [Group Γ] (γ : Γ) (i : Idx Γ J) : (γ • i).g = γ * i.g := rfl
end Idx
end UpperTheory.V.Cj.A
