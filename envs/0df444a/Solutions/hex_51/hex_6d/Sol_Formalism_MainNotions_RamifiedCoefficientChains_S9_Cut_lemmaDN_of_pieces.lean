-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut.lemmaDN_of_pieces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:02:01.355329+00:00
-- url     : https://prove2.me/submissions/ce504435-cd2a-4b69-8746-84f65b954518

import Mathlib
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_c2.hex_3d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkDcrisLSumZero
import Definitions.hex_06.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachQuotientCyclicDecomposition
import Theorems.hex_6f.hex_ea.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Cut_drData_of
import Theorems.hex_1a.hex_43.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_LD_lemmaDN_of
import Theorems.hex_be.hex_ee.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_LD_uniformizer_mem_delta_invariants


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut
theorem _root_.solution (hpu : ¬ IsUnit ((PD.p : ℕ) : O)) (h1 : DRFree W) (h2 : DRQEta W)
    (h3 : DRLat W (uniformizer_mem_delta_invariants W)) : LemmaDN W :=
  LD.lemmaDN_of W (uniformizer_mem_delta_invariants W) hpu (drData_of W (uniformizer_mem_delta_invariants W) h1 h2 h3)
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut
