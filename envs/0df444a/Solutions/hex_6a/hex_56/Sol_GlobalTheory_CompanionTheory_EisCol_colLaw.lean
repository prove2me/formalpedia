-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisCol.colLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:57:08.79164+00:00
-- url     : https://prove2.me/submissions/6c87147a-4ff0-41c7-8cf0-f5e63f86181d

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_d0.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemOHOfMemIntAd
import Theorems.hex_1f.hex_93.Thm_GlobalTheory_CompanionTheory_EisCol_col_mul
import Theorems.hex_19.hex_93.Thm_GlobalTheory_CompanionTheory_EisCol_col_continuous
import Theorems.hex_ee.hex_33.Thm_GlobalTheory_CompanionTheory_EisCol_col_one
import Theorems.hex_6f.hex_6c.Thm_GlobalTheory_CompanionTheory_EisCol_col_unitVec
import Theorems.hex_4c.hex_2d.Thm_GlobalTheory_CompanionTheory_EisCol_col_prim
import Theorems.hex_62.hex_19.Thm_GlobalTheory_CompanionTheory_EisCol_bdet_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCol
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EisCol
theorem _root_.solution : ColLaw := by
  intro k _ _ ι _ _ i₀
  exact ⟨fun κ hκ => ⟨col_unitVec hκ i₀, col_prim hκ i₀⟩, col_continuous i₀, col_one i₀,
    fun p hk hp => ⟨col_mul hp, bdet_split hk hp⟩⟩
end GlobalTheory.CompanionTheory.EisCol
