-- Prove2me | solution 2 for GlobalTheory.T.minimal_generators_local_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:53:44.536405+00:00
-- url     : https://prove2.me/submissions/531cbee0-d56e-45c7-9ed8-58c579142a07

import Mathlib
import Definitions.hex_c0.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalGeneratorsLocalIdeal
import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_f3.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrMulTrInv
import Definitions.hex_7d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalGeneratorsLocalIdealStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_46.hex_04.Thm_GlobalTheory_CompanionTheory_FewEq_exists_minimal_generators


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.FewEq
open GlobalTheory.AbLaw (rs)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R),
    ∃ (r : ℕ) (t : Fin r → R), Ideal.span (Set.range t) = I ∧
      ∀ x : Fin r → R, ∑ i, x i * t i ∈ IsLocalRing.maximalIdeal R * I → ∀ i, x i ∈ IsLocalRing.maximalIdeal R := by
  first | exact @GlobalTheory.CompanionTheory.FewEq.exists_minimal_generators | exact GlobalTheory.CompanionTheory.FewEq.exists_minimal_generators | (intros; apply GlobalTheory.CompanionTheory.FewEq.exists_minimal_generators <;> assumption)
end _root_.GlobalTheory.T
