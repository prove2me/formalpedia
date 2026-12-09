-- Prove2me | solution 1 for GlobalTheory.ProjDrop.deg_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:41:40.828944+00:00
-- url     : https://prove2.me/submissions/2a520ecf-0e00-4801-880a-250d06203c2f

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_95.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimensionOfDominantFlatCover
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_12.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoEmbeddingsOfTranscendental
import Theorems.hex_44.hex_3d.Thm_GlobalTheory_IsSymplecticBasis_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.CovTop
open GlobalTheory GlobalTheory.ProjDrop
namespace GlobalTheory.ProjDrop
theorem _root_.solution {A B : Type} [Field A] [Field B] (f : A ≃+* B) : deg (f : A →+* B) = 1 := by
  letI := (f : A →+* B).toAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr f.bijective
end GlobalTheory.ProjDrop
