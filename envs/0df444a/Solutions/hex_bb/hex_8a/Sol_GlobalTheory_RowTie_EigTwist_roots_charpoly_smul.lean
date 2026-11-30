-- Prove2me | solution 1 for GlobalTheory.RowTie.EigTwist.roots_charpoly_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:42:58.647202+00:00
-- url     : https://prove2.me/submissions/f5dc41a7-259b-411f-a02c-d929bd080b62

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Theorems.hex_03.hex_8d.Thm_GlobalTheory_RowTie_EigTwist_roots_charpoly_smul_matrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne
open scoped TensorProduct
open GlobalTheory GlobalTheory.RowTie GlobalTheory.RowTie.EigTwist
namespace GlobalTheory.RowTie.EigTwist
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (u : ℂ) : (u • f).charpoly.roots = f.charpoly.roots.map (· * u) := by
  rw [← LinearMap.charpoly_toMatrix (u • f) (Module.finBasis ℂ V),
    ← LinearMap.charpoly_toMatrix f (Module.finBasis ℂ V), map_smul, roots_charpoly_smul_matrix]
end GlobalTheory.RowTie.EigTwist
