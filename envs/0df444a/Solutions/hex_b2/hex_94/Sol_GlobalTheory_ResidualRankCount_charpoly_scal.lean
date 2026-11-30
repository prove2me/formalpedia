-- Prove2me | solution 1 for GlobalTheory.ResidualRankCount.charpoly_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:04:10.001466+00:00
-- url     : https://prove2.me/submissions/021ebcb8-5fd3-4264-986e-24fb3e6208ef

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrrTransferAbsIrrStatement
import Definitions.hex_28.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsSide
import Definitions.hex_96.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompEq
import Definitions.hex_3d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidueCountOfSsRank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.ResidualRankCount
variable {Γ : Type} [Group Γ]
namespace GlobalTheory.ResidualRankCount
theorem _root_.solution {K : Type} [Field K] (c : K) :
    (algebraMap K (Matrix (Fin 1) (Fin 1) K) c).charpoly = X - C c := by
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal, Fin.prod_univ_one]
end GlobalTheory.ResidualRankCount
