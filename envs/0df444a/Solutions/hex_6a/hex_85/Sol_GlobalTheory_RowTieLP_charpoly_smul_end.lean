-- Prove2me | solution 1 for GlobalTheory.RowTieLP.charpoly_smul_end
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:05:13.573297+00:00
-- url     : https://prove2.me/submissions/d198da48-c11c-4e58-82bc-98ba5c29ec94

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_f7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalParameterLawsOfWeilDeligneIdentificationStatement
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_bc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixCharpolySmul
import Theorems.hex_ee.hex_1d.Thm_GlobalTheory_RowTieLP_matrix_charpoly_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
open GlobalTheory GlobalTheory.RowTieLP
open GlobalTheory.WeilDeligne
namespace GlobalTheory.RowTieLP
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (c : ℂ) : (c • f).charpoly = f.charpoly.scaleRoots c := by
  classical
  rw [← LinearMap.charpoly_toMatrix _ (Module.finBasis ℂ V), map_smul, matrix_charpoly_smul,
    LinearMap.charpoly_toMatrix]
end GlobalTheory.RowTieLP
