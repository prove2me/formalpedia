-- Prove2me | solution 1 for UpperTheory.Gal.Int.Geo.relDim_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:59:42.68749+00:00
-- url     : https://prove2.me/submissions/53cab333-2e5f-4ecb-8bd9-2a737e1b06cf

import Mathlib
import Definitions.hex_33.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FlagBasis
import Definitions.hex_3f.hex_c4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_RelDim
import Definitions.hex_53.hex_78.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PRelDim
import Theorems.hex_88.hex_c4.Thm_CrystallineSemistableComparison_exists_smoothOfRelativeDimension
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField GlobalTheory.EtC GlobalTheory.Et TensorProduct Polynomial
open GlobalTheory.GalV (HTower Htot hop galV galTot)
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N
open UpperTheory.Gal UpperTheory.Gal.Int.Geo
namespace UpperTheory.Gal.Int.Geo
theorem _root_.solution :
    RelDim := by
  intro k _ X p hp hX
  haveI := hp
  haveI := hX
  haveI : ConnectedSpace X := inferInstance
  exact CrystallineSemistableComparison.exists_smoothOfRelativeDimension p
end UpperTheory.Gal.Int.Geo
