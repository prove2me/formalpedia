-- Prove2me | solution 1 for GlobalTheory.AdelicMinkowski.isAddFundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:40:11.409679+00:00
-- url     : https://prove2.me/submissions/68a0969f-252d-4a01-909e-16ee10637a4b

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_b5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsAdelesFundamentalDomainMassOne
import Definitions.hex_3b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMinkowskiExistsShortRationalVector
import Theorems.hex_6f.hex_69.Thm_GlobalTheory_SWQ_RatLattice_isFD_pi
import Theorems.hex_44.hex_d0.Thm_GroundTheory_Global_isAddFundamentalDomain_fundamentalSet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open MeasureTheory GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Automorphic.GJGlobal.Modulus
open scoped Pointwise
attribute [-instance] Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.measAF
open GlobalTheory GlobalTheory.AdelicMinkowski
variable (F : Type) [Field F] [NumberField F] (n : ℕ)
namespace GlobalTheory.AdelicMinkowski
theorem _root_.solution :
    IsAddFundamentalDomain (ratL F n) (Set.univ.pi fun _ : Fin n => fundamentalSet F)
      (adeleMeasurePi F (ι := Fin n)) :=
  GlobalTheory.SWQ.RatLattice.isFD_pi (adeleMeasure F) (isAddFundamentalDomain_fundamentalSet F) n
end GlobalTheory.AdelicMinkowski
