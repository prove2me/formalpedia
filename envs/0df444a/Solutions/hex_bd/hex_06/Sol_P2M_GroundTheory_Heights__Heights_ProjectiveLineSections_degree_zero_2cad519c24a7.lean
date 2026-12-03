-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_degree_zero_2cad519c24a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:48:08.589363+00:00
-- url     : https://prove2.me/submissions/a404786c-8b30-4644-a096-f0986caf2634

import Mathlib
import Definitions.hex_82.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_b1.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_MonomialBases_ProjectiveLineSections
import Theorems.hex_10.hex_60.Thm_P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_Degree_proof_ff37b5515bd6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh Matrix
open ProjScheme SectionsLatticeFS
noncomputable section
open GroundTheory.Heights₂.Heights.ProjectiveLineSections
variable (hfin : SectionsLattice.Finite.Statement) (hl2 : SectionsLattice.L2.Statement)
  (hflat : PNFlat.Statement.{0}) (hred : PNReduced.Statement.{0})
  (hf : FSContinuousFrame.Statement.{0}) (hc : FSNormConj.Statement.{0})
  (hs : FSFullSupport.Statement) (hci : FSConjInvariant.Statement)
namespace GroundTheory.Heights₂.Heights.ProjectiveLineSections
theorem _root_.solution (hb : MonomialBasis.Statement.{0}) (hm : L2MonomialOrthogonality.Statement) :
    (bundle hfin hl2 hflat hred hf hc hs hci 0).arithDegree = 0 := by
  rw [Degree.proof hb hm hfin hl2 hflat hred hf hc hs hci 0]
  norm_num
end GroundTheory.Heights₂.Heights.ProjectiveLineSections
