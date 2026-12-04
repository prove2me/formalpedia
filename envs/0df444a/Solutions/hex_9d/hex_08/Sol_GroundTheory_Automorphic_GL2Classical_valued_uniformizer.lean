-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.valued_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:05:16.984325+00:00
-- url     : https://prove2.me/submissions/532908ef-406a-41a7-bad3-7ae5eae04810

import Mathlib
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
import Definitions.hex_8f.hex_6e.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckePetersson
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_69.hex_d6.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatake
import Theorems.hex_28.hex_a7.Thm_GroundTheory_Automorphic_GL2Classical_irreducible_toInts
import Theorems.hex_56.hex_0e.Thm_GroundTheory_Global_valued_of_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm ValuativeRel Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm Rat.HeightOneSpectrum
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
variable (p)
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution :
    Valued.v (GLnLocal.uniformizer (Qp p) : Qp p) = WithZero.exp (-1 : ℤ) := by
  have h := GroundTheory.Global.valued_of_irreducible (placeAt p) (irreducible_toInts p)
  exact h
end GroundTheory.Automorphic.GL2Classical
