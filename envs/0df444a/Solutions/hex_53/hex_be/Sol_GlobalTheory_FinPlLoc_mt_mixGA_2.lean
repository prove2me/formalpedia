-- Prove2me | solution 2 for GlobalTheory.FinPlLoc.mt_mixGA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:47:23.900714+00:00
-- url     : https://prove2.me/submissions/84475155-52ea-4a6e-865e-92e2918d3658

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FinPlLoc
variable {D : D7}
theorem solution (P : Pl D → Prop) {V : HSp D} (g h : GA D V) :
    mt V (mixGA P g h) = mix (idem D P) (mt V g) (mt V h) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
