-- Prove2me | solution 2 for GlobalTheory.AinfK.sigA_coeff_pt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:06:44.072092+00:00
-- url     : https://prove2.me/submissions/a6ac0b99-73b1-4d19-9daa-0a4da9d35d4a

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
theorem solution (l : ℕ) [Fact l.Prime] (g : Per.Gq l) (w : Per.Ainf l) (n : ℕ) :
    (Per.σA g w).coeff n = Per.σF g (w.coeff n) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
