-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.basC_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:15.143963+00:00
-- url     : https://prove2.me/submissions/148b9590-3b05-4c52-be84-cf8f0511cd92

import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
import Theorems.hex_3a.hex_0a.Thm_Formalism_L2_Fam_ThC_ob_coord
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (V : HSp D) (i j : Fin V.rank) :
    (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) (basC V) * V.gram * basC V) i j =
      V.hT ((orth_basis V).choose i) ((orth_basis V).choose j) := by
  rw [ob_coord, Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  rfl
end Formalism.L2.Fam.ThC
