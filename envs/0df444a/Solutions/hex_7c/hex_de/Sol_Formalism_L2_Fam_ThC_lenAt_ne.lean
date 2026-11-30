-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.lenAt_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:28:14.079676+00:00
-- url     : https://prove2.me/submissions/9d32fdc5-d2fe-4515-a45e-9a03e8625792

import Definitions.hex_73.hex_c0.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCF
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_3b.hex_9a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCOB
import Theorems.hex_d6.hex_10.Thm_Formalism_L2_Fam_ThC_lenAt_eq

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
theorem _root_.solution (V : HSp D) (τ : D.what₂.Tau) (i : Fin V.rank) : lenAt V τ i ≠ 0 := fun h => by
  have := lenAt_eq V τ i
  rw [h, Complex.ofReal_zero, eq_comm, map_eq_zero] at this
  exact (orth_basis V).choose_spec.2.2 i this
end Formalism.L2.Fam.ThC
