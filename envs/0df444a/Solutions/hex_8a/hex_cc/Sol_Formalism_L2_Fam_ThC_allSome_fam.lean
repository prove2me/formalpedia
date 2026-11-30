-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.allSome_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:30:33.436407+00:00
-- url     : https://prove2.me/submissions/b863fe2c-b3f2-4da2-b880-568640c79f41

import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_e1.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsInfEmbUnique
import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Theorems.hex_4d.hex_31.Thm_Formalism_L2_Fam_ThC_theta_infinite_family
import Theorems.hex_64.hex_c3.Thm_Formalism_L2_Fam_ThC_fam_eq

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
variable (D : D7)
variable {D}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution {Q : InfF D → Prop} : AllSome (IsInfFam (D := D)) Q ↔ Q (th0 D) :=
  ⟨fun h => h.2 _ (theta_infinite_family D), fun h => ⟨⟨_, theta_infinite_family D⟩, fun _ hθ => fam_eq hθ ▸ h⟩⟩
end Formalism.L2.Fam.ThC
