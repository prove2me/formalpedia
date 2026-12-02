-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Link2_of_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:15:35.30185+00:00
-- url     : https://prove2.me/submissions/8cad178a-53bd-4e7c-9834-6294559202c9

import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremTwoFamilyOfVolume
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Theorems.hex_aa.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_family_mass_volume_identity_of_class_decomp
import Theorems.hex_2f.hex_bd.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_theorem_two_family_of_volume


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (hC : ∀ (eps : ℝ) (Fm : Formalism.MainNotions.FamP eps) x (i : Fm.Ix x), DefClassDecomp (Fm.D x i)) :
    Link2 :=
  fun eps Fm hR _ hH hV => theorem_two_family_of_volume Fm hR hV (family_mass_volume_identity_of_class_decomp Fm hR hH (hC eps Fm))
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
