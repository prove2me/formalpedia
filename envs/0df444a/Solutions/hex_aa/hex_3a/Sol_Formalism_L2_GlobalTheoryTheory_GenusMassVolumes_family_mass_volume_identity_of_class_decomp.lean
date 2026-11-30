-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.family_mass_volume_identity_of_class_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:33:54.793043+00:00
-- url     : https://prove2.me/submissions/cc579bf4-b32b-4ca7-b77f-8b4899a43e63

import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremTwoFamilyOfVolume
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Theorems.hex_c2.hex_df.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_mass_volume_identity_of_class_decomp
import Theorems.hex_2a.hex_b2.Thm_Formalism_L2_Theta_VolTieG_volTie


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
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (hR : TiedRealF Fm) (hH : HostInputsF Fm)
    (hC : ∀ x (i : Fm.Ix x), DefClassDecomp (Fm.D x i)) : ∀ x (i : Fm.Ix x), DefiniteVolumeEqMass (Fm.D x i) :=
  fun x i => mass_volume_identity_of_class_decomp _ (Formalism.L2.Theta.VolTieG.volTie (hR x i).vol) (hH x i).2.2 (hC x i)
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
