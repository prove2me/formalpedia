-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isGLRep_glOps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:25:47.496897+00:00
-- url     : https://prove2.me/submissions/761fe537-e744-4eb3-8c74-26facf1397fb

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_0e.hex_d8.Thm_Formalism_MainNotions_G_Joints_isoPol_GLRel
import Theorems.hex_40.hex_b8.Thm_Formalism_MainNotions_G_Joints_isoPol_weights_top
import Theorems.hex_63.hex_d6.Thm_Formalism_MainNotions_G_Joints_isoPol_locFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (K : Type) [Field K] (ι : Type) [Fintype ι] (LL : Letters ι) (r : ℕ) (S : Set ι) :
    IsGLRep (glOps K r LL S) :=
  ⟨isoPol_GLRel LL S, isoPol_locFin LL S, isoPol_weights_top LL S⟩
end Formalism.MainNotions.G.Joints
