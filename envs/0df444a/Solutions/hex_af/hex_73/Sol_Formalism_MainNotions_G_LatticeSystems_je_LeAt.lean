-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.je_LeAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:36:40.933387+00:00
-- url     : https://prove2.me/submissions/4cb05dc8-3e6b-4e99-9a1b-fa517257056e

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_c9.hex_02.Thm_Formalism_MainNotions_G_LatticeSystems_je_twist
import Theorems.hex_0b.hex_30.Thm_Formalism_MainNotions_G_LatticeSystems_je_extO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (s : Fin (G.P.n' v))
    (S T : Lat G v) :
    LeAt p (G.P.ι v) (G.P.σ v) G.P.w s.val (⟨S.map (nt_phi (G.P.W v) A), T.map (nt_phi (G.P.W v) A)⟩ :
        Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1)) =
      (LeAt p (G.P.ι v) (G.P.σ v) G.P.w s.val (⟨S, T⟩ : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1))).map
        ((Matrix.mulVecLin (je_g G v A s)).restrictScalars G.O) := by
  unfold LeAt
  rw [Submodule.map_sup, je_extO]
  congr 1
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  congr 1
  apply Set.image_congr
  intro x _
  show (algebraMap G.O G.Kf G.P.w)⁻¹ • twistVec (G.P.ι v) (G.P.σ v) s.val ((p : G.P.W v) • nt_phi (G.P.W v) A x) =
    (je_g G v A s).mulVec ((algebraMap G.O G.Kf G.P.w)⁻¹ • twistVec (G.P.ι v) (G.P.σ v) s.val ((p : G.P.W v) • x))
  rw [← map_smul, je_twist, Matrix.mulVec_smul]
end Formalism.MainNotions.G.LatticeSystems
