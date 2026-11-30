-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jr_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:21:46.032445+00:00
-- url     : https://prove2.me/submissions/a4122a40-d0ab-4819-9446-b8829af2d1a5

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_29.hex_62.Thm_Formalism_MainNotions_G_LatticeSystems_la_extO_G
import Theorems.hex_70.hex_7d.Thm_Formalism_MainNotions_G_LatticeSystems_H0_eq_twisted_nabla
import Theorems.hex_03.hex_20.Thm_Formalism_MainNotions_G_LatticeSystems_la_basis
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_la_indep
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_97.hex_b0.Thm_Formalism_GradedWeylDivisibility_tensorBasis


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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (Lv : Lat G v) (hLv : IsLattice (G.P.W v) Lv) :
    ∃ B : ∀ s : Fin (G.P.n' v), jr_I G v s → MvPolynomial (Fin (G.P.m + 1) × Fin (G.P.m + 1)) G.Kf,
      (∀ s, LinearIndependent G.Kf (B s)) ∧
      (∀ s, Submodule.span G.Kf (Set.range (B s)) =
        dualWeyl G.Kf (G.P.m + 1) (G.P.m + 1) (nuOf (lamAt (G.P.lam0 v) s))) ∧
      Submodule.span G.O (Set.range fun i : (∀ s, jr_I G v s) => ∏ s, blockEmb G.Kf s (B s (i s))) =
        Hten G.O (G.P.lam0 v) (fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val Lv) := by
  classical
  obtain ⟨g, hg, rfl⟩ := hLv
  have := (G.P.setting v).frac_O
  have hinj : Function.Injective (algebraMap G.O G.Kf) := IsFractionRing.injective G.O G.Kf
  have hanti := kp_lamAt_antitone (G.P.lam0 v) (G.P.dom v)
  have hB := fun s : Fin (G.P.n' v) => la_basis hinj G.P.m (lamAt (G.P.lam0 v) s)
    (la_tw (G.P.ι v) (G.P.σ v) s.val g) (la_tw_det _ _ _ g hg)
  choose B b1 b2 b3 b4 using hB
  have hH : Hten G.O (G.P.lam0 v) (fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val (colSpan (G.P.W v) g)) =
      tensorLat G.O G.Kf (fun s => nablaLTw G.O G.Kf G.P.m (lamAt (G.P.lam0 v) s)
        (la_tw (G.P.ι v) (G.P.σ v) s.val g)) := by
    unfold Hten
    congr 1
    funext s
    beta_reduce
    rw [la_extO_G, H0_eq_twisted_nabla (la_indep hinj) _ _ (hanti s) _ (la_tw_det _ _ _ g hg)]
  obtain ⟨-, oS⟩ := tensorBasis G.O G.Kf (Fin (G.P.n' v)) (G.P.m + 1) (G.P.m + 1) _ _ B b1 b2
  exact ⟨B, b3, b4, oS.trans hH.symm⟩
end Formalism.MainNotions.G.LatticeSystems
