-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.ja_p_nonunit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:29:31.439509+00:00
-- url     : https://prove2.me/submissions/9a595593-ef45-47d9-921d-ca82107cb85c

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) : ¬ IsUnit (p : G.O) := by
  have hS := G.P.setting v
  let _ : Algebra (G.P.W v) G.O := (G.P.j v).toAlgebra
  have hfin : Module.Finite (G.P.W v) G.O := hS.finite
  have hint : Algebra.IsIntegral (G.P.W v) G.O := Algebra.IsIntegral.of_finite _ _
  have hinj : Function.Injective (algebraMap (G.P.W v) G.O) := by
    intro a b hab
    have h1 : algebraMap G.O G.Kf (G.P.j v a) = algebraMap G.O G.Kf (G.P.j v b) := congrArg _ hab
    rw [← hS.ι_comp, ← hS.ι_comp] at h1
    have := hS.frac_alt
    exact IsFractionRing.injective (G.P.W v) (G.P.Qq v) ((G.P.ι v).injective h1)
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := G.O)
    (IsLocalRing.maximalIdeal (G.P.W v))
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  intro hu
  have hp : (p : G.P.W v) ∈ IsLocalRing.maximalIdeal (G.P.W v) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hS.p_unif.not_isUnit
  rw [← hQc, Ideal.mem_comap, map_natCast] at hp
  exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hp hu)
end Formalism.MainNotions.G.LatticeSystems
