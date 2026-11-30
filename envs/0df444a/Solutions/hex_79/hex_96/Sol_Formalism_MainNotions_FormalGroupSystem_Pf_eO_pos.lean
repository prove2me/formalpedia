-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.eO_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:03:26.611053+00:00
-- url     : https://prove2.me/submissions/13a3871a-a63c-416c-a554-1116caec600c

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (v : X.Pl) : 0 < X.eO := by
  rcases Nat.eq_zero_or_pos X.eO with h0 | h0
  · exfalso
    have hS := X.G.P.setting v
    have hpu : IsUnit (p : X.G.O) := by
      have := X.eO_spec
      rw [h0, pow_zero] at this
      exact (associated_one_iff_isUnit).1 this
    let _ : Algebra (X.G.P.W v) X.G.O := (X.G.P.j v).toAlgebra
    have : Algebra.IsIntegral (X.G.P.W v) X.G.O := ⟨hS.finite.to_isIntegral⟩
    have hmax : (Ideal.span {(p : X.G.P.W v)}).IsMaximal := by
      have := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hS.p_unif
      rw [← this]
      exact IsLocalRing.maximalIdeal.isMaximal _
    have hker : RingHom.ker (algebraMap (X.G.P.W v) X.G.O) ≤ Ideal.span {(p : X.G.P.W v)} := by
      have := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hS.p_unif
      rw [← this]
      exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)
    obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := X.G.O)
      (Ideal.span {(p : X.G.P.W v)}) hker
    have hp : (p : X.G.P.W v) ∈ Q.comap (algebraMap (X.G.P.W v) X.G.O) := by
      rw [hQc]
      exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_comap, map_natCast] at hp
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem _ hp hpu)
  · exact h0
end Formalism.MainNotions.FormalGroupSystem.Pf
