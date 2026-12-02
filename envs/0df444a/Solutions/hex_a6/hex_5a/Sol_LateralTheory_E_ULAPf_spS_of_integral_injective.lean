-- Prove2me | solution 1 for LateralTheory.E.ULAPf.spS_of_integral_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:41:15.210947+00:00
-- url     : https://prove2.me/submissions/511ffdfc-f2e4-4e22-9c04-23bdccd0baf1

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_f2.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_SpSOfIntegralInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ULAPf
open LateralTheory.E.t_E3Cut
namespace LateralTheory.E.ULAPf
theorem _root_.solution {C D : CommRingCat.{0}} (g : C ⟶ D) (hi : g.hom.IsIntegral)
    (hj : Function.Injective g.hom) : SpS g := by
  intro r hr
  letI := g.hom.toAlgebra
  have : Algebra.IsIntegral C D := ⟨hi⟩
  have hk : RingHom.ker (algebraMap C D) ≤ r := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap C D)).1 hj]; exact bot_le
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral r ⊥ (by rw [← RingHom.ker_eq_comap_bot (algebraMap C D)]; exact hk)
  exact ⟨Q, hQ, hQc⟩
end LateralTheory.E.ULAPf
