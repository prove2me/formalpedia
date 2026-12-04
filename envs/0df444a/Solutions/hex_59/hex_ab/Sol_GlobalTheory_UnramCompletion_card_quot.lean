-- Prove2me | solution 1 for GlobalTheory.UnramCompletion.card_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:08:18.262047+00:00
-- url     : https://prove2.me/submissions/38905a15-9835-4245-8673-ed298fe3e203

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
import Theorems.hex_ed.hex_0b.Thm_GlobalTheory_UnramCompletion_maximalIdeal_eq_span
import Theorems.hex_1a.hex_1c.Thm_GlobalTheory_UnramCompletion_exists_global_approx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_df.Thm_GlobalTheory_SelfDualGenus_isUnit_algebraMap_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open GlobalTheory GlobalTheory.UnramCompletion
variable {E : Type} [Field E] [NumberField E] (Q : HeightOneSpectrum (𝓞 E))
namespace GlobalTheory.UnramCompletion
theorem _root_.solution {π : Q.adicCompletionIntegers E}
    (hπ : Valued.v (π : Q.adicCompletion E) = exp (-1 : ℤ)) :
    Nat.card (Q.adicCompletionIntegers E ⧸ Ideal.span {π}) = Nat.card (𝓞 E ⧸ Q.asIdeal) := by
  let f : 𝓞 E →+* Q.adicCompletionIntegers E ⧸ Ideal.span {π} :=
    (Ideal.Quotient.mk _).comp (algebraMap (𝓞 E) (Q.adicCompletionIntegers E))
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, z, h⟩ := exists_global_approx Q hπ y 1
    refine ⟨x, ?_⟩
    change Ideal.Quotient.mk _ _ = _
    rw [h, Ideal.Quotient.eq, add_sub_cancel_left, pow_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hk : RingHom.ker f = Q.asIdeal := by
    ext x
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk _ _ = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, ← maximalIdeal_eq_span Q hπ, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, SelfDualGenus.isUnit_algebraMap_iff, not_not]
  rw [← hk]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv).symm
end GlobalTheory.UnramCompletion
