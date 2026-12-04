-- Prove2me | solution 1 for GlobalTheory.FieldSize.totient_dvd_card_units_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:05:58.854223+00:00
-- url     : https://prove2.me/submissions/959a5bcd-dda5-4e6d-8885-270d61c28b0f

import Mathlib
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_IntUnit
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JointQOfSmallField
import Definitions.hex_7c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TotientDvdCardUnitsQuot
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
open GlobalTheory GlobalTheory.FieldSize
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Mem GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.FieldSize
namespace GlobalTheory.FieldSize
theorem _root_.solution (E : Type) [Field E] [NumberField E] (N : ℕ) (hN : 0 < N) :
    N.totient ∣ Nat.card (𝓞 E ⧸ Ideal.span {(N : 𝓞 E)})ˣ := by
  have : NeZero N := ⟨hN.ne'⟩
  have hc : CharP (𝓞 E ⧸ Ideal.span {(N : 𝓞 E)}) N := by
    refine ⟨fun m => ?_⟩
    have h1 : Ideal.comap (algebraMap ℤ (𝓞 E)) (Ideal.map (algebraMap ℤ (𝓞 E)) (Ideal.span {(N : ℤ)})) =
        Ideal.span {(N : ℤ)} := Ideal.comap_map_eq_self_of_faithfullyFlat _
    rw [Ideal.map_span, Set.image_singleton, map_natCast] at h1
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 E)})), Ideal.Quotient.eq_zero_iff_mem,
      ← Int.natCast_dvd_natCast, ← Ideal.mem_span_singleton (x := (m : ℤ)), ← h1, Ideal.mem_comap, map_natCast]
  have hi : Function.Injective (ZMod.castHom (dvd_refl N) (𝓞 E ⧸ Ideal.span {(N : 𝓞 E)})) :=
    ZMod.castHom_injective _
  have := Subgroup.card_dvd_of_injective _ (Units.map_injective
    (f := (ZMod.castHom (dvd_refl N) (𝓞 E ⧸ Ideal.span {(N : 𝓞 E)})).toMonoidHom) hi)
  rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at this
end GlobalTheory.FieldSize
