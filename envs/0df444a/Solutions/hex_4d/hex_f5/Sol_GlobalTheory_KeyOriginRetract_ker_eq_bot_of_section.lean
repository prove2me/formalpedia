-- Prove2me | solution 1 for GlobalTheory.KeyOriginRetract.ker_eq_bot_of_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:13:37.128424+00:00
-- url     : https://prove2.me/submissions/f10a40e6-9a35-4742-8070-de431ea604fb

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_24.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FittingDatumBaseChangeLocalEnlargementStatement
import Definitions.hex_44.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingModTEmbedsStrictHenselianStatement
import Definitions.hex_9d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnlargeStrictHenselisationRetractMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.KeyOriginRetract
namespace GlobalTheory.KeyOriginRetract
theorem _root_.solution : ∀ (R C D : Type) [CommRing R] [CommRing C] [IsLocalRing C] [IsNoetherianRing C] [CommRing D] [Nontrivial D]
    [Algebra R C] [Algebra R D] [Algebra.FormallyUnramified R C] (ρ : C →ₐ[R] D) (ι : D →ₐ[R] C),
    ρ.comp ι = AlgHom.id R D → RingHom.ker ρ = ⊥ := by
  intro R C D _ _ _ _ _ _ _ _ _ ρ ι hρι
  have hsec : ∀ y : C, ρ (ι (ρ y)) = ρ y := fun y => AlgHom.congr_fun hρι (ρ y)
  have hsq : RingHom.ker ρ ≤ RingHom.ker ρ ^ 2 := by
    intro x hx
    let π : C →ₐ[R] C ⧸ RingHom.ker ρ ^ 2 := Ideal.Quotient.mkₐ R (RingHom.ker ρ ^ 2)
    let I : Ideal (C ⧸ RingHom.ker ρ ^ 2) := (RingHom.ker ρ).map (Ideal.Quotient.mk (RingHom.ker ρ ^ 2))
    have hI : I ^ 2 = ⊥ := by
      simp only [I, ← Ideal.map_pow, Ideal.map_quotient_self]
    have key : π = (π.comp ι).comp ρ := by
      apply Algebra.FormallyUnramified.comp_injective I hI
      refine AlgHom.ext fun y => ?_
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, π]
      rw [Ideal.Quotient.eq, ← map_sub]
      refine Ideal.mem_map_of_mem _ ?_
      rw [RingHom.mem_ker, map_sub, hsec, sub_self]
    have h1 := AlgHom.congr_fun key x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, (RingHom.mem_ker).1 hx, map_zero, map_zero] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1
  have hid : IsIdempotentElem (RingHom.ker ρ) := by
    refine le_antisymm ?_ ?_
    · exact Ideal.mul_le_right
    · simpa [pow_two] using hsq
  obtain ⟨e, he, hJ⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (IsNoetherian.noetherian _)).1 hid
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
  · exfalso
    have he1 : e = 1 := by
      have : e * e = e * 1 := by rw [he.eq, mul_one]
      exact hu.mul_left_cancel this
    have : (1 : C) ∈ RingHom.ker ρ := by
      rw [hJ, he1]; exact Ideal.mem_span_singleton_self 1
    rw [RingHom.mem_ker, map_one] at this
    exact one_ne_zero this
  · have he0 : e = 0 := by
      have : (1 - e) * e = (1 - e) * 0 := by rw [sub_mul, one_mul, he.eq, sub_self, mul_zero]
      exact hu.mul_left_cancel this
    rw [hJ, he0]
    simp
end GlobalTheory.KeyOriginRetract
