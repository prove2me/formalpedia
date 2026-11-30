-- Prove2me | solution 1 for GlobalTheory.KeyOriginBaseChangeCons.exists_mul_mem_span_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:45.449642+00:00
-- url     : https://prove2.me/submissions/792e0bae-4fe5-44f4-9c37-8e20a8f38d06

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_de.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtTensorAlt
import Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeRetract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBaseChangeCons
namespace GlobalTheory.KeyOriginBaseChangeCons
theorem _root_.solution {A EA : Type} [CommRing A] [IsNoetherianRing A] [CommRing EA]
    [Algebra (Polynomial A) EA] [Algebra.Etale (Polynomial A) EA] (QA : Ideal EA) [QA.IsPrime]
    (ρ : Localization.AtPrime QA →+* A)
    (hker : RingHom.ker ρ = Ideal.span {algebraMap (Polynomial A) (Localization.AtPrime QA) X}) :
    ∃ s ∉ QA, ∀ e : EA, ρ (algebraMap EA (Localization.AtPrime QA) e) = 0 →
      s * e ∈ Ideal.span {algebraMap (Polynomial A) EA X} := by
  haveI : IsNoetherianRing EA := Algebra.FiniteType.isNoetherianRing (Polynomial A) EA
  set L := Localization.AtPrime QA
  set I := RingHom.ker (ρ.comp (algebraMap EA L))
  set N := Ideal.span {algebraMap (Polynomial A) EA X}
  have key : ∀ (J : Ideal EA) (hJ : J.FG), J ≤ I → ∃ s ∉ QA, ∀ e ∈ J, s * e ∈ N := by
    intro J hJ
    induction J, hJ using Submodule.fg_induction with
    | singleton x =>
      intro hx
      have hxI : x ∈ I := hx (Submodule.mem_span_singleton_self x)
      have hk : algebraMap EA L x ∈ RingHom.ker ρ := hxI
      rw [hker, Ideal.mem_span_singleton'] at hk
      obtain ⟨a, ha⟩ := hk
      obtain ⟨⟨y, m⟩, hy⟩ := IsLocalization.surj QA.primeCompl a
      have he : algebraMap EA L (y * algebraMap (Polynomial A) EA X) =
          algebraMap EA L (m * x) := by
        rw [map_mul, map_mul, ← ha, ← IsScalarTower.algebraMap_apply, ← hy]
        simp only at *
        ring
      obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists QA.primeCompl L).mp he
      refine ⟨u * m, (u * m).2, ?_⟩
      intro e hex
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hex
      have : (u : EA) * (y * algebraMap (Polynomial A) EA X) ∈ N :=
        Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      rw [hu] at this
      have h2 := Ideal.mul_mem_left N c this
      rw [smul_eq_mul]
      convert h2 using 1
      push_cast
      ring
    | sup J₁ J₂ _ _ h₁ h₂ =>
      intro hle
      obtain ⟨s₁, hs₁, H₁⟩ := h₁ (le_trans le_sup_left hle)
      obtain ⟨s₂, hs₂, H₂⟩ := h₂ (le_trans le_sup_right hle)
      refine ⟨s₁ * s₂, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hs₁ hs₂, ?_⟩
      intro e he
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp he
      rw [mul_add]
      refine N.add_mem ?_ ?_
      · have := N.mul_mem_left s₂ (H₁ y hy)
        convert this using 1; ring
      · have := N.mul_mem_left s₁ (H₂ z hz)
        convert this using 1; ring
  obtain ⟨s, hs, H⟩ := key I (IsNoetherian.noetherian I) le_rfl
  exact ⟨s, hs, fun e he => H e he⟩
end GlobalTheory.KeyOriginBaseChangeCons
