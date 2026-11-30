-- Prove2me | solution 1 for GlobalTheory.SepReal.IntBd.coef_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:25:22.648701+00:00
-- url     : https://prove2.me/submissions/6584c19a-1741-4799-a8cb-d76732547962

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_0d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientIntegralBoundsOfUnitaryLaws
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_SepReal_IntBd_mul_mem
import Theorems.hex_85.hex_73.Thm_GlobalTheory_SepReal_IntBd_inv_facts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.IntBd
variable {m : ℕ} {ε : Fin m → Bool}
namespace GlobalTheory.SepReal.IntBd
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : Mat m → (H →L[ℂ] H)}
    (hπ : IsURepOn (UJset ε) π) {g₀ g : Mat m} (hg₀ : g₀ ∈ UJset ε) (hg : g ∈ UJset ε) (v : H) :
    ⟪π g₀ v, π g (π g₀ v)⟫_ℂ = ⟪v, π (g₀⁻¹ * g * g₀) v⟫_ℂ := by
  obtain ⟨hi, hr, hl, -⟩ := inv_facts hg₀
  obtain ⟨⟨h1, hmul⟩, hiso, -⟩ := hπ
  have hw : ∀ w, π g₀ (π g₀⁻¹ w) = w := fun w => by
    rw [← ContinuousLinearMap.comp_apply, ← hmul _ hg₀ _ hi, hr, h1]; rfl
  let L : H →ₗᵢ[ℂ] H := ⟨(π g₀ : H →ₗ[ℂ] H), fun x => hiso g₀ hg₀ x⟩
  have hL : ∀ x y, ⟪π g₀ x, π g₀ y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y => L.inner_map_map x y
  rw [hmul _ (mul_mem hi hg) _ hg₀, hmul _ hi _ hg]
  conv_lhs => rw [← hw (π g (π g₀ v))]
  rw [hL]; rfl
end GlobalTheory.SepReal.IntBd
