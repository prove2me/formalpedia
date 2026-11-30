-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.tn_toV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:14:40.703908+00:00
-- url     : https://prove2.me/submissions/5f85b7a3-8f34-4d89-aa60-7acacf403423

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Theorems.hex_73.hex_6d.Thm_Formalism_MainNotions_flipOneThree_Pf_tnMu_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
variable {Kf : Type} [Field Kf] {n' m : ℕ} (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ)
variable {O : Type} [CommRing O] [Algebra O Kf]
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (M M1 M2 : Submodule O (MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf)) (hM : M = M1 * M2)
    (h1 : ∀ P ∈ M1, P ∈ Vsp Kf (topW TT lam0)) (h2 : ∀ P ∈ M2, P ∈ Vsp Kf (othW TT lam0)) :
    toV lam0 M = Pr (tnMu TT lam0) (toV (topW TT lam0) M1) (toV (othW TT lam0) M2) := by
  subst hM
  apply le_antisymm
  · intro x hx
    have hx' : x.1 ∈ M1 * M2 := hx
    suffices H : ∀ y ∈ M1 * M2, ∃ hy : y ∈ Vsp Kf lam0,
        (⟨y, hy⟩ : Vsp Kf lam0) ∈ Pr (tnMu TT lam0) (toV (topW TT lam0) M1) (toV (othW TT lam0) M2) by
      obtain ⟨hy, h⟩ := H _ hx'
      exact h
    intro y hy
    refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) (fun u v ihu ihv => ?_)
    · have hab : a * b ∈ Vsp Kf lam0 := by
        rw [tn_Vsp TT lam0]
        exact Submodule.mul_mem_mul (h1 a ha) (h2 b hb)
      have e : (⟨a * b, hab⟩ : Vsp Kf lam0) = tnMu TT lam0 ⟨a, h1 a ha⟩ ⟨b, h2 b hb⟩ := by
        apply Subtype.ext
        rw [tnMu_val]
      exact ⟨hab, Submodule.subset_span ⟨⟨a, h1 a ha⟩, ha, ⟨b, h2 b hb⟩, hb, e⟩⟩
    · obtain ⟨hu1, hu2⟩ := ihu
      obtain ⟨hv1, hv2⟩ := ihv
      have e : (⟨u + v, add_mem hu1 hv1⟩ : Vsp Kf lam0) = ⟨u, hu1⟩ + ⟨v, hv1⟩ := rfl
      exact ⟨add_mem hu1 hv1, by rw [e]; exact add_mem hu2 hv2⟩
  · unfold Pr
    rw [Submodule.span_le]
    rintro x ⟨F, hF, r, hr, rfl⟩
    show (tnMu TT lam0 F r).1 ∈ M1 * M2
    rw [tnMu_val]
    exact Submodule.mul_mem_mul hF hr
end Formalism.MainNotions.flipOneThree.Pf
