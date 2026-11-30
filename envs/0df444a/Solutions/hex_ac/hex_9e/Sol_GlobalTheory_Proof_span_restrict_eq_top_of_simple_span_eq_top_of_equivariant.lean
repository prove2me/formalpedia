-- Prove2me | solution 1 for GlobalTheory.Proof.span_restrict_eq_top_of_simple.span_eq_top_of_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:34:42.03516+00:00
-- url     : https://prove2.me/submissions/eaf4d620-db3c-4775-9a9a-57c9dbf7e5ea

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_27.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRestrictEqTopOfSimple
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.span_restrict_eq_top_of_simple
namespace GlobalTheory.Proof.span_restrict_eq_top_of_simple
theorem _root_.solution {k Γ : Type} [Field k] [Group Γ] {V : Type} [AddCommGroup V]
    [Module k V] {Y : Type} [AddCommGroup Y] [Module k Y] (ρ : Representation k Γ V)
    (σ : Γ → (Y →ₗ[k] Y)) (hσ : Submodule.span k (Set.range σ) = ⊤)
    (p : V →ₗ[k] Y) (hp : ∀ g v, p (ρ g v) = σ g (p v))
    (W : Submodule k V) (hW : Stable ρ W) (w0 : V) (hw0 : w0 ∈ W) (hpw : p w0 ≠ 0)
    (hirr : ∀ U : Submodule k V, U ≤ W → Stable ρ U → U = ⊥ ∨ U = W) :
    Submodule.span k (Set.range fun g => (ρ g).restrict (hW g)) = ⊤ := by
  have hker : W ⊓ LinearMap.ker p = ⊥ := by
    rcases hirr (W ⊓ LinearMap.ker p) inf_le_left (by
      intro g v hv
      refine ⟨hW g v hv.1, ?_⟩
      have h2 : p v = 0 := hv.2
      show p (ρ g v) = 0
      rw [hp, h2, map_zero]) with h | h
    · exact h
    · exfalso
      apply hpw
      have : w0 ∈ W ⊓ LinearMap.ker p := by rw [h]; exact hw0
      exact this.2
  have hinj : Function.Injective (p.domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    have h1 : (w : V) ∈ W ⊓ LinearMap.ker p := ⟨w.2, hw⟩
    rw [hker] at h1
    exact Subtype.ext h1
  have hsurj : Function.Surjective (p.domRestrict W) := by
    intro y
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hpw
    have key : ∀ f ∈ Submodule.span k (Set.range σ), f (p w0) ∈ LinearMap.range (p.domRestrict W) := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        exact ⟨⟨ρ g w0, hW g w0 hw0⟩, hp g w0⟩
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul a x _ hx => exact Submodule.smul_mem _ a hx
    have := key (φ.smulRight y) (by rw [hσ]; trivial)
    simpa [hφ] using this
  let e : W ≃ₗ[k] Y := LinearEquiv.ofBijective (p.domRestrict W) ⟨hinj, hsurj⟩
  have he : ∀ g, e.symm.conj (σ g) = (ρ g).restrict (hW g) := by
    intro g
    ext1 w
    apply e.injective
    rw [LinearEquiv.conj_apply_apply]
    simp only [LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
    exact (hp g w).symm
  have hr : (Set.range fun g => (ρ g).restrict (hW g))
      = (e.symm.conj : Module.End k Y →ₗ[k] Module.End k W) '' Set.range σ := by
    rw [← Set.range_comp]
    congr 1
    funext g
    exact (he g).symm
  rw [hr, ← Submodule.map_span, hσ, Submodule.map_top, LinearEquiv.range]
end GlobalTheory.Proof.span_restrict_eq_top_of_simple
