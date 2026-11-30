-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.hstra_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:27:58.107119+00:00
-- url     : https://prove2.me/submissions/4f8d8686-6981-49c7-b98c-f16aaa810fbc

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_af.hex_c5.Thm_Formalism_MainNotions_LiftingTheory_hstr_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution {A' R D ι₁ ι₂ : Type} [CommRing A'] [CommRing R] [AddCommGroup D] [Module A' D]
    (N' : Submodule A' D) [Fintype ι₁] (Θ : (ι₂ → R) →+* A') (hΘ : Function.Bijective Θ)
    (I : Ideal A') (I₀ : Ideal R) [IsAdicComplete I₀ R]
    (hI : ∀ (k : ℕ) (a : A'), a ∈ I ^ k ↔ ∃ f : ι₂ → R, (∀ i, f i ∈ I₀ ^ k) ∧ Θ f = a)
    (b : ι₁ → D) (hb : ∀ j, b j ∈ N') (huniq : ∀ a : ι₁ → A', ∑ j, a j • b j = 0 → a = 0)
    (hspan : ∀ x ∈ N', ∃ a : ι₁ → A', x = ∑ j, a j • b j) : IsAdicComplete I ↥N' := by
  let bM : ι₁ → ↥N' := fun j => ⟨b j, hb j⟩
  let g : (ι₁ × ι₂ → R) →+ ↥N' :=
    { toFun := fun c => ∑ j, Θ (fun i => c (j, i)) • bM j
      map_zero' := by
        apply Finset.sum_eq_zero
        intro j _
        have : (fun i : ι₂ => (0 : ι₁ × ι₂ → R) (j, i)) = (0 : ι₂ → R) := rfl
        rw [this, map_zero, zero_smul]
      map_add' := by
        intro c c'
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have : (fun i : ι₂ => (c + c') (j, i)) =
            ((fun i => c (j, i)) + fun i => c' (j, i) : ι₂ → R) := rfl
        rw [this, map_add, add_smul] }
  have hg : ∀ c, g c = ∑ j, Θ (fun i => c (j, i)) • bM j := fun _ => rfl
  have hgc : ∀ c, ((g c : ↥N') : D) = ∑ j, Θ (fun i => c (j, i)) • b j := by
    intro c
    rw [hg, Submodule.coe_sum]
    rfl
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : ∑ j, Θ (fun i => c (j, i)) • b j = 0 := by
      rw [← hgc, hc]
      rfl
    have h1 := huniq _ h0
    funext κ
    have h2 : Θ (fun i => c (κ.1, i)) = Θ 0 := by
      rw [map_zero]
      exact congrFun h1 κ.1
    exact congrFun (hΘ.1 h2) κ.2
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨a, hx⟩ := hspan x x.2
    choose f hf using fun j => hΘ.2 (a j)
    refine ⟨fun κ => f κ.1 κ.2, Subtype.ext ?_⟩
    rw [hgc, hx]
    apply Finset.sum_congr rfl
    intro j _
    have : (fun i => f j i) = f j := rfl
    rw [this, hf]
  let e : ↥N' ≃+ (ι₁ × ι₂ → R) := (AddEquiv.ofBijective g ⟨hinj, hsurj⟩).symm
  have hge : ∀ x, g (e x) = x := fun x => (AddEquiv.ofBijective g ⟨hinj, hsurj⟩).apply_symm_apply x
  have heg : ∀ c, e (g c) = c := fun c => (AddEquiv.ofBijective g ⟨hinj, hsurj⟩).symm_apply_apply c
  have hsmul : ∀ (f : ι₂ → R) c, Θ f • g c = g (fun κ => f κ.2 * c κ) := by
    intro f c
    rw [hg, hg, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, ← map_mul]
    rfl
  refine hstr_coord I I₀ e (fun k x => ⟨fun hx => ?_, fun hc => ?_⟩)
  · refine Submodule.smul_induction_on (p := fun y => ∀ κ, e y κ ∈ I₀ ^ k) hx ?_ ?_
    · intro a ha y _ κ
      obtain ⟨f, hf, rfl⟩ := (hI k a).1 ha
      rw [← hge y, hsmul, heg]
      exact Ideal.mul_mem_right _ _ (hf κ.2)
    · intro y z hy hz κ
      rw [map_add]
      exact Ideal.add_mem _ (hy κ) (hz κ)
  · rw [← hge x, hg]
    refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem_smul ?_ trivial)
    exact (hI k _).2 ⟨_, fun i => hc (j, i), rfl⟩
end Formalism.MainNotions.LiftingTheory
