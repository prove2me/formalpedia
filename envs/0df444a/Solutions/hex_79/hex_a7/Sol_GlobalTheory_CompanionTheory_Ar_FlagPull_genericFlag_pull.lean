-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.genericFlag_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:39:07.501876+00:00
-- url     : https://prove2.me/submissions/73a77982-1a00-4d88-86e8-12c704b2cbb2

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_8e.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_flagStep_map_eq
import Theorems.hex_f0.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_finrank_adjoin_pull
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {Ω₀ Ω₀' Ω Ω' : Type} [Field Ω₀] [Field Ω₀'] [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution (fn : Ω₀ →+* Ω) (fn' : Ω₀' →+* Ω') (ψ : Ω₀ ≃+* Ω₀') (i : Ω →+* Ω')
    (hc : fn'.comp ψ.toRingHom = i.comp fn) {E F F' : Type} [AddCommGroup E] [Module Ω₀ E] [Module Ω₀' E]
    (hs : ∀ (a : Ω₀) (e : E), ψ a • e = a • e) [AddCommGroup F] [Module Ω F] [AddCommGroup F'] [Module Ω' F']
    (j₀ : E →+ F) (j : F →+ F') (hj : IsExtOver i j) {S : Type} {r : S → ℕ} (V : S → Submodule Ω₀ E)
    (V' : S → Submodule Ω₀' E) (hV : ∀ s e, e ∈ V' s ↔ e ∈ V s) (b : ∀ s, Fin (r s) → F) (d : ℕ)
    [FiniteDimensional i.fieldRange Ω']
    (h : letI := fn.toAlgebra; IsGenericFlag (Ω' := Ω) j₀ V b d) :
    letI := fn'.toAlgebra
    IsGenericFlag (Ω' := Ω') (j.comp j₀) V' (fun s k => j (b s k)) (Module.finrank i.fieldRange Ω' * d) := by
  letI := fn.toAlgebra
  letI := fn'.toAlgebra
  obtain ⟨c, u, hcV, hlin, hcj, hb, hd1, hup, hfl, hai, hd0, hfr⟩ := h
  have hsurj : ∀ a : Ω₀', ψ (ψ.symm a) = a := ψ.apply_symm_apply
  have hs' : ∀ (a : Ω₀') (e : E), a • e = ψ.symm a • e := fun a e => by rw [← hs, hsurj]
  have hcomp : ∀ a : Ω₀', fn' a = i (fn (ψ.symm a)) := fun a => by
    have := RingHom.congr_fun hc (ψ.symm a)
    simpa using this
  have hjs : ∀ (a : Ω) (e : F), j (a • e) = i a • j e := hj.1
  refine ⟨c, fun σ => (u σ).map i, fun σ => ⟨?_, ?_⟩, fun a e => ?_, fun σ => ?_, fun σ => ?_, fun σ k => ?_,
    fun σ l k hlk => ?_, fun σ s => ?_, ?_, ?_, ?_⟩
  · rw [linearIndependent_iff']
    intro t g hg x hx
    have := (linearIndependent_iff'.1 (hcV σ).1) t (fun q => ψ.symm (g q)) (by simpa [hs'] using hg) x hx
    simpa using this
  · ext e
    rw [hV, ← (hcV σ).2]
    constructor
    · intro he
      induction he using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul a x _ hx => rw [hs']; exact Submodule.smul_mem _ _ hx
    · intro he
      induction he using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact zero_mem _
      | add x y _ _ hx hy => exact add_mem hx hy
      | smul a x _ hx => rw [← hs]; exact Submodule.smul_mem _ _ hx
  · show j (j₀ (a • e)) = fn' a • j (j₀ e)
    rw [hs', hlin, hcomp]
    exact hjs _ _
  · exact hj.2 _ _ (hcj σ)
  · exact hj.2 _ _ (hb σ)
  · simp [hd1]
  · simp [hup σ l k hlk]
  · rw [show (fun k => ∑ l, ((u σ).map i) l k • (j.comp j₀) (c σ l)) =
        fun k => j (∑ l, u σ l k • j₀ (c σ l)) by
      funext k
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => (hjs _ _).symm]
    exact flagStep_map_eq hj.1 (hfl σ) s
  · exact hai.ringHom_of_comp_eq ψ i ψ.surjective i.injective hc
  · exact Nat.mul_pos Module.finrank_pos hd0
  · have := finrank_adjoin_pull fn fn' ψ i hc (fun q : Σ σ, Fin (r σ) × Fin (r σ) => u q.1 q.2.1 q.2.2)
    rw [hfr] at this
    exact this
end GlobalTheory.CompanionTheory.Ar.FlagPull
