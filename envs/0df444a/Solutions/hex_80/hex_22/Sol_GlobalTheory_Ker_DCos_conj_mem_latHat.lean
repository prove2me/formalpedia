-- Prove2me | solution 1 for GlobalTheory.Ker.DCos.conj_mem_latHat
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:43:59.490805+00:00
-- url     : https://prove2.me/submissions/f84176cc-3dd3-4a8d-ad8b-ab470f31e520

import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.DCos
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.DCos
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {k : ℕ}
theorem _root_.solution [NumberField E] (σ : E →ₐ[F] E) {u : Fin k → Af F ⊗[F] E}
    (hu : u ∈ latHat F E (stdL E k : Set (Fin k → E))) :
    (fun i => sigR (Af F) σ (u i)) ∈ latHat F E (stdL E k : Set (Fin k → E))  := by
  have hs : ∀ x ∈ stdL E k, (fun i => σ (x i)) ∈ stdL E k := by
    intro x hx
    unfold GlobalTheory.SW.stdL at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      refine Submodule.subset_span ⟨j, ?_⟩
      funext i
      show (Pi.single j 1 : Fin k → E) i = σ ((Pi.single j 1 : Fin k → E) i)
      by_cases h : i = j
      · subst h; rw [Pi.single_eq_same, map_one]
      · rw [Pi.single_eq_of_ne h, map_zero]
    | zero =>
      have : (fun i => σ ((0 : Fin k → E) i)) = 0 := by funext i; exact map_zero _
      rw [this]; exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      have : (fun i => σ ((y + z) i)) = (fun i => σ (y i)) + fun i => σ (z i) := by funext i; exact map_add _ _ _
      rw [this]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      have hr : IsIntegral ℤ (σ (r : E)) := by
        have h1 : IsIntegral ℤ (r : E) := r.2
        exact h1.map (σ.toRingHom.toIntAlgHom)
      have : (fun i => σ ((r • y) i)) = (⟨σ (r : E), hr⟩ : 𝓞 E) • fun i => σ (y i) := by
        funext i
        show σ ((r : E) * y i) = σ (r : E) * σ (y i)
        exact map_mul _ _ _
      rw [this]; exact Submodule.smul_mem _ _ hy
  refine AddSubgroup.closure_induction (p := fun u _ => (fun i => sigR (Af F) σ (u i)) ∈ latHat F E (stdL E k : Set (Fin k → E)))
    ?_ ?_ ?_ ?_ hu
  · rintro y ⟨b, hb, x, hx, rfl⟩
    refine AddSubgroup.subset_closure ⟨b, hb, fun i => σ (x i), hs x hx, ?_⟩
    funext i
    exact Algebra.TensorProduct.map_tmul _ _ _ _
  · have : (fun i => sigR (Af F) σ ((0 : Fin k → Af F ⊗[F] E) i)) = 0 := by funext i; exact map_zero _
    rw [this]; exact zero_mem _
  · intro u v _ _ hu hv
    have : (fun i => sigR (Af F) σ ((u + v) i)) = (fun i => sigR (Af F) σ (u i)) + fun i => sigR (Af F) σ (v i) := by
      funext i; exact map_add _ _ _
    rw [this]; exact add_mem hu hv
  · intro u _ hu
    have : (fun i => sigR (Af F) σ ((-u) i)) = -fun i => sigR (Af F) σ (u i) := by funext i; exact map_neg _ _
    rw [this]; exact neg_mem hu

