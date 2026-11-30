-- Prove2me | solution 1 for GlobalTheory.Ker.DCos.mul_mem_latHat
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:43:58.486783+00:00
-- url     : https://prove2.me/submissions/a891099a-3eeb-4e04-b8a7-55c984c15c44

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
theorem _root_.solution {L : Set (Fin k → E)} {a : Af F} (ha : a ∈ intAf F)
    {u : Fin k → Af F ⊗[F] E} (hu : u ∈ latHat F E L) :
    (fun i => (a ⊗ₜ[F] (1 : E) : Af F ⊗[F] E) * u i) ∈ latHat F E L  := by
  refine AddSubgroup.closure_induction (p := fun u _ => (fun i => (a ⊗ₜ[F] (1 : E) : Af F ⊗[F] E) * u i) ∈ latHat F E L)
    ?_ ?_ ?_ ?_ hu
  · rintro y ⟨b, hb, x, hx, rfl⟩
    refine AddSubgroup.subset_closure ⟨a * b, fun v => by rw [map_mul]; exact mul_mem (ha v) (hb v), x, hx, ?_⟩
    funext i
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · have : (fun i => (a ⊗ₜ[F] (1 : E) : Af F ⊗[F] E) * (0 : Fin k → Af F ⊗[F] E) i) = 0 := by
      funext i; exact mul_zero _
    rw [this]; exact zero_mem _
  · intro u v _ _ hu hv
    have : (fun i => (a ⊗ₜ[F] (1 : E) : Af F ⊗[F] E) * (u + v) i)
        = (fun i => (a ⊗ₜ[F] (1 : E) : Af F ⊗[F] E) * u i) + fun i => (a ⊗ₜ[F] (1 : E) : Af F ⊗[F] E) * v i := by
      funext i; exact mul_add _ _ _
    rw [this]; exact add_mem hu hv
  · intro u _ hu
    have : (fun i => (a ⊗ₜ[F] (1 : E) : Af F ⊗[F] E) * (-u) i)
        = -fun i => (a ⊗ₜ[F] (1 : E) : Af F ⊗[F] E) * u i := by
      funext i; exact mul_neg _ _
    rw [this]; exact neg_mem hu

