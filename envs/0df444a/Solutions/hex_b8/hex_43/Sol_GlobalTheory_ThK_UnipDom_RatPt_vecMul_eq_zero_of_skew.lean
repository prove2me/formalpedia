-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.RatPt.vecMul_eq_zero_of_skew
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:32:07.472112+00:00
-- url     : https://prove2.me/submissions/97bdaaf5-a90f-4bda-9874-a7afacda4257

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
theorem solution {σ : E →ₐ[F] E} {B : Base F E} {n r s : ℕ} {X : Spc F E n} (hX : X.IsSkew σ B r s)
    (v : Fin n → E) (hv : v ᵥ* X.J = 0) : v = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push_neg at h; exact hne (funext h)
  have hmem : ∀ k : E, k • v ∈ X.L := by
    intro k
    rw [hX.dual]
    intro z _ o
    have : fm σ X.J (k • v) z = 0 := by
      simp only [GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form, smul_dotProduct, Matrix.dotProduct_mulVec v, hv, zero_dotProduct, smul_zero]
    rw [this, mul_zero, map_zero]; exact isIntegral_zero
  haveI := hX.lat
  have hfg : X.L.FG := Submodule.IsLattice.fg (A := E)
  let π : (Fin n → E) →ₗ[𝓞 E] E := LinearMap.proj i
  have htop : X.L.map π = ⊤ := by
    rw [eq_top_iff]; intro e _
    refine ⟨(e / v i) • v, hmem _, ?_⟩
    simp [π, div_mul_cancel₀ _ hi]
  haveI : Module.Finite (𝓞 E) E := Module.finite_def.2 (htop ▸ hfg.map π)
  exact RingOfIntegers.not_isField E
    ((Algebra.IsIntegral.isField_iff_isField (IsFractionRing.injective (𝓞 E) E)).2 (Field.toIsField E))
