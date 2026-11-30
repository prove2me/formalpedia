-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedExcExample_dualIdeal_eq_bot_208835b84bed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:07:47.789696+00:00
-- url     : https://prove2.me/submissions/cb86deca-4e32-4a8d-bdce-dec096633fff

import Mathlib
import Definitions.hex_fe.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedGraph
import Definitions.hex_59.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedDegree
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Theorems.hex_3c.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_DualEmbeddingBijective_injective_fef0528528f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.DualStackedExcExample
open DualTopSimpleSubExample
namespace GroundTheory.Heights₂.Heights.DualStackedExcExample
theorem _root_.solution {F : HermLattice ℚ 1} {T : Type} [Fintype T] [Subsingleton T] (t₀ : T)
    (b : Module.Basis T ℤ (dualLattice F)) : dualIdeal b = ⊥ := by
  set c : ℚ := (b t₀ : Fin 1 → ℚ) 0 with hc
  have hc0 : c ≠ 0 := by
    intro h0
    apply b.ne_zero t₀
    apply Subtype.ext
    funext j
    fin_cases j
    simpa using h0
  let φ : MRing (dualBlocks T) →ₐ[ℤ] MvPolynomial (Fin 1) ℚ := aeval fun _ => C c * X 0
  let ψ : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) ℚ := aeval fun _ => C c⁻¹ * X 0
  have hcomp : ψ.toRingHom.comp φ.toRingHom =
      (map (Int.castRingHom ℚ)).comp (rename fun _ : (Σ _ : Unit, T) => (0 : Fin 1)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp
    · intro p
      simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, AlgHom.coe_toRingHom, φ, ψ, aeval_X, map_mul,
        aeval_C, rename_X, map_X, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
  have hinj : Function.Injective φ := by
    have h2 : Function.Injective
        ((map (Int.castRingHom ℚ)).comp (rename fun _ : (Σ _ : Unit, T) => (0 : Fin 1)).toRingHom) :=
      (map_injective _ Int.cast_injective).comp (rename_injective _ fun x y _ => by
        obtain ⟨⟨⟩, s⟩ := x
        obtain ⟨⟨⟩, s'⟩ := y
        rw [Subsingleton.elim s s'])
    rw [← hcomp, RingHom.coe_comp] at h2
    exact Function.Injective.of_comp h2
  have hev : ∀ f : MRing (dualBlocks T),
      MvPolynomial.eval (fun _ : Unit => (1 : ProjField ℚ 1)) (mConeMap (dualLatticeCoord b) f) =
        algebraMap (MvPolynomial (Fin 1) ℚ) (ProjField ℚ 1) (φ f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C n => simp [mConeMap, φ]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p q hp =>
      have hq : q.2 = t₀ := Subsingleton.elim _ _
      simp only [map_mul, hp]
      congr 1
      simp [mConeMap, φ, dualLatticeCoord, hq, hc]
  rw [dualIdeal, mCoordIdeal, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  apply hinj
  rw [map_zero]
  apply IsFractionRing.injective (MvPolynomial (Fin 1) ℚ) (ProjField ℚ 1)
  rw [map_zero, ← hev, RingHom.mem_ker.mp hf, map_zero]
end GroundTheory.Heights₂.Heights.DualStackedExcExample
