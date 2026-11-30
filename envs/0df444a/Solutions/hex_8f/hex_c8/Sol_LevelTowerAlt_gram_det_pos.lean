-- Prove2me | solution 1 for LevelTowerAlt.gram_det_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:46:20.066536+00:00
-- url     : https://prove2.me/submissions/0107e3e2-9605-4dc6-afdd-b5201698f6ac

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace LevelTowerAlt
section Index
variable {E : Type} [Field E] [NumberField E] {M N : Type} [AddCommGroup M] [Module (𝓞 E) M] [AddCommGroup N]
  [Module (𝓞 E) N]
end Index
section Riem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
private theorem gram_eq_transpose_of_mul_Hm {r : ℕ} (u : Fin r → Fin g → ℂ) :
    R.gram u = (Matrix.of u * R.Hm * (Matrix.of u)ᴴ)ᵀ := by
  ext a b
  simp [RiemLat.gram, RiemLat.ip, Matrix.mul_apply, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
end Riem
end LevelTowerAlt
end
end

set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate ComplexOrder
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {Ψ : Type} [Fintype Ψ] (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution {r : ℕ} {u : Fin r → Fin g → ℂ} (hu : LinearIndependent ℂ u) : 0 < (R.gram u).det.re := by
  have hHm : R.Hm.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨R.herm, fun x hx => ?_⟩
    have h1 := R.pos (star x) (by simpa using hx)
    rw [star_star] at h1
    have h2 := R.herm.im_star_dotProduct_mulVec_self x
    exact Complex.pos_iff.2 ⟨h1, by rw [eq_comm]; simpa using h2⟩
  have hB : Function.Injective ((Matrix.of u)ᴴ).mulVec := by
    intro y z hyz
    have hk : (Matrix.of u)ᴴ *ᵥ (y - z) = 0 := by rw [Matrix.mulVec_sub, hyz, sub_self]
    have hsum : ∑ a, star ((y - z) a) • u a = 0 := by
      funext i
      have hi := congrArg star (congrFun hk i)
      simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, mul_comm] using hi
    have h0 := Fintype.linearIndependent_iff.1 hu _ hsum
    have ht : y - z = 0 := funext fun a => star_eq_zero.1 (h0 a)
    exact sub_eq_zero.1 ht
  have hM := hHm.conjTranspose_mul_mul_same hB
  rw [Matrix.conjTranspose_conjTranspose] at hM
  rw [gram_eq_transpose_of_mul_Hm, Matrix.det_transpose]
  exact (Complex.pos_iff.1 hM.det_pos).1
end LevelTowerAlt
