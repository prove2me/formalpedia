-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_gB_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:28:52.358239+00:00
-- url     : https://prove2.me/submissions/04df8d7d-b497-4c0a-9652-524c1a5e6ebf

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SupRatioLeOfPhaseZero
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_9c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelD
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E} {DF : ℕ} {P : Par X DF}
  {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution [IsCMField E] (K : Submodule ℝ (Vsp X.dim)) : Col.gB K ≤ X.gA := by
  have h1 : Col.gB K ≤ Module.finrank ℂ (Vsp X.dim) := Submodule.finrank_le _
  have h2 : Module.finrank ℂ (Vsp X.dim) = ∑ τ, X.dim τ := by
    simp [Vsp, Idx, finrank_euclideanSpace, Fintype.card_sigma]
  have hinv : Function.Involutive (NumberField.ComplexEmbedding.conjugate : (E →+* ℂ) → (E →+* ℂ)) :=
    fun τ => RingHom.ext fun x => by simp [NumberField.ComplexEmbedding.conjugate_coe_eq]
  have hs : ∑ τ, X.dim (NumberField.ComplexEmbedding.conjugate τ) = ∑ τ, X.dim τ :=
    Fintype.sum_bijective _ hinv.bijective _ _ fun τ => rfl
  have h3 : 2 * ∑ τ, X.dim τ = Module.finrank ℚ E * X.r := by
    calc 2 * ∑ τ, X.dim τ = ∑ τ, (X.dim τ + X.dim (NumberField.ComplexEmbedding.conjugate τ)) := by
          rw [Finset.sum_add_distrib, hs]; ring
      _ = ∑ _τ : E →+* ℂ, X.r := Finset.sum_congr rfl fun τ _ => X.dim_conj τ
      _ = Fintype.card (E →+* ℂ) * X.r := by simp
      _ = Module.finrank ℚ E * X.r := by rw [NumberField.Embeddings.card]
  have hev : 2 ∣ Module.finrank ℚ E := by
    have hn := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (K := E)
    have hz := NumberField.IsTotallyComplex.nrRealPlaces_eq_zero (K := E)
    first
      | (rw [← hn, hz]; simp)
      | (rw [← hn]; unfold NumberField.InfinitePlace.nrRealPlaces at hz; rw [hz]; simp)
      | (rw [← hn]; simp only [NumberField.InfinitePlace.nrRealPlaces] at hz; simp [hz])
      | omega
  obtain ⟨k, hk⟩ := hev
  have h4 : ∑ τ, X.dim τ = k * X.r := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
    rw [h3, hk, mul_assoc]
  show Col.gB K ≤ PT.f E * X.r
  have hf : PT.f E = k := by
    show Module.finrank ℚ E / 2 = k
    rw [hk]; omega
  rw [hf, ← h4, ← h2]
  exact h1
end ReciprocityTheory.ChartRestriction.G.I2
