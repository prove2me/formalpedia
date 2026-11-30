-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.tmC_good_genSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:30:33.358258+00:00
-- url     : https://prove2.me/submissions/cead9aaa-57ae-468e-8836-8ecff0715ff5

import Definitions.hex_92.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmAContDiffMulLeft
import Definitions.hex_2d.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmDSingleMulVec
import Theorems.hex_e6.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmC_good_E
import Theorems.hex_11.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmC_good_V

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ContDiff InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mat k r → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin (2 * r + k + 1) → Fin (2 * r + k + 1) → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {lam : Fin (2 * r + k + 1) → ℝ}
    {V : Submodule ℂ D} {T : S7.KType ε (lowK ε lam)}
    {μ : Fin (2 * r + k + 1) → ℤ} {ι : V ≃ₗ[ℂ] T.V} (hμ : S7.IsMu lam μ)
    (hcoef : ∀ g ∈ UJset ε, ∀ v v' : V,
      ⟪((v' : D) : H), σ g ((v : D) : H)⟫_ℂ = ⟪ι v', S7.PsiM T μ g (ι v)⟫_ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (hdec : ∀ (wd : List (Fin (2 * r + k + 1) × Fin (2 * r + k + 1))) (v₁ v₂ : T.V), ∃ C : ℝ, ∀ g ∈ UJset ε,
      ‖Formalism.REAL.Eword ε wd (fun y => ⟪v₂, S7.PsiM T μ y v₁⟫_ℂ) g‖ ≤ C * frob g ^ (-a))
    {x₀ : Mat k r} (hx₀ : x₀ ∈ UJset ε) (w : V) {f : D} (hf : f ∈ genSub E V) :
    TmGood ε σ x₀ ((w : D) : H) a ((f : D) : H) := by
  have hle : genSub E V ≤ tmGoodSub ε σ D x₀ ((w : D) : H) a :=
    sInf_le ⟨fun v hv => tmC_good_V hμ hcoef ha hdec hx₀ w ⟨v, hv⟩,
      fun a' b' m hm => tmC_good_E hσ hD hx₀ _ hm a' b'⟩
  exact hle hf
end ReciprocityTheory.ChartRestriction.DS.Lap
