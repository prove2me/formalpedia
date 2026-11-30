-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.fh_conj_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:04:39.973076+00:00
-- url     : https://prove2.me/submissions/ad3b2924-ab08-448b-9786-37ab2efc20a6

import Definitions.hex_f5.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCA
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a6.hex_08.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHCB
import Theorems.hex_80.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fh_decomp
import Theorems.hex_cc.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_HW_fh_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {k : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (τ : KG (fun _ : Fin k => true) →* unitary (H →L[ℂ] H))
  (dτ : Matrix (Fin k) (Fin k) ℂ →ₗ[ℂ] (H →L[ℂ] H))
  (hder : ∀ X, inK (fun _ : Fin k => true) X → ∀ γ : ℝ → KG (fun _ : Fin k => true),
    (∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • X)) →
      HasDerivAt (fun t => ((τ (γ t) : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) (dτ X) 0)
  (σ : Matrix (Fin k) (Fin k) ℂ → (H →L[ℂ] H))
  (hσ : ∀ g : KG (fun _ : Fin k => true), σ (toMK g) = ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
include hder
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (g : KG (fun _ : Fin k => true)) (Z : Matrix (Fin k) (Fin k) ℂ) :
    ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * dτ Z * star ((τ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
      dτ (toMK g * Z * star (toMK g)) := by
  obtain ⟨Z₁, Z₂, h1, h2, rfl⟩ := fh_decomp Z
  rw [map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, fh_conj τ dτ hder g h1,
    fh_conj τ dτ hder g h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, map_add,
    map_smul]
end ReciprocityTheory.ChartRestriction.DS.HW
