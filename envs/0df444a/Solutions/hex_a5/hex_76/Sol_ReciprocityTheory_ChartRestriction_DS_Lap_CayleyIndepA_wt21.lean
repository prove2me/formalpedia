-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA.wt21
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:42:05.539591+00:00
-- url     : https://prove2.me/submissions/3cf2a012-6bf9-46d8-9d57-a01f53b35792

import Definitions.hex_57.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NonvanishingHypotheses
import Definitions.hex_52.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndepA
import Theorems.hex_53.hex_e2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_kset_uj
import Theorems.hex_f3.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_ab_cancel
import Theorems.hex_8f.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_conj_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (σ₁ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) {a b : Matrix (Fin n) (Fin n) ℂ}
  (hrep : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ₁)
  (hab : a * b = 1) (hba : b * a = 1) (ha : a ∈ Formalism.REAL.Kset ε) (hb : b ∈ Formalism.REAL.Kset ε)
include hrep hab ha hb
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
theorem _root_.solution {μ : Fin n → ℝ} {v : H} (h : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) (fun g => σ₁ (b * g * a)) μ v) :
    Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) σ₁ μ (σ₁ a v) := by
  intro θ hθ
  have e := congrArg (fun y => σ₁ a y) ((conj_apply σ₁ hrep ha hb (kset_uj hθ) v).symm.trans (h θ hθ))
  rw [ab_cancel σ₁ hrep hab ha hb, map_smul] at e
  exact e
end ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
