-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA.exists_smooth_convolution_fixing_lowest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:40:46.811159+00:00
-- url     : https://prove2.me/submissions/4c5a41f0-e8c1-4fb4-bd89-2724896c1fad

import Definitions.hex_68.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamLeOfKTypes
import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_33.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDerivA
import Theorems.hex_60.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDerivA_cdom_antisymm
import Theorems.hex_1a.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_cdom_antisymm
import Theorems.hex_72.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_le_of_kTypes
import Theorems.hex_93.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_lowK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA
theorem _root_.solution (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) {v₀ : T.V} (hv₀ : v₀ ≠ 0) :
    ∃ α : Matrix (Fin n) (Fin n) ℂ → ℂ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧
      ∀ w ∈ lowKSubLam ε Ψ v₀, opConv ε (sigLam ε Ψ v₀) α w = w := by
  have hlow := sigLam_lowK hgap hP hv₀
  have hW := hlow.1
  have hfull : ∀ (μ' : Fin n → ℝ) (S : Submodule ℂ (Hlam ε Ψ v₀)),
      Formalism.MainNotions.S.IsKTypeOf ε (sigLam ε Ψ v₀) μ' S →
        (∃ S' ≤ lowKSubLam ε Ψ v₀, Formalism.MainNotions.S.IsKTypeOf ε (sigLam ε Ψ v₀) μ' S') → S ≤ lowKSubLam ε Ψ v₀ := by
    intro μ' S hS ⟨S', hS'W, hS'⟩
    have hne : S' ≠ ⊥ := by
      obtain ⟨v, hv, hv0, -⟩ := hS'.2.2.2.1
      intro hb
      rw [hb] at hv
      exact hv0 ((Submodule.mem_bot ℂ).1 hv)
    have hS'eq : S' = lowKSubLam ε Ψ v₀ := (hW.2.2.1 S' hS'W hS'.2.1).resolve_left hne
    obtain ⟨u, hu, hu0, huw⟩ := hW.2.2.2.1
    obtain ⟨v, hv, hv0, hvw⟩ := hS'.2.2.2.1
    have c1 := hS'.2.2.2.2 _ u (by rw [hS'eq]; exact hu) hu0 huw
    have c2 := hW.2.2.2.2 _ v (by rw [← hS'eq]; exact hv) hv0 hvw
    have hμ : μ' = Formalism.QuantumDeterminants.lowK ε lam := cdom_antisymm c2 c1
    subst hμ
    exact (hlow.2 S hS).le
  have hsum : lowKSubLam ε Ψ v₀ ≤
      sSup {S : Submodule ℂ (Hlam ε Ψ v₀) | ∃ μ', Formalism.MainNotions.S.IsKTypeOf ε (sigLam ε Ψ v₀) μ' S} :=
    le_sSup ⟨_, hW⟩
  obtain ⟨α, h1, h2, -, -, h5⟩ := sigLam_le_of_kTypes hgap hP hv₀ (lowKSubLam ε Ψ v₀) hW.1 hfull hsum Set.univ
    isOpen_univ (Set.mem_univ _)
  exact ⟨α, h1, h2, h5⟩
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA
