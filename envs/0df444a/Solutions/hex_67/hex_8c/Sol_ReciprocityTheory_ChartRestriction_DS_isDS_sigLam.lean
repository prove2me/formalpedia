-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.isDS_sigLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:47:28.896493+00:00
-- url     : https://prove2.me/submissions/695e4c9d-e058-4179-bab8-9409c09548ff

import Definitions.hex_55.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamMemLpOfNe
import Definitions.hex_21.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsDSSigLam
import Theorems.hex_22.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_Hlam_nontrivial
import Theorems.hex_18.hex_42.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_irred
import Theorems.hex_57.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_isURepOn
import Theorems.hex_ee.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_kType_bounds
import Theorems.hex_93.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_lowK
import Theorems.hex_13.hex_a6.Thm_ReciprocityTheory_ChartRestriction_DS_sqInt_sigLam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) : Formalism.MainNotions.S.IsDS ε lam (sigLam ε Ψ v₀) := by
  refine ⟨inferInstance, Hlam_nontrivial hgap hP hv₀, sigLam_isURepOn hgap hP hv₀, sigLam_irred hgap hP hv₀,
    sqInt_sigLam hgap hP hv₀, ⟨_, (sigLam_lowK hgap hP hv₀).1⟩, ?_⟩
  intro μ S hS
  exact (sigLam_kType_bounds hgap hP hv₀ S hS).1
end ReciprocityTheory.ChartRestriction.DS
