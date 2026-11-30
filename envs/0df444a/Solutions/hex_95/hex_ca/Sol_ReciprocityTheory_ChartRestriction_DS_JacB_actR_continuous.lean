-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.JacB.actR_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:27:46.147136+00:00
-- url     : https://prove2.me/submissions/c7e7f2bf-1997-4788-b205-0997e9dc27f6

import Definitions.hex_7c.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarAct
import Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
import Definitions.hex_80.hex_8b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBaseA
import Theorems.hex_45.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_contDiff_exp_alg
import Theorems.hex_b3.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_pmat_contDiff
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_06.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_actR_spec
import Theorems.hex_d0.hex_4f.Thm_ReciprocityTheory_ChartRestriction_DS_polarM_isClosedEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.JacB
variable {n : ℕ}
open scoped Matrix.Norms.Operator
namespace ReciprocityTheory.ChartRestriction.DS.JacB
theorem _root_.solution {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    Continuous (actR (ε := ε) g) := by
  choose k hk using actR_spec hg
  have h1 : Continuous (fun z => (k z, actR g z)) := by
    rw [(polarM_isClosedEmbedding ε).isEmbedding.continuous_iff]
    have h2 : (polarM ∘ fun z => (k z, actR g z)) = fun z => NormedSpace.exp (pmat z) * g := by
      funext z; exact (hk z).symm
    rw [h2]
    exact ((contDiff_exp_alg.comp (pmat_contDiff ε)).mul contDiff_const).continuous
  exact continuous_snd.comp h1
end ReciprocityTheory.ChartRestriction.DS.JacB
