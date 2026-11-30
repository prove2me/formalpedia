-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ChartWRAux.measurePreserving_rho_reorder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:06:40.038208+00:00
-- url     : https://prove2.me/submissions/25d80bf1-2caa-4b65-8b65-17fd2c220130

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_6e.hex_0a.Def_Lemmata_CurryModusPonens_CurryMp
import Definitions.hex_78.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_ChartWRA
import Theorems.hex_15.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_ChartWRAux_mp_curry
import Theorems.hex_d7.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_ChartWRAux_mp_perm4
import Theorems.hex_8e.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_ChartWRAux_measurePreserving_second_reorder
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Set
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.ChartWRAux
variable {N : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.ChartWRAux.volTri
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.ChartWRAux.volUCo
namespace ReciprocityTheory.ChartRestriction.DS.ChartWRAux
theorem _root_.solution : MeasurePreserving (rho0 (N := N)) volume volume := by
  have h1 := mp_perm4 (volume : Measure (Fin N → ℝ)) (volume : Measure (Lo N → ℂ))
    (volume : Measure (Fin N → ℝ)) (volume : Measure (Up N → ℂ))
  have h2 := (measurePreserving_second_reorder (N := N)).prod (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Lo N ⊕ Up N => ℂ))
  have h3 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin N ⊕ (Lo N ⊕ Up N) => ℂ)
  have h4 := volume_measurePreserving_piCongrLeft (fun _ : Fin N × Fin N => ℂ) (idx N)
  have h5 := mp_curry (Fin N) (Fin N)
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))
end ReciprocityTheory.ChartRestriction.DS.ChartWRAux
