-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.mp_Amap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:42:17.486022+00:00
-- url     : https://prove2.me/submissions/ae114da7-f145-4ace-a12b-06b380d81340

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_81.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQA
import Theorems.hex_40.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_mp_sgc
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
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
theorem _root_.solution (ε : Fin n → Bool) : MeasurePreserving (Amap ε) volume volume := by
  have hP := volume_measurePreserving_piCongrLeft (fun _ : Fin n × Fin n => ℂ) (idx ε)
  have hT1 := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : Fin n ⊕ (Qp ε ⊕ Qp ε) => (volume : Measure ℂ))
  have hT2 := (MeasurePreserving.id (volume : Measure (Fin n → ℂ))).prod
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Qp ε ⊕ Qp ε => (volume : Measure ℂ)))
  have hT3 := (MeasurePreserving.id (volume : Measure (Fin n → ℂ))).prod
    ((MeasurePreserving.id (Measure.pi fun _ : Qp ε => (volume : Measure ℂ))).prod
      (measurePreserving_pi (fun _ : Qp ε => (volume : Measure ℂ)) (fun _ => volume)
        (fun q => mp_sgc q)))
  have hT4 := (MeasurePreserving.id (volume : Measure (Fin n → ℂ))).prod
    (measurePreserving_arrowProdEquivProdArrow ℂ ℂ (Qp ε) (fun _ => (volume : Measure ℂ))
      (fun _ => (volume : Measure ℂ)))
  have hT5 := (MeasurePreserving.id (volume : Measure (Fin n → ℂ))).prod
    (measurePreserving_pi (fun _ : Qp ε => (Measure.pi fun _ : Fin 2 => (volume : Measure ℂ)))
      (fun _ => (volume : Measure ℂ).prod (volume : Measure ℂ))
      (fun _ => measurePreserving_piFinTwo (fun _ => (volume : Measure ℂ))))
  exact hP.comp (hT1.comp (hT2.comp (hT3.comp (hT4.comp hT5))))
end ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
