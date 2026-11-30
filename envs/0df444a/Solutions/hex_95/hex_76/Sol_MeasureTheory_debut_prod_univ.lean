-- Prove2me | solution 1 for MeasureTheory.debut_prod_univ
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:27:18.195481+00:00
-- url     : https://prove2.me/submissions/e3480254-b739-4b88-89e6-f4ad7c27afaf

import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Theorems.hex_30.hex_1d.Thm_MeasureTheory_debut_prod
open Filter
open scoped ENNReal NNReal Topology
open MeasureTheory
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
theorem solution [Preorder ι] [InfSet ι] (n : ι) (I : Set ι)
    [Decidable (Set.Ici n ∩ I).Nonempty] :
    debut (I ×ˢ (.univ : Set Ω)) n = fun _ ↦ if (Set.Ici n ∩ I).Nonempty then
      ((sInf (.Ici n ∩ I) : ι) : WithTop ι) else ⊤ := by simp
