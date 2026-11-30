-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_add_neg_9af051e3d77d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:05:50.347781+00:00
-- url     : https://prove2.me/submissions/32a50ff4-cf93-40ed-b4a8-e77eff22968d

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull
import Definitions.hex_73.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListProductMass
import Definitions.hex_2e.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListProductMass
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_a1.hex_64.Thm_ReciprocityTheory_AnForm_M_maMeasureMono
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_c0.hex_8c.Thm_ReciprocityTheory_AnForm_M_pot_contDiffAt_two
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh mInt maMeasure isPotentialAdd
  isPotentialRsmul isPotential_ofFun isPshAdd maMeasureMono maMeasure_thm massIndep mIntegrableCont
  pot_contDiffAt_two)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
variable {D : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {A : FinHolAtlas D X} {P Q : LocPot X} (hQ : IsPotential A Q)
    (hP : IsPotential A P) (hle : LeviLe A Set.univ 1 P 1 Q) : IsPsh A (Q + P.rsmul (-1)) := by
  intro x j y hy w
  have hyQ : (A.chart j).symm y ∈ Q.U x := hy.2.1
  have hyP : (A.chart j).symm y ∈ P.U x := hy.2.2
  have hlev := hle x j y ⟨hy.1, ⟨⟨Set.mem_univ _, hyP⟩, hyQ⟩⟩ w
  have hadd := levi_add_smul (-1) (pot_contDiffAt_two hQ x j hy.1 hyQ)
    (pot_contDiffAt_two hP x j hy.1 hyP) w
  show 0 ≤ levi (fun z => (Q.φ x ∘ (A.chart j).symm) z + (-1) * (P.φ x ∘ (A.chart j).symm) z) y w
  rw [hadd]
  linarith
end GroundTheory.Heights₂.Heights.AnalyticLimit
