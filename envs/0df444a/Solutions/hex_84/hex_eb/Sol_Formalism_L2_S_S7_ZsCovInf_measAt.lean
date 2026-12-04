-- Prove2me | solution 1 for Formalism.L2.S.S7.ZsCovInf.measAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:02.361851+00:00
-- url     : https://prove2.me/submissions/0aefb67a-d48a-49c0-985d-d2f1db46851b

import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_19.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovInf
import Theorems.hex_1a.hex_c3.Thm_Formalism_L2_S_S7_ZsCovInf_map_conj_muG
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_46.hex_ae.Thm_PI_UnitaryGroupMassFormula_CdHaarScale_Main_tie_set


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovInf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (fr : Formalism.IndefR.Eqv.UI.Frames D V) {P Q : ℕ}
namespace Formalism.L2.S.S7.ZsCovInf
theorem _root_.solution (hcd : cdScaleTie D) {n : ℕ} {ε : Fin n → Bool} (e : Fin P ⊕ Fin Q ≃ Fin n)
    (h1 : ∀ i, ε (e (Sum.inl i)) = true) (h2 : ∀ j, ε (e (Sum.inr j)) = false) (c : Formalism.REAL.UJ ε)
    (B : Set (UpqT P Q)) (hB : MeasurableSet B) :
    ((D.s.cdScale n ε : ENNReal) • Formalism.REAL.muG ε)
        ((fun g => c * g * c⁻¹) ⁻¹' (PI.UnitaryGroupMassFormula.CdHaarScale.Main.phi e h1 h2 '' B)) = D.cd.cd P Q B := by
  have hS : MeasurableSet (PI.UnitaryGroupMassFormula.CdHaarScale.Main.phi e h1 h2 '' B) :=
    (PI.UnitaryGroupMassFormula.CdHaarScale.Main.phi e h1 h2).toHomeomorph.measurableEmbedding.measurableSet_image.2 hB
  have hcm : Measurable (fun g : Formalism.REAL.UJ ε => c * g * c⁻¹) := (measurable_const_mul c).mul_const c⁻¹
  rw [Measure.smul_apply, ← Measure.map_apply hcm hS, map_conj_muG, ← Measure.smul_apply]
  rw [hcd n ε P Q e h1 h2 _ hS]
  have ht := PI.UnitaryGroupMassFormula.CdHaarScale.Main.tie_set e h1 h2 (PI.UnitaryGroupMassFormula.CdHaarScale.Main.phi e h1 h2 '' B)
  rw [Set.preimage_image_eq _ (PI.UnitaryGroupMassFormula.CdHaarScale.Main.phi e h1 h2).injective] at ht
  exact congrArg (D.cd.cd P Q) ht
end Formalism.L2.S.S7.ZsCovInf
