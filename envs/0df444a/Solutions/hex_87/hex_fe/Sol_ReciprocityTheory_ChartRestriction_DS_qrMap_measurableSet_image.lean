-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.qrMap_measurableSet_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:27:49.589617+00:00
-- url     : https://prove2.me/submissions/094bcfaf-cf9b-4823-aaef-6b3f93a39393

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_d9.hex_91.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QrMapMeasurableSetImage
import Theorems.hex_a3.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_Jm_one
import Theorems.hex_bf.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_unitary
import Theorems.hex_cf.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_qrMap_continuous
import Theorems.hex_83.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_qrMap_injOn
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Finset Matrix MeasureTheory InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
private theorem qrMap_measurableSet_image_lemma (N : ℕ) : PolishSpace (UNgrp N) := by
  obtain ⟨C, hC, hmem⟩ : ∃ C : Set (Fin N → Fin N → ℂ), IsClosed C ∧
      ∀ Z, Z ∈ C ↔ (Matrix.of Z)ᴴ * Matrix.of Z = 1 :=
    ⟨{Z | (Matrix.of Z)ᴴ * Matrix.of Z = 1},
      isClosed_eq ((continuous_id : Continuous fun Z : Fin N → Fin N → ℂ => Matrix.of Z).matrix_conjTranspose.matrix_mul
        (continuous_id : Continuous fun Z : Fin N → Fin N → ℂ => Matrix.of Z)) continuous_const,
      fun Z => Iff.rfl⟩
  haveI : PolishSpace C := hC.polishSpace
  have hCt : Continuous (fun Z : C => (Z : Fin N → Fin N → ℂ)) := continuous_subtype_val
  let e : UNgrp N ≃ₜ C :=
    { toFun := fun k => ⟨Matrix.of.symm (toM k), (hmem _).2 (qrA_unitary k)⟩
      invFun := fun Z => ⟨⟨Matrix.of Z.1, (Matrix.of Z.1)ᴴ, mul_eq_one_comm.1 ((hmem _).1 Z.2),
          (hmem _).1 Z.2⟩, by
        show (Matrix.of Z.1)ᴴ * Jm (fun _ : Fin N => true) * Matrix.of Z.1 = Jm (fun _ : Fin N => true)
        rw [qrA_Jm_one, Matrix.mul_one]
        exact (hmem _).1 Z.2⟩
      left_inv := fun k => Subtype.ext (Units.ext rfl)
      right_inv := fun Z => rfl
      continuous_toFun := continuous_induced_rng.2
        (Units.continuous_val.comp continuous_subtype_val :
          Continuous fun k : UNgrp N => ((k : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))
      continuous_invFun := continuous_induced_rng.2 (Units.continuous_iff.2
        ⟨hCt, hCt.matrix_conjTranspose⟩) }
  exact e.isClosedEmbedding.polishSpace
end ReciprocityTheory.ChartRestriction.DS
end
end

set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (S : Set (UNgrp N × TriCo N)) (hS : MeasurableSet S)
    (hS0 : S ⊆ Set.univ ×ˢ triPos N) : MeasurableSet (qrMap '' S) := by
  haveI : PolishSpace (UNgrp N) := qrMap_measurableSet_image_lemma N
  exact hS.image_of_continuousOn_injOn qrMap_continuous.continuousOn (qrMap_injOn.mono hS0)
end ReciprocityTheory.ChartRestriction.DS
