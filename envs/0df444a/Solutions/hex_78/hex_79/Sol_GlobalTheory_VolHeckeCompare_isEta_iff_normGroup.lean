-- Prove2me | solution 1 for GlobalTheory.VolHeckeCompare.isEta_iff_normGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:59:29.281701+00:00
-- url     : https://prove2.me/submissions/152ee10b-c3c2-48ca-bcb1-6515610cb7c6

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnitaryVolumePairs
import Definitions.hex_42.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroupStatement
import Definitions.hex_26.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariantStatement
import Definitions.hex_e6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHyperbolicCompletionStatement
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FinrankAddTwoMulOfHyperbolicPairsStatement
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebraStatement
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOneStatement
import Definitions.hex_02.hex_51.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIdeleNotMulNormStatement
import Definitions.hex_e1.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsInfEmbUnique
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Theorems.hex_42.hex_bb.Thm_GlobalTheory_VolHeckeCompare_normGroup_eq
import Theorems.hex_37.hex_e3.Thm_GlobalTheory_VolHeckeCompare_isOpen_normGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.VolHeckeCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolHeckeCompare
theorem _root_.solution (D : D7) (η : (AF D.host.F)ˣ →* Circle) :
    IsEta D η ↔ UnitaryVolumePairs.normGroup D ≤ η.ker ∧ η ≠ 1 := by
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    refine ⟨?_, h3⟩
    rw [normGroup_eq]
    refine sup_le ?_ ?_
    · rintro _ ⟨a, rfl⟩; exact h1 a
    · rintro _ ⟨a, rfl⟩; exact h2 a
  · rintro ⟨h, h3⟩
    refine ⟨?_, fun a => h ?_, fun x => h ?_, h3⟩
    · refine continuous_of_continuousAt_one η ?_
      refine (continuousAt_const (y := (1 : Circle))).congr ?_
      filter_upwards [(isOpen_normGroup D).mem_nhds (one_mem _)] with a ha
      exact (h ha).symm
    · rw [normGroup_eq]; exact Subgroup.mem_sup_left ⟨a, rfl⟩
    · rw [normGroup_eq]; exact Subgroup.mem_sup_right ⟨x, rfl⟩
end GlobalTheory.VolHeckeCompare
