-- Prove2me | solution 1 for Bl.general_b_fact_left_alt.goal1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T13:38:44.252689+00:00
-- url     : https://prove2.me/submissions/d21d62a2-c2bb-438d-a1b6-773bcb300431

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_c4.hex_2e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SArith
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_28.hex_e3.Def_Formalism_LocalRingCardinality_DataSpaces
import Definitions.hex_29.hex_9d.Def_Formalism_LocalRingCardinality_DataCoeff
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_99.hex_bd.Def_Formalism_LocalRingCardinality_DataKernels
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_74.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DataS
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_34.hex_b0.Def_Formalism_FrobeniusOrbits_DiscrMaximalRealCyclotomic
import Definitions.hex_48.hex_6b.Def_Formalism_FrobeniusOrbits_HostOrbitsPlaces
import Definitions.hex_03.hex_14.Def_Formalism_FrobeniusOrbits_HostDiffSupport
import Definitions.hex_b3.hex_f6.Def_Formalism_FrobeniusOrbits_HostThickExists
import Definitions.hex_ba.hex_8c.Def_Formalism_FrobeniusOrbits_HostOrbitCountSg
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_b8.hex_6b.Def_Formalism_CoboundaryTransfers_Statement
import Definitions.hex_fd.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_RealCyclotomicSubfield
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_0b.hex_ce.Def_Formalism_TameInertiaTowers_FinalGroup
import Definitions.hex_21.hex_8a.Def_Formalism_TameInertiaTowers_CentralOrderTwo_Galois
import Definitions.hex_34.hex_7c.Def_Formalism_TameInertiaTowers_CentralOrderTwo_ConjEqInvOfPowEqOne
import Definitions.hex_26.hex_9f.Def_Lemmata_GeneralBFactLeftAlt_Imports

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Bl Bl.general_b_fact_left_alt
namespace Bl.general_b_fact_left_alt
theorem _root_.solution :
  ∀ {E : Type} [inst : Field.{0} E] [inst_1 : NumberField.{0} E] [inst_2 : StarRing.{0} E] {S : Formalism.BasicNotions.HSpace E}
  (Λ : Submodule.{0, 0} (NumberField.RingOfIntegers.{0} E) S.V),
  Submodule.IsLattice.{0, 0, 0} E Λ →
    ∀ (v : S.V),
      Exists.{1} fun (c : NumberField.RingOfIntegers.{0} E) ↦
        And (Ne.{1} c 0) (Membership.mem.{0, 0} Λ (HSMul.hSMul.{0, 0, 0} c v)) := by
  intro E _ _ _ S Λ hΛ v
  have hv : v ∈ Submodule.span E (Λ : Set S.V) := by
    rw [hΛ.span_eq_top]; trivial
  obtain ⟨y, hy, z, rfl⟩ :=
    (IsLocalization.mem_span_iff (R := NumberField.RingOfIntegers E)
      (M := nonZeroDivisors (NumberField.RingOfIntegers E)) (S := E)).mp hv
  rw [Submodule.span_eq] at hy
  refine ⟨z, nonZeroDivisors.coe_ne_zero z, ?_⟩
  rw [← IsScalarTower.algebraMap_smul E (z : NumberField.RingOfIntegers E), smul_smul,
    IsLocalization.mk'_spec', map_one, one_smul]
  exact hy
end Bl.general_b_fact_left_alt
