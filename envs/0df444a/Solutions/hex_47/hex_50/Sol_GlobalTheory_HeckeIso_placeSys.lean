-- Prove2me | solution 1 for GlobalTheory.HeckeIso.placeSys
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:21:34.804973+00:00
-- url     : https://prove2.me/submissions/a683b7df-0f3a-49ea-97e5-a81ce6c25af1

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_2d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteOfTrivOutside
import Definitions.hex_e8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GraphOfFixedGraph
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_42.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivariantIsoOfTranslationStableGraphStatement
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicUnitaryEqMulTrivOutsidePlaceAndAtPlaStatement
import Definitions.hex_d9.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalMemUnitaryGroupAntidiagonalStatement
import Definitions.hex_58.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalStdLatticeStabilizerMemMaxCompactStatement
import Definitions.hex_1d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertDatumLocalEqStatement
import Definitions.hex_06.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalInjectiveOnTrivOutsideStatement
import Definitions.hex_66.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertHeckeOperatorLevelIndependentStatement
import Definitions.hex_2d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDoubleCosetOperatorEqInertHeckeOperatorStatement
import Definitions.hex_d5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfIsoSplitPlaceComponentsStatement
import Definitions.hex_3f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicGLInductionOverPlacesStatement
import Definitions.hex_8e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruenceSplitTrivOutsideAndAtPlaceStatement
import Definitions.hex_b7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDoubleCosetCommutingMapPrincipalCongruenceStatement
import Definitions.hex_9b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilatorsStatement
import Definitions.hex_7f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraicModularFormsHeckeModulesIsoAllPlaces
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_InertSph_commute_of_trivOutside
import Theorems.hex_70.hex_aa.Thm_GlobalTheory_T_finiteAdelicGL_induction_over_places
import Theorems.hex_b0.hex_28.Thm_GlobalTheory_T_finiteAdelicUnitary_eq_mul_trivOutside_place_and_at_place
import Theorems.hex_97.hex_dc.Thm_GlobalTheory_T_principalCongruence_split_trivOutside_and_at_place

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.HeckeIso
variable (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ)
theorem solution {N : ℕ} (hN : 0 < N) :
    PlaceSys (GlobalTheory.InertSph.Gv L n) (Gaway L n) (GlobalTheory.IsotOrth.congSub L n N) := by
  exact {
    comm := fun v x hx y hy => (GlobalTheory.InertSph.commute_of_trivOutside v x y hx hy).eq
    le := fun v w hvw x hx u hu => hx u (by
      have : u = v := by simpa using hu
      subst this
      simpa using hvw)
    dec := fun v g => by
      obtain ⟨x, y, hx, hy, e⟩ := GlobalTheory.T.finiteAdelicUnitary_eq_mul_trivOutside_place_and_at_place L n v g
      exact ⟨x, hx, y, hy, e⟩
    decJ := fun v k hk => by
      obtain ⟨x, y, hx, hy, cx, cy, e⟩ := GlobalTheory.T.principalCongruence_split_trivOutside_and_at_place L n N v k hk
      exact ⟨x, ⟨hx, cx⟩, y, ⟨hy, cy⟩, e⟩
    ind := fun p h1 h2 => GlobalTheory.T.finiteAdelicGL_induction_over_places L n N hN p h1 (fun v x y hx hy => h2 v x hx y hy) }
