-- Prove2me | solution 1 for GlobalTheory.T.exists_trivOutside_inertDatum_local_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:47:52.163569+00:00
-- url     : https://prove2.me/submissions/8526da7f-62d4-42e9-809b-3cb3546681b5

import Mathlib
import Definitions.hex_41.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertDatumLocalEq
import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_2d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteOfTrivOutside
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_52.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosets
import Definitions.hex_1d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertDatumLocalEqStatement
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_af.hex_8a.Thm_GlobalTheory_InertLift_exists_trivOutside_loc_eq
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_4c.hex_f2.Thm_GlobalTheory_SplitLift_exists_trivOutside_loc_eq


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (w : HeightOneSpectrum (𝓞 L)) (Dv : InertDatum L n v w) (k : GL (Fin n) (w.adicCompletion L)), k ∈ Formalism.UG.GU Dv.σw n → ∃ x : GAf L n, TrivOutside {v} x ∧ Dv.loc x = k := by
  first | exact @GlobalTheory.InertLift.exists_trivOutside_loc_eq | exact GlobalTheory.InertLift.exists_trivOutside_loc_eq | (intros; apply GlobalTheory.InertLift.exists_trivOutside_loc_eq <;> assumption)
end _root_.GlobalTheory.T
