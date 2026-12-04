-- Prove2me | solution 1 for GlobalTheory.InertDetChr.eq_ideleAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:37:22.632477+00:00
-- url     : https://prove2.me/submissions/fa0733c6-9d3b-4f98-87c7-4b3f51a8f1b9

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterFinitePlaceComponentEqOfInert
import Definitions.hex_0b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonCharacterDetEqOneInertPlace
import Theorems.hex_95.hex_21.Thm_GlobalTheory_InertDetChr_compFin_algebraMap
import Theorems.hex_2f.hex_96.Thm_GlobalTheory_InertDetChr_compInf_algebraMap
import Theorems.hex_8e.hex_8f.Thm_GlobalTheory_InertDetChr_evFin_inFin_self
import Theorems.hex_5c.hex_7e.Thm_GlobalTheory_InertDetChr_evFin_inFin_ne
import Theorems.hex_96.hex_f5.Thm_GlobalTheory_InertDetChr_evInf_inFin
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_48.hex_06.Thm_GlobalTheory_Doubling_idele_ext
import Theorems.hex_e1.hex_03.Thm_GlobalTheory_Doubling_unitFin_ideleAt_ne
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertDetChr
open GlobalTheory.LFun GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.InertDetChr
theorem _root_.solution {v : Pl F} {z : (AE F E)ˣ} (hz : At (evFin F v) ((z : AE F E) - 1)) :
    z = ideleAt F E v (unitFin F E v z) := by
  set e : AF F := inFin v 1
  have key := hz (1 - e) (by rw [map_sub, map_one, evFin_inFin_self, sub_self])
  rw [Algebra.smul_def] at key
  refine idele_ext (fun w => ?_) (fun u => ?_)
  · rw [unitInf_ideleAt]
    refine Units.ext ?_
    have := congrArg (compInf F E w) key
    rw [map_mul, compInf_algebraMap, map_sub, map_one, evInf_inFin, sub_zero, map_one, one_mul, map_zero, map_sub,
      map_one, sub_eq_zero] at this
    exact this
  · by_cases huv : u = v
    · subst huv
      rw [unitFin_ideleAt_self]
    · rw [unitFin_ideleAt_ne huv]
      refine Units.ext ?_
      have := congrArg (compFin F E u) key
      rw [map_mul, compFin_algebraMap, map_sub, map_one, evFin_inFin_ne huv, sub_zero, map_one, one_mul, map_zero,
        map_sub, map_one, sub_eq_zero] at this
      exact this
end GlobalTheory.InertDetChr
