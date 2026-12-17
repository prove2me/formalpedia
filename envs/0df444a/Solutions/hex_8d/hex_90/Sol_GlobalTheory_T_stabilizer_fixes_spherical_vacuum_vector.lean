-- Prove2me | solution 1 for GlobalTheory.T.stabilizer_fixes_spherical_vacuum_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:15:20.565632+00:00
-- url     : https://prove2.me/submissions/e4df7c56-3c10-4b2d-bcab-7e06bf672e1b

import Mathlib
import Definitions.hex_7f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesSphericalVacuumVector
import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_01.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesSphericalVacuumVectorStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_e2.hex_6b.Thm_GlobalTheory_UnrVacFixV_vac_fixed_V


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped GlobalTheory.VacAny
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) {a a' : ℕ}
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ K : Subgroup (UA σ G.V.J), IsStab B K → ∀ v : Pl F, v ∉ X.T →
      ∀ k ∈ KAt K (evFin F v), Acts (evFin F v) (om (k, 1)) (G.M.vac v) (G.M.vac v) := by
  first | exact @GlobalTheory.UnrVacFixV.vac_fixed_V | exact GlobalTheory.UnrVacFixV.vac_fixed_V | (intros; apply GlobalTheory.UnrVacFixV.vac_fixed_V <;> assumption)
end _root_.GlobalTheory.T
