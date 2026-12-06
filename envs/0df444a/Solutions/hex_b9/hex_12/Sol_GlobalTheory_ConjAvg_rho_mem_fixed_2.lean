-- Prove2me | solution 2 for GlobalTheory.ConjAvg.rho_mem_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:47:55.167594+00:00
-- url     : https://prove2.me/submissions/6e5aaf41-f516-4363-98cb-f186f9ff5343

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_38.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfNotFinite
import Theorems.hex_cd.hex_74.Thm_P2M_GlobalTheory_ConjAvg_conj_mem__9301724a07c9
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_32.hex_53.Thm_GlobalTheory_TwTrLevel_mem_fixed_iff
import Theorems.hex_a0.hex_f2.Thm_GlobalTheory_TwTrLin_mem_fixed_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ConjAvg
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.ConjAvg
theorem _root_.solution (ρ : Representation ℂ G V) {K K' : Subgroup G} (hle : K' ≤ K)
    (hn : (K'.subgroupOf K).Normal) {j : G} (hj : j ∈ K) : ∀ v ∈ fixed ρ K', ρ j v ∈ fixed ρ K' := by
  intro v hv
  rw [GlobalTheory.TwTrLevel.mem_fixed_iff] at hv ⊢
  intro k hk
  have e : k * j = j * (j⁻¹ * k * j) := by group
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hv _ (conj_mem' hle hn hj hk)]
end GlobalTheory.ConjAvg
