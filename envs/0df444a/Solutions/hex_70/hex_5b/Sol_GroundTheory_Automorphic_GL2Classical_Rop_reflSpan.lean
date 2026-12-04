-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.Rop_reflSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:30:59.865178+00:00
-- url     : https://prove2.me/submissions/62340233-8bdd-401f-9313-c59d8c0ef589

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_6b.hex_17.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_Lop_refl_c04aa6905b92
import Theorems.hex_9c.hex_f7.Thm_GroundTheory_Automorphic_GL2Classical_Lop_T
import Theorems.hex_12.hex_ef.Thm_GroundTheory_Automorphic_GL2Classical_reflSpan_induction
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_07.hex_9f.Thm_P2M_GroundTheory_Automorphic_GL2Classical_conj_ne_zero__d4f62fa32d52


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {s : cuspForms ℚ 2} (hs : s ∈ reflSpan f) : Rop s = 0 := by
  refine reflSpan_induction f (P := fun s => Rop s = 0) (map_zero _) (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
    (fun c a ha => by rw [map_smul, ha, smul_zero]) (fun x hx t ht => ?_) hs
  obtain ⟨w, hw, -, hK⟩ := hx
  have h := σc_Lop_refl hK t
  rw [Lop_T f ht, map_zero] at h
  have hc : (-(w / starRingEnd ℂ w)) ≠ 0 := neg_ne_zero.2 (div_ne_zero hw (conj_ne_zero' hw))
  exact (smul_eq_zero.1 h.symm).resolve_left hc
end GroundTheory.Automorphic.GL2Classical
