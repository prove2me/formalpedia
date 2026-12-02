-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.AdIndexEq.finite_bad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:39:46.438465+00:00
-- url     : https://prove2.me/submissions/ef9d08d2-6a53-40dc-9429-fc16097864d5

import Definitions.hex_e4.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_LiftMatMapSame
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f6.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_Reduce
import Theorems.hex_f3.hex_99.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_glob_bound
import Theorems.hex_1e.hex_5a.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_loc_stab
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_2f.hex_91.Thm_Formalism_UG_P_levelaf_finite_places
import Theorems.hex_ed.hex_41.Thm_Formalism_UG_P_levelaf_int_mem_v
import Theorems.hex_cb.hex_9c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_matV_coe
import Theorems.hex_f0.hex_7f.Thm_PI_WAU_B_fmat_inv_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AdIndexEq
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped TensorProduct
open Formalism.MainNotions.S
namespace PI.UnitaryGroupMassFormula.AdIndexEq
theorem _root_.solution (I : AutInst) (x : I.Gf) :
    {v | matV I v (x : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) ∉ Kv I v}.Finite := by
  obtain ⟨N, hN0, h1, h2⟩ := glob_bound I x
  apply (Formalism.UG.P.levelaf_finite_places (F := I.F) (N : 𝓞 I.F) (by exact_mod_cast hN0.ne')).subset
  intro v hv
  by_contra hlt
  apply hv
  have hle := (mem_adicCompletionIntegers _ _ _).1 (Formalism.UG.P.levelaf_int_mem_v (F := I.F) v (N : 𝓞 I.F))
  rw [map_natCast] at hle
  have hval : Valued.v ((N : v.adicCompletion I.F)) = 1 := by
    refine le_antisymm hle (not_lt.mp ?_)
    simpa [map_natCast] using hlt
  have hinv : (I.fmat x⁻¹).map (PI.FinKW.psiV I v).toRingHom *
      (I.fmat x).map (PI.FinKW.psiV I v).toRingHom = 1 := by
    rw [← Matrix.map_mul, PI.WAU.B.fmat_inv_mul]
    simp
  intro z
  rw [matV_coe]
  constructor
  · exact loc_stab I v _ hval h1 z
  · intro hz
    have := loc_stab I v _ hval h2 _ hz
    rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at this
end PI.UnitaryGroupMassFormula.AdIndexEq
