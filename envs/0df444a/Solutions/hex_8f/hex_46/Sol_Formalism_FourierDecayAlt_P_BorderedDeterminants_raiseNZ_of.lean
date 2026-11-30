-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.BorderedDeterminants.raiseNZ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:13:51.588064+00:00
-- url     : https://prove2.me/submissions/693d34c4-bf8f-4c30-abea-4b5154d5d150

import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_aa.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BorderedDeterminants
import Theorems.hex_ae.hex_02.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_subRel
import Theorems.hex_40.hex_2f.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_borderLast
import Theorems.hex_ae.hex_1f.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_sumBorder
import Theorems.hex_2c.hex_ce.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_sumBorder_zero
import Theorems.hex_37.hex_a0.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_comm_last
import Theorems.hex_58.hex_75.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_cpol_self
import Theorems.hex_90.hex_5b.Thm_Formalism_FourierDecayAlt_P_BorderedDeterminants_erase_zero
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.BorderedDeterminants
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
namespace Formalism.FourierDecayAlt.P.BorderedDeterminants
theorem _root_.solution (hC : CovUp) : RaiseNZ := by
  intro V _ _ n E l hE hq m hm hne i hi hbot
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hgl, hcov, -, -, -, -⟩ := subRel (Module.End ℂ V) n E hE
  obtain ⟨Ψ, h1, h2, h3⟩ := hC V n (subA E) (etaK E) hgl hcov m hm v hv
  have hΨ : ∀ x, Ψ i x = 0 := by
    intro x
    have hx := h2 i x
    rw [hbot] at hx
    exact (Submodule.mem_bot ℂ).mp hx
  have hmem : ∀ w, qdet (subA E) w v = cpol m w • v := by
    intro w
    have hv' : v ∈ ⨅ w : ℂ, LinearMap.ker (qdet (subA E) w - cpol m w • (1 : Module.End ℂ V)) := hv
    have hw := (Submodule.mem_iInf _).mp hv' w
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at hw
    simpa using hw
  have hB := borderLast (Module.End ℂ V) n E hE (-m i)
  have hsum := sumBorder (yK E) (etaK E) (fun w x => qminor (subA E) (skip1 w) (skip1 x) (-m i)) Ψ
    (fun i' => ∏ j ∈ Finset.univ.erase i', (-m i + m j)) v h1 (fun i' x => h3 i' x (-m i))
  have hz := sumBorder_zero (yK E) Ψ (fun i' => ∏ j ∈ Finset.univ.erase i', (-m i + m j)) i hΨ
    (fun i' hi' => erase_zero m i i' hi')
  have hq' := hq (-m i) v
  rw [hB, LinearMap.sub_apply, hsum, hz, sub_zero, Module.End.mul_apply] at hq'
  have hc := (comm_last E hE (-m i - (n : ℂ)) (-m i)).eq
  have h0 : qdet (subA E) (-m i) (Tm E (-m i - (n : ℂ)) (Fin.last n) (Fin.last n) v) = 0 := by
    have e := congrArg (fun f : Module.End ℂ V => f v) hc
    simp only [Module.End.mul_apply] at e
    rw [← e, hmem, cpol_self, zero_smul, map_zero]
  rw [h0] at hq'
  have hcl : cpol l (-m i) = 0 := by
    rcases smul_eq_zero.mp hq'.symm with h | h
    · exact h
    · exact absurd h hv0
  unfold cpol at hcl
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hcl
  exact hi j (by linear_combination -hj)
end Formalism.FourierDecayAlt.P.BorderedDeterminants
