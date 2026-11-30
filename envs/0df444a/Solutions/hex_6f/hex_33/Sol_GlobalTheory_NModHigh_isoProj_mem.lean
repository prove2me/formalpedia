-- Prove2me | solution 1 for GlobalTheory.NModHigh.isoProj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:37:19.133067+00:00
-- url     : https://prove2.me/submissions/27135d4c-540b-4568-89fb-d503146ebec7

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_1d.hex_34.Thm_GlobalTheory_NModHigh_root_inertia_mul
import Theorems.hex_89.hex_76.Thm_GlobalTheory_NModHigh_ringAct_isoCoef
import Theorems.hex_df.hex_dc.Thm_GlobalTheory_NModHigh_isoProj_def
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
attribute [local instance] GlobalTheory.NModHigh._p2m_local_instance_17695aa011_300
namespace GlobalTheory.NModHigh
theorem _root_.solution {P : PhiMod O K l e a ι} (Δ : Descent P) (c : ZMod e) (v : Vec K a ι) :
    isoProj Δ c v ∈ Δ.isotypic c := by
  intro ξ τ
  have h1 : Δ.act (TameGal.inertia ξ) (isoProj Δ c v) =
      ∑ ζ, isoCoef l a c (ξ⁻¹ * ζ) • Δ.act (TameGal.inertia ζ) v := by
    rw [isoProj_def, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft ξ) _ _ fun ζ => ?_
    rw [Δ.act_smul_tot, ringAct_isoCoef, Equiv.coe_mulLeft, inv_mul_cancel_left]
    simp only [map_mul, Module.End.mul_apply]
  rw [h1, isoProj_def, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  funext i
  simp only [Pi.smul_apply', Pi.smul_apply, isoCoef, smul_eq_mul, smul_eq_C_mul]
  rw [_root_.mul_inv_rev, inv_inv, root_inertia_mul, mul_pow]
  simp only [map_mul, map_pow]
  ring
end GlobalTheory.NModHigh
