-- Prove2me | solution 1 for GlobalTheory.NModHigh.act_mem_uL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:00:38.607251+00:00
-- url     : https://prove2.me/submissions/39be3b91-8d66-45ab-8a5f-9cfec50c009b

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_f0.hex_8d.Thm_GlobalTheory_NModHigh_C_mem_A
import Theorems.hex_30.hex_a8.Thm_GlobalTheory_BK_Descent_act_mem_ext
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_cf.hex_99.Thm_GlobalTheory_BK_PhiMod_smul_tot_mem_ext
import Theorems.hex_b8.hex_bf.Thm_GlobalTheory_BK_TameGal_norm_root
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_eb.hex_92.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ImageStableDegreeBounds_mem_mulL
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
attribute [local instance] GlobalTheory.NModHigh._p2m_local_instance_17695aa011_404
namespace GlobalTheory.NModHigh
theorem _root_.solution {P : PhiMod O K l e a ι} (Δ : Descent P) (g : TameGal K l e a) (i : ℕ)
    {v : Vec K a ι} (hv : v ∈ uL P i) : Δ.act g v ∈ uL P i := by
  obtain ⟨y, hy, rfl⟩ := mem_mulL.1 hv
  have h1 : Δ.act g ((X : K⟦X⟧) ^ i • y) =
      (X : K⟦X⟧) ^ i • ((fun τ => C (g.root τ ^ i)) • Δ.act g y) := by
    have h0 : ((X : K⟦X⟧) ^ i • y : Vec K a ι) = (fun _ : ZMod a => (X : K⟦X⟧) ^ i) • y := by
      funext τ j
      rfl
    rw [h0, Δ.act_smul_tot]
    funext τ j
    simp only [Pi.smul_apply', Pi.smul_apply, ringAct_apply, smul_eq_mul, map_pow, rescale_X, mul_pow]
    ring
  rw [h1]
  refine mem_mulL.2 ⟨_, P.smul_tot_mem_ext (fun τ => C_mem_A (le_of_eq ?_))
    (Δ.act_mem_ext g le_rfl rot_A hy), rfl⟩
  rw [norm_pow, TameGal.norm_root, one_pow]
end GlobalTheory.NModHigh
