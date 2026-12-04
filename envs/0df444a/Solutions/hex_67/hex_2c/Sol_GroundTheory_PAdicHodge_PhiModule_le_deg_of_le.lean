-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.le_deg_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:13:34.647104+00:00
-- url     : https://prove2.me/submissions/6e10c9f8-5ce1-4a6c-8ced-6df5cd62c69e

import Mathlib
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Theorems.hex_82.hex_1c.Thm_GroundTheory_PAdicHodge_Robba_ord_nonneg_iff
import Theorems.hex_8c.hex_c8.Thm_GroundTheory_PAdicHodge_Robba_ord_eq_zero_iff
import Theorems.hex_be.hex_4e.Thm_GroundTheory_PAdicHodge_Robba_gaussNorm_le_one_of_smul_eq
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_7d.hex_c0.Thm_GroundTheory_PAdicHodge_PhiModule_deg_eq
import Theorems.hex_e8.hex_a2.Thm_GroundTheory_PAdicHodge_PhiModule_exists_det_mul_eq_of_le
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_3a.hex_e1.Thm_GroundTheory_PAdicHodge_Robba_norm_coeff_le_norm1
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent Module
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
open Matrix
variable {ψ : Robba K →+* Robba K} {Q : ℕ}
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M] [Module.Free (Robba K) M]
  [Module.Finite (Robba K) M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (hψ : Robba.IsGaussScaling ψ Q) (hQ : 0 < Q)
    (hψn : ∀ u : (Robba K)ˣ, Robba.norm1 (ψ u) = Robba.norm1 (u : Robba K))
    {Φ : M →ₛₗ[ψ] M} {I N : Submodule (Robba K) M} (hIN : I ≤ N) (hI : IsStable Φ I)
    (hN : IsStable Φ N) [Module.Free (Robba K) I] [Module.Finite (Robba K) I]
    [Module.Free (Robba K) N] [Module.Finite (Robba K) N] (hIphi : IsPhiModule (restrict Φ I hI))
    (hNphi : IsPhiModule (restrict Φ N hN)) (hrank : finrank (Robba K) I = finrank (Robba K) N) :
    deg (Robba.unitOrd ψ hψn) (restrict Φ N hN) ≤ deg (Robba.unitOrd ψ hψn) (restrict Φ I hI) := by
  classical
  set r := finrank (Robba K) N
  let bN : Basis (Fin r) (Robba K) N := Module.finBasisOfFinrankEq _ _ rfl
  let bI : Basis (Fin r) (Robba K) I := Module.finBasisOfFinrankEq _ _ hrank
  obtain ⟨f, hf0, hf⟩ := exists_det_mul_eq_of_le hIN hI hN bI bN
  have uI := (isPhiModule_iff_isUnit_det bI _).1 hIphi
  have uN := (isPhiModule_iff_isUnit_det bN _).1 hNphi
  rw [deg_eq _ bN _ hNphi, deg_eq _ bI _ hIphi, degIn, degIn]
  set lu : (Robba K)ˣ := uI.unit * uN.unit⁻¹
  have hl : (lu : Robba K) * f = ψ f := by
    have : (uN.unit : Robba K) * (lu * f) = (uN.unit : Robba K) * ψ f := by
      simp only [lu, Units.val_mul, IsUnit.unit_spec]
      calc (phiMatrix bN (restrict Φ N hN)).det *
            ((phiMatrix bI (restrict Φ I hI)).det * ↑uN.unit⁻¹ * f)
          = f * (phiMatrix bI (restrict Φ I hI)).det *
              ((phiMatrix bN (restrict Φ N hN)).det * ↑uN.unit⁻¹) := by ring
        _ = f * (phiMatrix bI (restrict Φ I hI)).det := by
              rw [uN.mul_val_inv, mul_one]
        _ = _ := hf
    exact (uN.unit.isUnit.mul_left_cancel this)
  have key := Robba.gaussNorm_le_one_of_smul_eq (ι := Unit) hψ hQ (x := fun _ => f)
    (fun h0 => hf0 (congrFun h0 ())) (B := 1)
    (fun i j => by
      by_cases h : i = j
      · subst h; simp [(Robba.intBounded K).one_mem]
      · simp [Matrix.one_apply_ne h, (Robba.intBounded K).zero_mem])
    (Robba.unit_mem_bounded lu) (fun i => by simp [hl])
  have hord := (Robba.ord_nonneg_iff lu).2 key
  have hmul : Robba.ord lu = Robba.ord uI.unit - Robba.ord uN.unit := by
    simp only [lu, Robba.ord_mul]
    have := Robba.ord_mul uN.unit uN.unit⁻¹
    rw [mul_inv_cancel] at this
    have h1 : Robba.ord (1 : (Robba K)ˣ) = 0 := (Robba.ord_eq_zero_iff 1).2 (by
      rw [Units.val_one]
      refine le_antisymm (ciSup_le fun n => ?_) ?_
      · by_cases hn : n = 0
        · subst hn; simp
        · simp [hn]
      · simpa using Robba.norm_coeff_le_norm1 (Robba.bounded K).one_mem 0)
    omega
  change Robba.ord _ ≤ Robba.ord _
  omega
end GroundTheory.PAdicHodge.PhiModule
