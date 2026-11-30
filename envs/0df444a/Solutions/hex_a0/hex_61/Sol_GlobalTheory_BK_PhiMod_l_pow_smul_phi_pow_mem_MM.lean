-- Prove2me | solution 1 for GlobalTheory.BK.PhiMod.l_pow_smul_phi_pow_mem_MM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:45:44.49412+00:00
-- url     : https://prove2.me/submissions/cc1d8afd-dba3-41fe-93ce-0c94a8ce657f

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulDescentPhiMemLatticeOfOrbitBound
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
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
open GlobalTheory.BK.PhiMod
variable (P : PhiMod O K l e a ι)
omit [NormedAlgebra ℚ_[l] K]
namespace GlobalTheory.BK.PhiMod
theorem _root_.solution {η : ℕ} (hη : ∀ v ∈ P.MM, (l : K) ^ η • P.phi v ∈ P.MM)
    (n : ℕ) {v : Vec K a ι} (hv : v ∈ P.MM) : (l : K) ^ (n * η) • (P.phi ^ n) v ∈ P.MM := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    have := hη _ ih
    rw [map_smul, smul_smul, ← pow_add] at this
    rw [pow_succ', Module.End.mul_apply, show (n + 1) * η = η + n * η by ring]
    exact this
end GlobalTheory.BK.PhiMod
