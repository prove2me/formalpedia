-- Prove2me | solution 1 for Formalism.L2.Ker.KS.MM.locNorm_thMMX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:34:00.068562+00:00
-- url     : https://prove2.me/submissions/c624b35c-0c2e-414f-90e4-2a60e038e019

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_e1.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualFourfoldCurveIdealLattice
import Theorems.hex_8e.hex_6b.Thm_Formalism_L2_Ker_KS_MM_odd_of_cmOK
import Theorems.hex_9b.hex_2c.Thm_Formalism_L2_Ker_KS_MM_selfDual_lamM
import Theorems.hex_18.hex_52.Thm_Formalism_L2_Ker_KS_MM_stable_lamM
import Theorems.hex_2d.hex_f8.Thm_Formalism_L2_Ker_KS_MM_locNormMM_of
import Theorems.hex_30.hex_35.Thm_Formalism_L2_Ker_KS_MM_hOne_rx
import Theorems.hex_e3.hex_34.Thm_Formalism_L2_Ker_KS_MM_locNorm_reindex
import Theorems.hex_ec.hex_36.Thm_Formalism_L2_Ker_KS_MM_lamMX_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS Formalism.L2.Ker.KS.MM
open Formalism.MainNotions Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
open Formalism.L2.Th1.GD (LocNorm)
variable {D : D7} {X : Fields} (s : Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
namespace Formalism.L2.Ker.KS.MM
theorem _root_.solution (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀)
    (hd : 0 < D.host.d) (lam : ℂ) (hlam : lam ≠ 0) (hcm : CmOK a₀ b₀ c₀ D.host.d) (hB : B.IsCm a₀ b₀ ha hd lam hlam)
    (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) (hK : B.KappaAt p ι) :
    LocNorm a₀ b₀ D.host.d ha hd lam hlam (hOne B.L X.Tau) (lamMX s B) (thMMX s B) p ι := by
  have h := locNorm_reindex a₀ b₀ c₀ D.host.d ha hd lam hlam hcm s.iT (hOne B.L D.what₂.Tau) B.lamM (selfDual_lamM B hcc hδ)
    (stable_lamM B b₀ (odd_of_cmOK hcm)) B.thMM p ι (locNormMM_of B hcc hδ a₀ b₀ c₀ ha hd lam hlam hcm hB p ι hK)
  rw [hOne_rx, ← lamMX_eq] at h
  exact h
end Formalism.L2.Ker.KS.MM
