-- Prove2me | solution 1 for GlobalTheory.SeeSaw.IdeleIdeal.approx_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:13:17.165208+00:00
-- url     : https://prove2.me/submissions/5e87b48e-b571-41eb-af27-17841933cef2

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_f3.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LineLatAt
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_20.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardCharacterConductorAlmostAll
import Definitions.hex_c9.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StrongApproximationDecomposition
import Definitions.hex_c5.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFractionalIdealOfHermIdele
import Theorems.hex_9a.hex_91.Thm_Formalism_FourierDecayAlt_P_A6x8_Adic_approx
import Theorems.hex_cc.hex_b4.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Adic_approx
import Theorems.hex_24.hex_92.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_approx
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ba.hex_c8.Thm_Formalism_FourierDecayAlt_P_S6x6_approx
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_fd.hex_3d.Thm_GlobalTheory_FinPl_Conductor_approx
import Theorems.hex_ec.hex_82.Thm_GlobalTheory_LatVac_approx
import Theorems.hex_66.hex_27.Thm_PI_SplitIntLoc_Proof_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct nonZeroDivisors
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.IdeleIdeal
variable {D : D7}
local notation "ZF" => Af D.host.F ⊗[D.host.F] D.host.E
namespace GlobalTheory.SeeSaw.IdeleIdeal
theorem _root_.solution (z : ZF) {N : 𝓞 D.host.E} (hN : N ≠ 0) : ∃ x : D.host.E, ∃ u ∈ intAE D,
    z = (1 : Af D.host.F) ⊗ₜ[D.host.F] x + ((1 : Af D.host.F) ⊗ₜ[D.host.F] (N : D.host.E)) * u := by
  have hN' : (N : D.host.E) ≠ 0 := by exact_mod_cast hN
  obtain ⟨x, u, hu, e⟩ := GlobalTheory.FinPl.Conductor.approx
    (((1 : Af D.host.F) ⊗ₜ[D.host.F] (N : D.host.E)⁻¹) * z)
  refine ⟨N * x, u, hu, ?_⟩
  have h1 : ((1 : Af D.host.F) ⊗ₜ[D.host.F] (N : D.host.E)) * ((1 : Af D.host.F) ⊗ₜ[D.host.F] (N : D.host.E)⁻¹) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ hN']; rfl
  calc z = ((1 : Af D.host.F) ⊗ₜ[D.host.F] (N : D.host.E)) *
        (((1 : Af D.host.F) ⊗ₜ[D.host.F] (N : D.host.E)⁻¹) * z) := by rw [← mul_assoc, h1, one_mul]
    _ = _ := by rw [e, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
end GlobalTheory.SeeSaw.IdeleIdeal
