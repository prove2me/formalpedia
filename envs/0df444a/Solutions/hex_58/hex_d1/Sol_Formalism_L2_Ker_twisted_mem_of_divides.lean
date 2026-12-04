-- Prove2me | solution 1 for Formalism.L2.Ker.twisted_mem_of_divides
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:21.390886+00:00
-- url     : https://prove2.me/submissions/c4e27c3d-be34-4c28-bd49-3b0708b7a746

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_75.hex_10.Thm_Formalism_L2_Ker_rf_A_iff
import Theorems.hex_9f.hex_70.Thm_Formalism_L2_Ker_rf_inv_dvd
import Theorems.hex_7e.hex_e7.Thm_Formalism_L2_Ker_nat_smul_mem
import Theorems.hex_ea.hex_ad.Thm_P2M_Formalism_L2_Ker_le_locP__17cc0f0443b9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker
theorem _root_.solution (SS : Finset (HeightOneSpectrum (𝓞 E))) (M : Submodule (𝓞 E) W) {c D : ℕ} (hD : 0 < D) (hcD : c ∣ D) {x : W}
    (hx : x ∈ M) (hA : x ∈ twist₂ M D (fun Q => -expS SS Q)) : x ∈ twist₂ M c (fun Q => -expS SS Q) := by
  rw [rf_A_iff] at hA ⊢
  intro Q
  exact ⟨fun _ => nat_smul_mem _ c (le_locP' M Q hx), fun _ => le_locP' M Q hx, fun h => rf_inv_dvd _ hD hcD ((hA Q).2.2 h)⟩
end Formalism.L2.Ker
