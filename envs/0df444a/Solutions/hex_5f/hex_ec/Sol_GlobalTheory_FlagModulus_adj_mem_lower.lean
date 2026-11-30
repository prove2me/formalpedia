-- Prove2me | solution 1 for GlobalTheory.FlagModulus.adj_mem_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:44:02.126441+00:00
-- url     : https://prove2.me/submissions/ee983a59-ead6-411f-856e-9044e299eb60

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_e5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalClosedSubgroupKeeps
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_b1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConjStatement
import Definitions.hex_de.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SignedFormOrthogonalFinrankDetUnitaryStatement
import Definitions.hex_5c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankAndDetOfRealBasisSkewPartStatement
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DoubledFlagSumEqUnipotentDimAndLayerProdStatement
import Definitions.hex_09.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasisReTraceMulConjTransposeStatement
import Definitions.hex_f6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjGaugeMeasureEqInvDetSmulStatement
import Definitions.hex_06.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviConjHaarModulus
import Theorems.hex_a4.hex_2c.Thm_GlobalTheory_FlagModulus_form_adj
import Theorems.hex_58.hex_45.Thm_GlobalTheory_FlagModulus_mem_perpJ
import Theorems.hex_8e.hex_0c.Thm_GlobalTheory_FlagModulus_dblFlag_dual
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_d1.hex_d6.Thm_GlobalTheory_GaugeSubLip_lower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
open Formalism.REAL (Jm inG UJ Jm_mul_self Jm_conjTranspose)
variable {n : ℕ} {ε : Fin n → Bool}
variable {a : ℕ}
variable {j : Fin a → ℕ} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}
namespace GlobalTheory.FlagModulus
theorem _root_.solution {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lower (dblFlag ε W) (2 * a + 1)) :
    Jm ε * Xᴴ * Jm ε ∈ lower (dblFlag ε W) (2 * a + 1) := by
  have hX' : ∀ s, s < 2 * a + 1 → ∀ y ∈ dblFlag ε W (s + 1), X *ᵥ y ∈ dblFlag ε W s := hX
  show ∀ s, s < 2 * a + 1 → ∀ y ∈ dblFlag ε W (s + 1), (Jm ε * Xᴴ * Jm ε) *ᵥ y ∈ dblFlag ε W s
  intro s hs y hy
  have e1 : dblFlag ε W s = perpJ ε (dblFlag ε W (2 * a + 1 - s)) := by
    have h := dblFlag_dual (ε := ε) (W := W) (s := 2 * a + 1 - s) (by omega)
    rwa [show 2 * a + 1 - (2 * a + 1 - s) = s by omega] at h
  have e2 : dblFlag ε W (s + 1) = perpJ ε (dblFlag ε W (2 * a - s)) := by
    have h := dblFlag_dual (ε := ε) (W := W) (s := 2 * a - s) (by omega)
    rwa [show 2 * a + 1 - (2 * a - s) = s + 1 by omega] at h
  rw [e1, mem_perpJ]
  rw [e2, mem_perpJ] at hy
  intro x hx
  rw [form_adj]
  have hx' : x ∈ dblFlag ε W (2 * a - s + 1) := by rwa [show 2 * a - s + 1 = 2 * a + 1 - s by omega]
  exact hy _ (hX' (2 * a - s) (by omega) x hx')
end GlobalTheory.FlagModulus
