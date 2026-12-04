-- Prove2me | solution 1 for GlobalTheory.DatumLaw.detQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:45:46.826072+00:00
-- url     : https://prove2.me/submissions/bc2b7e01-f82e-41ff-9169-f41b8adc2bf0

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_e3.hex_07.Thm_GlobalTheory_DatumLaw_matrixExtendByZero_mul
import Theorems.hex_53.hex_9e.Thm_GlobalTheory_DatumLaw_unitCharacterExtendByZero_ne_zero_of_isUnit
import Theorems.hex_7c.hex_8f.Thm_GlobalTheory_DatumLaw_extendByZeroOffSubset_mul_left_of_mem_lattice
import Theorems.hex_81.hex_64.Thm_GlobalTheory_DatumLaw_unitV_eq
import Theorems.hex_a5.hex_0b.Thm_GlobalTheory_DatumLaw_redP_dB
import Theorems.hex_78.hex_6a.Thm_GlobalTheory_DatumLaw_entB_det
import Theorems.hex_0b.hex_5f.Thm_GlobalTheory_DatumLaw_stdAt_eq
import Theorems.hex_2d.hex_2b.Thm_GlobalTheory_DatumLaw_suppQ_of_JQ
import Theorems.hex_7c.hex_8b.Thm_GlobalTheory_DatumLaw_lamQB_eq
import Theorems.hex_41.hex_74.Thm_GlobalTheory_LastSteps_isUnit_det_of_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
  {k₀ k₁ rS r t i c' n' c n : ℕ}
namespace GlobalTheory.DatumLaw
theorem _root_.solution {kj : ℕ} (hk : k₀ ≤ kj) (hn : kj ≤ n) {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hg : g ∈ JQ P (qOf P) kj n c) :
    ext0 ξ (dT (red P (entB (qOf P) k₀ c n c n 0 0 g.toLinearMap)) (kj + c)) * unitV ξ⁻¹ ((LinearEquiv.det g : Eˣ) : E) =
      lamQB ξ kj n g.toLinearMap := by
  have hu := LastSteps.isUnit_det_of_stab (stdAt_eq (E := E) (P := P) (n := n) (c := c) ▸ hg.1)
  have hS := suppQ_of_JQ hk hn hg
  rw [lamQB_eq ξ hk]
  rw [entB_det (P := P) (k₀ := k₀) (by omega) 0] at hu ⊢
  generalize entB (qOf P) k₀ c n c n 0 0 g.toLinearMap = B at *
  have e : n + c = kj + c + (n - kj) := by omega
  rw [e] at hu hS ⊢
  rw [hS.det] at hu
  rw [unitV_eq, unitV_eq, hS.det, redP_dB hS.1 le_rfl le_rfl, extendByZeroOffSubset_mul_left_of_mem_lattice, matrixExtendByZero_mul, mul_inv,
    mul_inv_cancel_left₀ (unitCharacterExtendByZero_ne_zero_of_isUnit ξ (isUnit_of_mul_isUnit_left hu))]
end GlobalTheory.DatumLaw
