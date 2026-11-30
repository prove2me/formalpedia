-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.near_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:34:22.393648+00:00
-- url     : https://prove2.me/submissions/7e8e75ad-d4d1-4e08-9a64-294eff801c76

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
import Theorems.hex_80.hex_10.Thm_UpperTheory_Esk_ImaginaryPartBound_kap_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.ImaginaryPartBound
theorem _root_.solution (hB : B1b) (hC : B1c) (γ1 γ2 : PG F) (z1 z2 : D.Xs) (h1 : γ1 • z1 = z1) (h2 : γ2 • z2 = z2)
    (δ : ℝ) (hδ : 0 ≤ δ) (hk : ∀ v, δ ≤ kap ((z1 : X I) v) ((z2 : X I) v)) :
    Near (δ ^ 2 / 4) z1 ((γ1⁻¹ * γ2) • z1 : D.Xs) := by
  intro v
  have k1 : kap ((z1 : X I) v) (((γ1⁻¹ * γ2) • z1 : D.Xs) v) = kap ((z1 : X I) v) ((γ2 • z1 : D.Xs) v) := by
    have := kap_inv D hB γ1 z1 ((γ1⁻¹ * γ2) • z1) v
    rw [h1, ← mul_smul, mul_inv_cancel_left] at this
    exact this.symm
  have k2 : kap ((z2 : X I) v) ((γ2 • z1 : D.Xs) v) = kap ((z2 : X I) v) ((z1 : X I) v) := by
    have := kap_inv D hB γ2 z2 z1 v
    rwa [h2] at this
  have hsym := (hC.1 ((z1 : X I) v) ((z2 : X I) v)).2.2
  have htri := hC.2.2.1 ((z1 : X I) v) ((z2 : X I) v) ((γ2 • z1 : D.Xs) v)
  have hk2 : δ ≤ kap ((z2 : X I) v) ((γ2 • z1 : D.Xs) v) := by rw [k2, ← hsym]; exact hk v
  have hprod : δ * δ ≤ kap ((z1 : X I) v) ((z2 : X I) v) * kap ((z2 : X I) v) ((γ2 • z1 : D.Xs) v) :=
    mul_le_mul (hk v) hk2 hδ (le_trans hδ (hk v))
  show δ ^ 2 / 4 ≤ kap ((z1 : X I) v) (((γ1⁻¹ * γ2) • z1 : D.Xs) v)
  rw [k1]
  nlinarith
end UpperTheory.Esk.ImaginaryPartBound
