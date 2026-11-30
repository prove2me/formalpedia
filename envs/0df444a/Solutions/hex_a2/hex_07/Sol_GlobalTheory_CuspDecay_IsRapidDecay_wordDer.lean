-- Prove2me | solution 1 for GlobalTheory.CuspDecay.IsRapidDecay.wordDer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:36:32.155139+00:00
-- url     : https://prove2.me/submissions/e85e750b-8b17-416f-aae4-065da406d675

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPow
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_56.hex_45.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsQuotHeightMulExpInfLe
import Theorems.hex_e8.hex_9b.Thm_GlobalTheory_CuspDecay_decay_of_decay_of_growth
import Theorems.hex_11.hex_c9.Thm_GlobalTheory_CuspDecay_expInf_add_smul
import Theorems.hex_e9.hex_f2.Thm_GlobalTheory_CuspDecay_expInf_zero_smul
import Theorems.hex_e9.hex_98.Thm_GlobalTheory_CuspDecay_exists_quotHeight_mul_expInf_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c4.hex_a9.Thm_GlobalTheory_CuspDecay_exists_height_le
import Theorems.hex_72.hex_72.Thm_GlobalTheory_CuspDecay_one_le_quotHeight
import Theorems.hex_99.hex_0c.Thm_GlobalTheory_SmoothForms_wordDer_eq
import Theorems.hex_92.hex_bf.Thm_GlobalTheory_SmoothForms_wordDer_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies MeasureTheory
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspDecay
open GlobalTheory.SmoothForms
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
namespace GlobalTheory.CuspDecay
namespace IsRapidDecay
theorem _root_.solution (R : RealPoints θ V) {φ : GA D V → ℂ} (h : IsRapidDecay θ V φ)
    (hl : ∀ γ ∈ GQ V, ∀ g, φ (γ * g) = φ g) (hs : IsSmoothInf V (expInf θ V) φ)
    (hg : IsUnifModerate θ V (expInf θ V) φ) (l : List (LieInf V)) :
    IsRapidDecay θ V (wordDer V (expInf θ V) l φ) := by
  have sm : ∀ l : List (LieInf V), Sm (expInf θ V) (GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.wordDer V (expInf θ V) l φ) := fun l => by
    rw [show φ = (⟨φ, hs⟩ : SmF θ V).1 from rfl, wordDer_eq R]
    exact Subtype.prop _
  induction l with
  | nil => exact h
  | cons X l ih =>
    obtain ⟨N, hN⟩ := hg
    obtain ⟨B, hB⟩ := hN (X :: X :: l)
    obtain ⟨c, hc⟩ := exists_quotHeight_mul_expInf_le R X
    refine decay_of_decay_of_growth (q := fun g => (quotHeight θ V g : ℝ))
      (fun g => by exact_mod_cast one_le_quotHeight g) (a := fun t => expInf θ V (t • X : LieInf V))
      (expInf_zero_smul R X) (expInf_add_smul R X) hc
      (ψ₂ := GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.wordDer V (expInf θ V) (X :: X :: l) φ)
      (fun g => ((sm l).differentiableAt g X).hasDerivAt) (fun g => ((sm (X :: l)).differentiableAt g X).hasDerivAt)
      ih (N := N) (B := |B| * 2 ^ N) fun g => ?_
    obtain ⟨γ, hγ, hle⟩ := exists_height_le (θ := θ) g
    have h1 : (height θ V (γ * g) : ℝ) ≤ 2 * (quotHeight θ V g : ℝ) := by exact_mod_cast hle
    rw [← wordDer_left (expInf θ V) (hl γ hγ) _ g, mul_assoc, ← mul_pow]
    exact (hB _).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (NNReal.coe_nonneg _) h1 N)
      (pow_nonneg (NNReal.coe_nonneg _) N) (abs_nonneg _))
end IsRapidDecay
end GlobalTheory.CuspDecay
