-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.gmCocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:34:39.716251+00:00
-- url     : https://prove2.me/submissions/449c0254-0802-4f78-9a51-1fae0b3b1fb4

import Definitions.hex_43.hex_33.Def_Formalism_WachLatticeTwists_SandwichH1Classes_HypothesisWGivesUnitCongruence
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
import Theorems.hex_1f.hex_82.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_hat_mul
import Theorems.hex_65.hex_59.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_hat_one
import Theorems.hex_d3.hex_9a.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_hat_inj
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : StatGmCocycle := by
  intro ℓ _ R r L En M0 h0 W F
  have cancel : ∀ M M' : Matrix (Fin r) (Fin r) R.WC, M * W.Xx = M' * W.Xx → M = M' := by
    intro M M' h
    have : M * W.Xx * W.Xi = M' * W.Xx * W.Xi := by rw [h]
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, W.inv1, Matrix.mul_one, Matrix.mul_one] at this
  constructor
  · apply hat_inj R F
    apply cancel
    rw [hat_one, Matrix.one_mul]
    have := W.W2 1
    rw [L.one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at this
    rw [show hat R (W.Gm 1) * W.Xx = ((W.Gm 1).map R.jA).map R.ι * W.Xx from rfl, ← this]
    ext i j
    simp
  · intro h
    apply hat_inj R F
    apply cancel
    have e1 : (hat R (W.Gm h)).map (R.act R.γ) = hat R ((W.Gm h).map R.σ) := by
      ext i j
      show R.act R.γ (R.ι (R.jA (W.Gm h i j))) = R.ι (R.jA (R.σ (W.Gm h i j)))
      rw [← F.eqι, F.gσ]
    have e2 : ((L.ρ h).map (algebraMap ℤ_[ℓ] R.WC)).map (R.act R.γ)
        = (L.ρ h).map (algebraMap ℤ_[ℓ] R.WC) := by
      ext i j
      exact F.actZ _ _
    have e3 : W.Xx.map (R.act (R.γ * h)) = (W.Xx.map (R.act h)).map (R.act R.γ) := by
      ext i j
      simp [map_mul]
    calc hat R (W.Gm (R.γ * h)) * W.Xx
        = W.Xx.map (R.act (R.γ * h)) * ((L.ρ (R.γ * h)).map (algebraMap ℤ_[ℓ] R.WC)) := (W.W2 _).symm
      _ = (W.Xx.map (R.act h) * (L.ρ h).map (algebraMap ℤ_[ℓ] R.WC)).map (R.act R.γ)
            * (L.ρ R.γ).map (algebraMap ℤ_[ℓ] R.WC) := by
          rw [L.mul, Matrix.map_mul, Matrix.map_mul, e2, e3, Matrix.mul_assoc]
      _ = (hat R (W.Gm h)).map (R.act R.γ) * (W.Xx.map (R.act R.γ)
            * (L.ρ R.γ).map (algebraMap ℤ_[ℓ] R.WC)) := by
          rw [W.W2 h, Matrix.map_mul, Matrix.mul_assoc]
          rfl
      _ = hat R ((W.Gm h).map R.σ * W.Gm R.γ) * W.Xx := by
          rw [W.W2 R.γ, e1, hat_mul, Matrix.mul_assoc]
          rfl
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
