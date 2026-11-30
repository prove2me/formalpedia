-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.wCocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:24:16.537693+00:00
-- url     : https://prove2.me/submissions/55fcd6b1-b546-4564-8ec9-8304ac6da0cf

import Definitions.hex_ae.hex_05.Def_Formalism_WachLatticeTwists_HodgeTateChains_ProductEqXiPowerSmulOne
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Theorems.hex_c4.hex_98.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_cancel_right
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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatWCocycle := by
  intro ℓ _ As AA WC _ _ _ _ jA ι φ Gg _ H act GK _ inc r ρ πs ξ M0 h0 W hfix
  constructor
  · apply cancel_right W.inv1
    rw [Matrix.one_mul, ← W.W2 1]
    have e1 : W.Xx.map (act 1) = W.Xx := by ext i j; simp
    have e2 : ((ρ (inc 1) : Matrix (Fin r) (Fin r) ℤ_[ℓ])ᵀ.map (algebraMap ℤ_[ℓ] WC)) = 1 := by
      rw [map_one, map_one, Units.val_one, Matrix.transpose_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [e1, e2, Matrix.mul_one]
  · intro g g'
    apply cancel_right W.inv1
    rw [← W.W2 (g * g')]
    have e1 : W.Xx.map (act (g * g')) = (W.Xx.map (act g')).map (act g) := by
      ext i j; simp [Matrix.map_apply, map_mul]
    have e2 : ((ρ (inc (g * g')) : Matrix (Fin r) (Fin r) ℤ_[ℓ])ᵀ.map (algebraMap ℤ_[ℓ] WC))
        = ((ρ (inc g') : Matrix (Fin r) (Fin r) ℤ_[ℓ])ᵀ.map (algebraMap ℤ_[ℓ] WC))
          * ((ρ (inc g) : Matrix (Fin r) (Fin r) ℤ_[ℓ])ᵀ.map (algebraMap ℤ_[ℓ] WC)) := by
      rw [map_mul, map_mul, Units.val_mul, Matrix.transpose_mul, Matrix.map_mul]
    have e3 : (((ρ (inc g') : Matrix (Fin r) (Fin r) ℤ_[ℓ])ᵀ.map (algebraMap ℤ_[ℓ] WC))).map (act g)
        = ((ρ (inc g') : Matrix (Fin r) (Fin r) ℤ_[ℓ])ᵀ.map (algebraMap ℤ_[ℓ] WC)) := by
      ext i j; simp [Matrix.map_apply, hfix]
    have e4 : (W.Xx.map (act g')).map (act g)
        * ((ρ (inc g') : Matrix (Fin r) (Fin r) ℤ_[ℓ])ᵀ.map (algebraMap ℤ_[ℓ] WC))
        = (((W.Gm g').map jA).map ι).map (act g) * W.Xx.map (act g) := by
      have := congrArg (fun M : Matrix (Fin r) (Fin r) WC => M.map (act g)) (W.W2 g')
      rw [Matrix.map_mul, Matrix.map_mul, e3] at this
      exact this
    rw [e1, e2, ← Matrix.mul_assoc, e4, Matrix.mul_assoc, W.W2 g, Matrix.mul_assoc]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
