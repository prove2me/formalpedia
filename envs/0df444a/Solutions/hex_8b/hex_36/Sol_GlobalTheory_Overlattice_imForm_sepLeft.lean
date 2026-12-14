-- Prove2me | solution 1 for GlobalTheory.Overlattice.imForm_sepLeft
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:41:35.243287+00:00
-- url     : https://prove2.me/submissions/6e23fbbd-2c0d-4b41-b80f-654b23860770

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_54.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnimodularOverlatticeRiemannForm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Overlattice

theorem solution {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) (y : Fin g → ℂ)
    (hy : ∀ w, imForm Hm y w = 0) : y = 0 := by
  by_contra hne
  have h1 := hy (Complex.I • y)
  have h2 := hpos y hne
  have e : imForm Hm y (Complex.I • y) = (hermForm Hm y (Complex.I • y)).im := rfl
  rw [e, ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm, star_smul, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul, Complex.mul_im] at h1
  rw [ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm] at h2
  have hI : (star Complex.I) = -Complex.I := Complex.conj_I
  rw [hI, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h1
  linarith
