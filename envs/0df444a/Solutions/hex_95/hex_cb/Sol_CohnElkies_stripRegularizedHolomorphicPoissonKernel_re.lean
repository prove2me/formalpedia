-- Prove2me | solution 1 for CohnElkies.stripRegularizedHolomorphicPoissonKernel_re
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-19T11:37:21.360486+00:00
-- url     : https://prove2.me/submissions/3d6f2c46-225d-451c-bbf7-54f64e4376c9

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
import Theorems.hex_ec.hex_df.Thm_CohnElkies_stripHolomorphicPoissonKernel_re

set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology
namespace CohnElkies
theorem _root_.solution
    {ℓ σ : ℝ} (hℓ : 0 < ℓ)
    (hbelow : -1 < σ) (habove : σ < 1) (s y : ℝ) :
    (stripRegularizedHolomorphicPoissonKernel ℓ
      ((s : ℂ) + Complex.I * ((σ * ℓ : ℝ) : ℂ)) y).re =
      stripPoissonKernel σ ((s - y) / ℓ) / ℓ := by
  unfold stripRegularizedHolomorphicPoissonKernel
  rw [Complex.add_re, Complex.div_ofReal_re,
    stripHolomorphicPoissonKernel_re hℓ hbelow habove]
  split <;> simp
end CohnElkies
