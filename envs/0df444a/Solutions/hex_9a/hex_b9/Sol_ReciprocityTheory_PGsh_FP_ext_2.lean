-- Prove2me | solution 2 for ReciprocityTheory.PGsh.FP.ext
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:22:48.584274+00:00
-- url     : https://prove2.me/submissions/77f0c3a6-dcc3-419d-b2dc-55d39911f64d

import Definitions.hex_b5.hex_b3.Def_ReciprocityTheory_DualLattices_ModuliPointsState
import Definitions.hex_8a.hex_41.Def_ReciprocityTheory_DualLattices_NilSurjOfSqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open ReciprocityTheory ReciprocityTheory.PGsh
universe u
variable {R₀ : Type u} [CommRing R₀]
variable {R₁ R₂ R : LAlg R₀} (f₁ : LHom R₁ R) (f₂ : LHom R₂ R)
theorem solution {x y : (FP f₁ f₂ : Type u)} (h1 : x.1.1 = y.1.1) (h2 : x.1.2 = y.1.2) : x = y := by 
  exact Subtype.ext (Prod.ext h1 h2)
