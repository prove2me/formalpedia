-- Prove2me | solution 1 for GroundTheory.Automorphic.LocCongr.submatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:05:35.134151+00:00
-- url     : https://prove2.me/submissions/1b6fdaf5-b2aa-47b7-b23e-d4f4e7de6efb

import Mathlib
import Definitions.hex_66.hex_2b.Def_GroundTheory_AutomorphicForms_HermitianValues
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Global
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [CommRing R] [Algebra K R]
namespace GroundTheory.Automorphic
namespace LocCongr
theorem _root_.solution {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    {H H' : Matrix ι ι E} (h : LocCongr K R H H') :
    LocCongr K R (H.submatrix e e) (H'.submatrix e e) := by
  unfold LocCongr at *
  rw [← submatrix_map, ← submatrix_map]
  exact IsCongr.submatrix e h
end LocCongr
end GroundTheory.Automorphic
