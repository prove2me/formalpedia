-- Prove2me | solution 1 for DeGiorgi.MemW01p.sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:41:29.493343+00:00
-- url     : https://prove2.me/submissions/74a1dd5a-1372-49ed-b4f9-ff365c7bd4d2

import Definitions.hex_0e.hex_8c.Def_DeGiorgi_SobolevSpace_WeakDerivatives
import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
namespace MemW01p
theorem _root_.solution
    {Ω : Set E} {u v : E → ℝ}
    (hu : MemW01p 2 u Ω) (hv : MemW01p 2 v Ω) :
    MemW01p 2 (fun x => u x - v x) Ω := by
  simpa [sub_eq_add_neg, Pi.smul_apply, smul_eq_mul] using hu.add (hv.smul (-1))
end MemW01p
end DeGiorgi
