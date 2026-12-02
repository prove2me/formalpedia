-- Prove2me | solution 1 for DeGiorgi.isSubsolution_memW1p
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:53:11.452611+00:00
-- url     : https://prove2.me/submissions/6dcb2be7-f9ce-48c9-978d-357eb07d58ab

import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution {Ω : Set E} {A : EllipticCoeff d Ω} {u : E → ℝ}
    (h : IsSubsolution A u) : MemW1p 2 u Ω :=
  h.left
end DeGiorgi
