-- Prove2me | solution 3 for UnitaryProducts.evolDeriv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:35:50.454655+00:00
-- url     : https://prove2.me/submissions/cb01b122-0a85-4280-822e-30ba6a48872f

module
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open scoped Real
open NormedSpace Complex Set MeasureTheory UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
theorem solution (X E : 𝕄) :
    evolDeriv X E = -I • (evol X 1 * phiSeries (I • adL X) E) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold evolDeriv; try unfold evol; try unfold phiSeries; first | rfl | simp_all | ring | omega | grind | aesop)
