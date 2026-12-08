-- Prove2me | solution 3 for GlobalTheory.IndefiniteRowSideFullHecke.GoodUniformizationCusps.mem_cusp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:40:53.082611+00:00
-- url     : https://prove2.me/submissions/2630620e-af30-4bbf-93a7-da5bfd3e0e33

import Mathlib
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_88.hex_fa.Def_Formalism_LocalToGlobal_ProjectiveLattices_JFDFree
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_c6.hex_10.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CuspMultiplicationClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodUniformizationCusps
open NumberField Formalism.L2.Pj Formalism.L2.PjFree ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
theorem solution (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (hn : Even n)
    (f : Rul Xo c) : f ∈ Cusp U a n hn ↔ f ∈ sec Xo c a n ∧
      ∀ σ : c.F →+* ℂ, GoodEmb c σ → IsHolCusp (U σ).X (laU (U σ) a n) (rdU (U σ) f) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold c.F; try unfold GoodEmb; try unfold IsHolCusp; first | tauto | simp_all | grind | aesop)
