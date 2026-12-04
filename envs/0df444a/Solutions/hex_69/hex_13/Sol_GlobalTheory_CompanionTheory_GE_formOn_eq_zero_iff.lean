-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.formOn_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:18:59.92269+00:00
-- url     : https://prove2.me/submissions/cbac4d0e-650b-4970-8499-c43acbb885dc

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_25.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningSectionHomogeneousForm
import Theorems.hex_82.hex_23.Thm_GlobalTheory_ProjSpace_formOn_chart_inj
import Theorems.hex_c8.hex_26.Thm_GlobalTheory_ProjSpace_formOn_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace Sp spMap)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE
namespace GlobalTheory.CompanionTheory.GE
theorem _root_.solution {R : Type} [CommRing R] {N : ℕ} (k : Fin (N + 1))
    {V : (PSpace R N).Opens} (hV : V = GlobalTheory.ProjSpace.chart R N k) (hle : V ≤ GlobalTheory.ProjSpace.chart R N k)
    {n : ℕ} {f : MvPolynomial (Fin (N + 1)) R} (hf : f.IsHomogeneous n) :
    GlobalTheory.ProjSpace.formOn V k hle n f hf = 0 ↔ f = 0 := by
  subst hV
  rw [← GlobalTheory.ProjSpace.formOn_zero (U := GlobalTheory.ProjSpace.chart R N k) (i := k) (hi := le_rfl) (n := n)]
  exact GlobalTheory.ProjSpace.formOn_chart_inj R N k hf _
end GlobalTheory.CompanionTheory.GE
