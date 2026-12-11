-- Prove2me | solution 1 for GlobalTheory.LocM.Cht.extendSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:47:45.813886+00:00
-- url     : https://prove2.me/submissions/50c06602-9324-44b7-8ffb-61585cf33476

import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartExtensionHolds
import Theorems.hex_79.hex_a5.Thm_GlobalTheory_LocM_Cht_exists_pt_of_range
import Theorems.hex_fa.hex_65.Thm_GlobalTheory_LocM_Cht_exists_ptAt
import Theorems.hex_83.hex_ca.Thm_GlobalTheory_LocM_Cht_exists_ptAt_gen
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht
noncomputable section
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}
namespace GlobalTheory.LocM.Cht
theorem _root_.solution : ExtendSt := by
  intro E _ _ _ H Dw Xo p W Y i₀
  exact ⟨fun i k _ x hx => exists_pt_of_range i k x hx, fun Z C z hz => exists_ptAt Z C z hz,
    fun Z C w alg hw hws => exists_ptAt_gen Z C w alg hw hws⟩
end GlobalTheory.LocM.Cht
