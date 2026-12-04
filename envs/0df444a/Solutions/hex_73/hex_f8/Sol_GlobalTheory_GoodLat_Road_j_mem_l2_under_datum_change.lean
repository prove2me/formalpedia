-- Prove2me | solution 1 for GlobalTheory.GoodLat.Road.j_mem_l2_under_datum_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:25.125603+00:00
-- url     : https://prove2.me/submissions/47cc2ded-742e-4736-acf8-d080ef42479c

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Theorems.hex_d4.hex_66.Thm_GlobalTheory_GoodLat_Road_memLp_kapRec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
variable {D : D7} {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Comp : Type} (V : TH.HSp D)
  {K : Type} [Field K] {C : Type} [AddCommGroup C] [Module K C] (σ : K →+* ℂ)
  {X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data E r} (rd : C →ₛₗ[σ] FDSec X)
  (dict : Formalism.L2.Theta.GA D V → Σ c, ReciprocityTheory.ChartRestriction.G.FD.Frame (X c).Ψ r) (mu : Formalism.L2.Theta.GA D V → ℂ)
namespace GlobalTheory.GoodLat.Road
theorem _root_.solution (h : JMemL2 (D := D) V σ rd dict mu) : JMemL2 (D := kapRec D) V σ rd dict mu := fun f =>
  memLp_kapRec (φ := jFn (D := D) V σ rd dict mu f) (h f)
end GlobalTheory.GoodLat.Road
