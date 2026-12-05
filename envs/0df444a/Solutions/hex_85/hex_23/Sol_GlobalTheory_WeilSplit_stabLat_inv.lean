-- Prove2me | solution 1 for GlobalTheory.WeilSplit.stabLat_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:18:05.300981+00:00
-- url     : https://prove2.me/submissions/5013cff8-1046-498e-b006-e55ab16e1c7f

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Theorems.hex_a0.hex_18.Thm_GlobalTheory_WeilSplit_keep_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {D : D7}
open GlobalTheory.AdelicLatMove (mt_mul mt_one)
variable {b : AE D} (hb : b * b = b) (hc : cA D b = b)
variable {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
theorem solution {V : HSp D} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {g : GA D V}
    (hg : GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice.StabLat V Λ g) : GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice.StabLat V Λ g⁻¹ := by
  unfold GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice.StabLat
  rw [MonoidHom.map_inv]
  exact keep_inv (fun y => y ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ) _ hg
