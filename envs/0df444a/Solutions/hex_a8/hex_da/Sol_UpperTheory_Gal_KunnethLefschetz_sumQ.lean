-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.sumQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:55.167694+00:00
-- url     : https://prove2.me/submissions/e182d344-6337-4222-900b-64e6d41366f4

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_da.hex_a3.Def_Development_EtaleCohomology_EtaleTrace_FrobTraceOf
import Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct DirectSum
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz
variable (h1 : ProjBC) (h2 : SumCl) (h5 : SumHl) (h6 : PiBC) (hQ : QDual) (hS : InSum)
  {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
include h5 h6 hS
namespace UpperTheory.Gal.KunnethLefschetz
theorem _root_.solution {X : Scheme.{0}} {r : ℕ} {Y : Fin r → Scheme.{0}} (j : ∀ s, Y s ⟶ X) (hj : IsSum j) (n : ℤ) :
    Function.Bijective fun (x : V l X n) (s : Fin r) => pb l (j s) n x :=
  h6 l r _ _ (fun s => pullHl l (sch.map (j s)) n 0) (h5 hS l j hj n)
end UpperTheory.Gal.KunnethLefschetz
