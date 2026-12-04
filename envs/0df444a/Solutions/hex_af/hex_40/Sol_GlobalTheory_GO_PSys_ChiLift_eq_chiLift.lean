-- Prove2me | solution 1 for GlobalTheory.GO.PSys.ChiLift.eq_chiLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:46:44.377393+00:00
-- url     : https://prove2.me/submissions/f168ca19-37a4-4276-869e-25dcbc9c3034

import Mathlib
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
open GlobalTheory.GO.PSys
variable {X : Fields} {n : ℕ} {lam : X.Tau → DomWeight n} {S : GSD X.K} (Y : PSys X n p lam S)
variable {P : Places p O Kf} (T : PlTie X P) (hn : n = P.m + 1)
namespace GlobalTheory.GO.PSys
namespace ChiLift
theorem _root_.solution (hp : p.Prime) {c : ℤ} (x : Y.ChiLift T c) : x = Y.chiLift T hp c := by
  haveI := (P.setting ⟨0, T.nV_pos_of_prime hp⟩).frac_O
  have h : x.χ = (Y.chiLift T hp c).χ := by
    funext d
    ext g
    exact IsFractionRing.injective O Kf ((x.spec d g).trans ((Y.chiLift T hp c).spec d g).symm)
  cases x
  cases h
  rfl
end ChiLift
end GlobalTheory.GO.PSys
