-- Prove2me | solution 1 for Formalism.L2.Geo.FormsPkg.incS_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:37:16.917187+00:00
-- url     : https://prove2.me/submissions/1a21d358-7b08-4884-80e0-500c0c1b7346

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_47.hex_ee.Def_Formalism_LocalToGlobal_LatticeGeometry_ArVolEqOfNef
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_a7.hex_6c.Def_Formalism_LocalToGlobal_LatticeGeometry_InstAddCommSemigroupWt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Geo
attribute [instance] FormsPkg.fKO FormsPkg.nfKO FormsPkg.acgC FormsPkg.modC FormsPkg.fdC
  FormsPkg.modOC FormsPkg.towC FormsPkg.acgF FormsPkg.modF
open Formalism.L2.Geo.FormsPkg
variable {D : D7} {G : DV.Geo D.what₂.LL} {NW : ℕ → ℕ} {CompW : ℕ → Type} [∀ j, Fintype (CompW j)]
  {algW : ∀ j, AlgPkg G D.what₂.Tau (NW j) (CompW j)} {PtY : ℕ → ℕ → Type}
  (P : FormsPkg D G NW CompW algW PtY)
namespace Formalism.L2.Geo.FormsPkg
theorem _root_.solution {j : ℕ} (w w' : WeightFamilies.Wt D j) (F : P.Cusp j w) (F' : P.Cusp j w') :
    ∃ H : P.Cusp j (WeightAlgebra.wadd w w'), P.incS j w F * P.incS j w' F' = P.incS j (WeightAlgebra.wadd w w') H :=
  ⟨_, P.incS_mul_eq F F'⟩
end Formalism.L2.Geo.FormsPkg
