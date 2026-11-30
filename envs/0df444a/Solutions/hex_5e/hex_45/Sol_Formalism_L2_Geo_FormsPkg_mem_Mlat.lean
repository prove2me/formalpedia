-- Prove2me | solution 1 for Formalism.L2.Geo.FormsPkg.mem_Mlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:39:59.747491+00:00
-- url     : https://prove2.me/submissions/fe8b15a6-cc05-466c-bea5-341742999bd7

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
theorem _root_.solution {j : ℕ} {w : WeightFamilies.Wt D j} (F : P.Cusp j w) :
    F ∈ P.Mlat j w ↔ ∀ la (y : P.Pt j la), 0 ≤ P.vAtC j la y w F := Iff.rfl
end Formalism.L2.Geo.FormsPkg
