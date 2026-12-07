-- Prove2me | solution 1 for GlobalTheory.VarPts.isClosed_fromSpec_of_isMaximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:40:58.924649+00:00
-- url     : https://prove2.me/submissions/e9fbfcbd-a2ab-4608-b2dc-c13fca2b18e4

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_76.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedFromSpecOfIsMaximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.VarPts
namespace GlobalTheory.VarPts
theorem _root_.solution : ∀ (F : Type) [Field F] (Y : Var F) (V : Y.X.Opens) (hV : IsAffineOpen V) (p : PrimeSpectrum Γ(Y.X, V)),
    p.asIdeal.IsMaximal → IsClosed ({hV.fromSpec p} : Set Y.X) := by
  intro F _ Y V hV p hp
  have : LocallyOfFiniteType Y.str := inferInstance
  have : JacobsonSpace Y.X := LocallyOfFiniteType.jacobsonSpace Y.str
  have he : Topology.IsOpenEmbedding hV.fromSpec := hV.fromSpec.isOpenEmbedding
  have hc : p ∈ closedPoints (Spec Γ(Y.X, V)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).2 hp
  rw [← he.preimage_closedPoints] at hc
  exact hc
end GlobalTheory.VarPts
