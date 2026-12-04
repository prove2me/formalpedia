-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.IsProjSurface.finiteCoh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:31:09.332649+00:00
-- url     : https://prove2.me/submissions/ab4bba9a-997d-4ebc-861c-6d3770fe984b

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_a1.hex_1a.Thm_GlobalTheory_VB_isVB_structureModule


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
variable {k : Type} [Field k] {T : Scheme.{0}} [Algebra k Γ(T, ⊤)] {E F : T.Modules} {r : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
namespace IsProjSurface
theorem _root_.solution (hT : IsProjSurface k T) (h : IsVB E r) :
    FiniteCoh k E ∧ FiniteCoh k (dual E) ∧ FiniteCoh k (structureModule T) :=
  have := h.isFiniteQC
  have := h.dual.isFiniteQC
  have := (isVB_structureModule T).isFiniteQC
  ⟨finiteCoh_of_isProjOver (algebraMap_eq_strHom k T) _ hT.isProjOver,
    finiteCoh_of_isProjOver (algebraMap_eq_strHom k T) _ hT.isProjOver,
    finiteCoh_of_isProjOver (algebraMap_eq_strHom k T) _ hT.isProjOver⟩
end IsProjSurface
end GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
