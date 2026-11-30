-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartFin.mem_chRing_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:27:49.795231+00:00
-- url     : https://prove2.me/submissions/d5ee01e7-74a9-4599-9867-99eb6c405fc7

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_85.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompat
import Theorems.hex_fc.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_genMap_germ
import Theorems.hex_e9.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_exists_secVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartFin
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField TopologicalSpace
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.ChartFin
theorem _root_.solution {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω} (M : PModel o x) {c : κ}
    (hc : x c ≠ 0) {U : M.X.Opens} (hU : ∀ q : M.X, q ∈ U ↔ ∃ h : genPt M.ξ ⤳ q, InChart M.ξ x c ⟨q, h⟩)
    (h : genPt M.ξ ∈ U) (a : Ω) : a ∈ chRing o x c ↔ ∃ s : Γ(M.X, U), secVal M.ξ U h s = a := by
  rw [chRing, M.tie.ring c hc a]
  constructor
  · intro H
    refine exists_secVal M.all M.tie.gen.inj U h a fun q hq => ?_
    obtain ⟨h', hi⟩ := (hU q).1 hq
    exact H _ hi
  · rintro ⟨s, rfl⟩ p hp
    have hq : p.1 ∈ U := (hU p.1).2 ⟨p.2, hp⟩
    exact ⟨_, genMap_germ M.ξ h hq p.2 s⟩
end GlobalTheory.CompanionTheory.Ar.ChartFin
