-- Prove2me | solution 1 for Formalism.MainNotions.G.PolBridge.mem_iSup_iso_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:34:12.279312+00:00
-- url     : https://prove2.me/submissions/ea7e4bac-39ca-4a78-96db-fdbf596fe032

import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.PolBridge
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]
namespace Formalism.MainNotions.G.PolBridge
theorem _root_.solution (Lt : Letters (Fin N)) (S : Set (Fin N))
    (e : (Fin r → ℤ) → Module.End K (MvPolynomial (Fin N × Fin r) K)) (he : ∀ mu, IsIsoProj (glOps K r Lt S) mu (e mu))
    (hdec : ∀ G : MvPolynomial (Fin N × Fin r) K, ∃ T : Finset (Fin r → ℤ),
      G = ∑ mu ∈ T, e mu G ∧ ∀ mu, e mu G ∈ isoSub (glOps K r Lt S) mu)
    (pi : Set (Fin r → ℤ)) (G : MvPolynomial (Fin N × Fin r) K) :
    G ∈ (⨆ lam ∈ pi, isoSub (glOps K r Lt S) lam) ↔ ∀ mu, e mu G ≠ 0 → mu ∈ pi := by
  constructor
  · intro hG mu hmu
    by_contra hpi
    apply hmu
    have hle : (⨆ lam ∈ pi, isoSub (glOps K r Lt S) lam) ≤ LinearMap.ker (e mu) := by
      refine iSup₂_le fun lam hlam => ?_
      intro x hx
      have hne : lam ≠ mu := fun h => hpi (h ▸ hlam)
      have he' := he mu
      unfold IsIsoProj at he'
      exact LinearMap.mem_ker.2 (he'.2 lam hne x hx)
    exact LinearMap.mem_ker.1 (hle hG)
  · intro h
    obtain ⟨T, hT, hmem⟩ := hdec G
    rw [hT]
    refine Submodule.sum_mem _ fun mu _ => ?_
    by_cases h0 : e mu G = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · exact (le_iSup₂ (f := fun lam (_ : lam ∈ pi) => isoSub (glOps K r Lt S) lam) mu (h mu h0)) (hmem mu)
end Formalism.MainNotions.G.PolBridge
