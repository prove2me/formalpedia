-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellCongr.leviProj_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:37:00.612476+00:00
-- url     : https://prove2.me/submissions/9f8dfed7-ce9e-48f9-9d09-170409861964

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_fe.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalTwistOfJacquetConstituentEmptyBlock
import Definitions.hex_5e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellLeviTensorDecomposition
import Theorems.hex_1c.hex_3e.Thm_GlobalTheory_CompanionTheory_CellCongr_levR_apply
import Theorems.hex_36.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_leviProj
import Theorems.hex_c1.hex_2a.Thm_GroundTheory_Automorphic_Parabolic_leviProj_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.EmptyFirstBlock
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellCongr
open Matrix
variable {R : Type} [CommRing R] {n α : Type} [Fintype n] [DecidableEq n] [Fintype α] [LinearOrder α]
  {d d' : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Fintype (d' a)]
  [∀ a, DecidableEq (d' a)]
namespace GlobalTheory.CompanionTheory.CellCongr
theorem _root_.solution (e : (Σ a, d a) ≃ n) (e' : (Σ a, d' a) ≃ n) (h : ∀ a, d a ≃ d' a)
    (p : parab R e) (q : parab R e') (hq : (q : GL n R) = reindexGL (sg e e' h) p) :
    leviProj R e' q = levR R h (leviProj R e p) := by
  funext a
  ext i j
  obtain ⟨i, rfl⟩ := (h a).surjective i
  obtain ⟨j, rfl⟩ := (h a).surjective j
  rw [levR_apply, leviProj_apply, leviProj_apply, hq, reindex_sg_apply]
end GlobalTheory.CompanionTheory.CellCongr
