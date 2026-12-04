-- Prove2me | solution 1 for GlobalTheory.Cartier.Presents.sameImage_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:09:03.046909+00:00
-- url     : https://prove2.me/submissions/aa2e7416-023b-49a3-9188-530debebf63c

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Theorems.hex_6d.hex_60.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_generatesAt_aeval_iff
import Theorems.hex_b8.hex_87.Thm_GlobalTheory_Cartier_Presents_generatesAt_aeval_iff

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.Adelic
open GlobalTheory GlobalTheory.Cartier
open GlobalTheory.Cartier.Presents
open CartierDiv
variable {k : Type} [Field k] {S : LinSys k} [IsIntegral S.Y] [Algebra k S.Y.functionField]
  [IsScalarTower k Γ(S.Y, ⊤) S.Y.functionField] {D : CartierDiv S.Y}
  {r : S.L.ι → S.Y.functionFieldˣ} (h : Presents D S.L r)
namespace GlobalTheory.Cartier.Presents
theorem _root_.solution (y y' : S.Y) : D.SameImage k h.ratSet y y' ↔ S.SameImage y y' := by
  refine ⟨fun e d g hg => ?_, fun e n b hb d g hg => ?_⟩
  · rw [← h.generatesAt_aeval_iff, ← h.generatesAt_aeval_iff]
    exact e _ _ (fun j => ⟨j, rfl⟩) d g hg
  · choose σ hσ using hb
    have := e d _ (hg.rename_isHomogeneous (f := σ))
    rwa [← h.generatesAt_aeval_iff, ← h.generatesAt_aeval_iff, aeval_rename,
      show (fun j => h.rat (S.b j)) ∘ σ = b from funext hσ] at this
end GlobalTheory.Cartier.Presents
