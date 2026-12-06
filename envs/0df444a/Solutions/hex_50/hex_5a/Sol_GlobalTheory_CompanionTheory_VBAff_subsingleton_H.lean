-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.VBAff.subsingleton_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:08:52.681514+00:00
-- url     : https://prove2.me/submissions/29a46de7-c158-41ef-a7bd-543b2232d82d

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_92.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_AffineVanishing
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_e7.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverHigherCohomologyVanishes
import Theorems.hex_56.hex_5c.Thm_GlobalTheory_CompanionTheory_VBAff_subsingleton_H_of_isAffine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VBAff
namespace GlobalTheory.CompanionTheory.VBAff
theorem _root_.solution : ∀ {O : Type} [CommRing O] {X : Scheme.{0}} (str : ∀ W : X.Opens, O →+* Γ(X, W)) (W : X.Opens) (hW : IsAffineOpen W)
    {ι : Type} [Fintype ι] (U : ι → X.Opens) (hU : (⨆ α, U α) = W) (ha : ∀ n (i : Fin (n + 1) → ι), IsAffineOpen (capO U i))
    (K : Cos.{1} O) (V : VB str U K) (p : ℕ), Subsingleton (K.cx.H (p + 1)) := by
  intro O _ X str W hW ι _ U hU ha K V p
  haveI : IsAffine W.toScheme := hW
  have hUW (α : ι) : U α ≤ W := hU ▸ le_iSup U α
  refine subsingleton_H_of_isAffine (X := W.toScheme) (U := fun α => W.ι ⁻¹ᵁ U α) ?_ ?_
    (restrictVB W hUW V) p
  · rw [← Scheme.Hom.preimage_iSup, hU]
    exact Scheme.Opens.ι_preimage_self W
  · intro n i
    rw [← W.ι.isAffineOpen_iff_of_isOpenImmersion]
    exact (image_capO W hUW i).symm ▸ ha n i
end GlobalTheory.CompanionTheory.VBAff
