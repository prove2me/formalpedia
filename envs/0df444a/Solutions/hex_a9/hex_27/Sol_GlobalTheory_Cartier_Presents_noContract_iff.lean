-- Prove2me | solution 1 for GlobalTheory.Cartier.Presents.noContract_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:18:45.427119+00:00
-- url     : https://prove2.me/submissions/70e5381b-ba5c-4d7f-b389-19650be8296d

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Theorems.hex_ee.hex_80.Thm_GlobalTheory_Cartier_CartierDiv_BasePointFree_not_isBasePoint
import Theorems.hex_81.hex_eb.Thm_GlobalTheory_Cartier_Presents_mem_of_mem_ratSet
import Theorems.hex_db.hex_4e.Thm_GlobalTheory_Cartier_Presents_basePointFree_iff
import Theorems.hex_a8.hex_b8.Thm_GlobalTheory_Cartier_Presents_sameImage_iff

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
theorem _root_.solution (hb : S.BasePointFree) (bd : Set S.Y) :
    D.NoContract k h.ratSet bd ↔ S.NoContract bd := by
  have hn := (h.basePointFree_iff.2 hb).not_isBasePoint
  have e (C : Set S.Y) : D.Contracts k h.ratSet C ↔ S.Contracts C :=
    forall₄_congr fun y _ y' _ => by rw [imp_iff_right (hn y), imp_iff_right (hn y'), sameImage_iff]
  exact ⟨fun c C h₁ h₂ h₃ h₄ => (e C).not.1 (c.2 C h₁ h₂ h₃ h₄),
    fun c => ⟨h.mem_of_mem_ratSet, fun C h₁ h₂ h₃ h₄ => (e C).not.2 (c C h₁ h₂ h₃ h₄)⟩⟩
end GlobalTheory.Cartier.Presents
