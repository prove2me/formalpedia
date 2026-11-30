-- Prove2me | solution 1 for GlobalTheory.EndOnTorsion.exists_isLocus_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:54:55.72398+00:00
-- url     : https://prove2.me/submissions/6e2c1e46-a077-458b-8c01-0d5fdda7d08a

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_EndOnTorsion_isLocus_zero
import Theorems.hex_1c.hex_a8.Thm_GlobalTheory_nonzeroLocus_secPull
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EndOnTorsion
open CechPic LBGerm TorsionZero
variable {X Y : Scheme.{0}}
namespace GlobalTheory.EndOnTorsion
theorem _root_.solution {M : LB X} (hM : M.IsLB) {σ I : Type} (s : σ → M.Sec)
    (hs : ⨆ i, nonzeroLocus (s i) = ⊤) (h : I → (Y ⟶ X)) (y : Y) (T : Finset I) :
    ∃ W, y ∈ W ∧ IsLocus (∑ k ∈ T, pull (h k) (cls M hM)) W := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨⊤, trivial, isLocus_zero⟩
  | insert k T hk ih =>
    obtain ⟨W, hy, hW⟩ := ih
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (show h k y ∈ ⨆ i, nonzeroLocus (s i) by rw [hs]; trivial)
    rw [Finset.sum_insert hk]
    exact ⟨h k ⁻¹ᵁ nonzeroLocus (s i) ⊓ W, ⟨hi, hy⟩, IsLocus.add
      ⟨_, pull_isLB hM _, secPull (s i) (h k), rfl, nonzeroLocus_secPull _ _⟩ hW⟩
end GlobalTheory.EndOnTorsion
