-- Prove2me | solution 1 for GlobalTheory.TorusQuotientLift.exists_affine_unitWts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:05:32.758519+00:00
-- url     : https://prove2.me/submissions/f431e28c-10bc-4979-a66c-21501cb0ef9c

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_d9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfIsAffinePullbackQuotientOfIsNilpotent
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_70.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableOfSurjective
import Definitions.hex_af.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfRingMaps
import Definitions.hex_64.hex_66.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KerAppEqMapAppLEOfIsPullback
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusQuotientSchemeOverNilpotentThickening
import Theorems.hex_85.hex_69.Thm_GlobalTheory_TorusQuotientLift_unitWts_mono
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory.UU GlobalTheory.AffineThickening
noncomputable section
open GlobalTheory GlobalTheory.TorusQuotientLift
open MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S S' : Scheme.{0}} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G']
variable {i : splitTorus S X ⟶ G} {i' : splitTorus S' X ⟶ G'} {V : G.left.Opens} {V' : G'.left.Opens}
namespace GlobalTheory.TorusQuotientLift
theorem _root_.solution [Module.Finite ℤ X] (Q : TQ G X) (b : Q.B.left) :
    ∃ U : Q.B.left.Opens, (IsAffineOpen U ∧ ∀ χ, χ ∈ unitWts Q.i (Q.q.left ⁻¹ᵁ U)) ∧ b ∈ U := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := X)
  choose V hb hV using Q.loc b
  have hb' : b ∈ s.inf V := by
    refine Finset.inf_induction (p := fun O : Q.B.left.Opens => b ∈ O) trivial (fun _ h _ h' => ⟨h, h'⟩) fun χ _ => hb χ
  obtain ⟨_, ⟨U, hU, rfl⟩, hbU, hle⟩ :=
    Q.B.left.isBasis_affineOpens.exists_subset_of_mem_open hb' (s.inf V).isOpen
  refine ⟨U, ⟨hU, fun χ => ?_⟩, hbU⟩
  have : Submodule.span ℤ (s : Set X) ≤ (unitWts Q.i (Q.q.left ⁻¹ᵁ U)).toIntSubmodule := Submodule.span_le.2
    fun χ hχ => unitWts_mono (Q.q.left.preimage_mono ((show U ≤ s.inf V from hle).trans (Finset.inf_le hχ))) (hV χ)
  exact this (hs ▸ Submodule.mem_top)
end GlobalTheory.TorusQuotientLift
