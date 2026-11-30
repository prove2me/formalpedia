-- Prove2me | solution 1 for GlobalTheory.FullSiegel.onto_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:09:54.843276+00:00
-- url     : https://prove2.me/submissions/3f29741a-ff00-493c-8777-01946d80359a

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_29.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenOfIsLocallyNoetherian
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_95.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionOfCharZero
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.FullSiegel
open CechPic
namespace GlobalTheory.FullSiegel
theorem _root_.solution {La Q Q' : Type} [AddCommGroup La] [Group Q] [Group Q'] {N m : ℕ} (hm : m ≠ 0) {l : La → Q}
    {l' : La → Q'} (hl : ∀ a c, l (a + c) = l a * l c) (hl' : ∀ a c, l' (a + c) = l' a * l' c)
    (hk : ∀ a, l a = 1 ↔ l' a = 1) (ht : ∀ a, l' a ^ N = 1) (onto : ∀ x, x ^ N = 1 ↔ ∃ a, l a = x)
    (c : Nat.card {x : Q // x ^ N = 1} = m) (c' : Nat.card {x : Q' // x ^ N = 1} = m) (y : Q') (hy : y ^ N = 1) :
    ∃ a, l' a = y := by
  let φ : Multiplicative La →* Q := MonoidHom.mk' (fun x => l x.toAdd) fun x y => hl _ _
  let φ' : Multiplicative La →* Q' := MonoidHom.mk' (fun x => l' x.toAdd) fun x y => hl' _ _
  have e : φ.ker = φ'.ker := Subgroup.ext fun a => hk _
  have r : (φ.range : Set Q) = {x | x ^ N = 1} := Set.ext fun x => (onto x).symm
  have e₁ : Nat.card φ'.range = m := by
    rw [← Subgroup.index_ker, ← e, Subgroup.index_ker, ← c]
    exact congrArg (fun s : Set Q => Nat.card s) r
  have fin : ({x | x ^ N = 1} : Set Q').Finite := Nat.finite_of_card_ne_zero (c'.trans_ne hm)
  have r' : (φ'.range : Set Q') = {x | x ^ N = 1} :=
    Set.eq_of_subset_of_ncard_le (by rintro _ ⟨a, rfl⟩; exact ht _) (c'.trans e₁.symm).le fin
  exact r'.ge hy
end GlobalTheory.FullSiegel
