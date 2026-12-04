-- Prove2me | solution 1 for GlobalTheory.PsiAbelian.exists_frac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:50:52.574541+00:00
-- url     : https://prove2.me/submissions/2d84c7b0-08ee-40aa-b537-0f9a3dd54bb7

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtensionStatement
import Definitions.hex_06.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReductionStatement
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbeddingStatement
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnAbelianLocusUniformisation
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.PsiAbelian
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PsiAbelian
theorem _root_.solution {V : (Sp R).Opens} {P : Sp R} (hP : P ∈ V) (r : Γ(Sp R, V)) :
    ∃ (s : R) (c : R) (V' : (Sp R).Opens) (l : V' ≤ V), P ∈ V' ∧ s ∉ (P : PrimeSpectrum R).asIdeal ∧
      DegPre.toOpen V' s * ((Sp R).presheaf.map (homOfLE l).op).hom r = DegPre.toOpen V' c := by
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hf, l⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hP V.isOpen
  let sI := Scheme.ΓSpecIso (CommRingCat.of R)
  have hb : (Sp R).basicOpen (sI.inv.hom f) = PrimeSpectrum.basicOpen f := basicOpen_eq_of_affine (R := CommRingCat.of R) f
  have l' : (Sp R).basicOpen (sI.inv.hom f) ≤ V := hb ▸ l
  have := (isAffineOpen_top (Sp R)).isLocalization_basicOpen (sI.inv.hom f)
  obtain ⟨⟨c, _, n, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers (sI.inv.hom f))
    (S := Γ(Sp R, (Sp R).basicOpen (sI.inv.hom f))) (((Sp R).presheaf.map (homOfLE l').op).hom r)
  refine ⟨f ^ n, sI.hom.hom c, _, l', hb ▸ hf, fun h => hf (P.2.mem_of_pow_mem n h), ?_⟩
  rw [mul_comm]
  have e₁ : sI.inv.hom (sI.hom.hom c) = c := sI.hom_inv_id_apply c
  show _ * ((Sp R).presheaf.map _).hom (sI.inv.hom (f ^ n)) = ((Sp R).presheaf.map _).hom (sI.inv.hom (sI.hom.hom c))
  rw [e₁, map_pow sI.inv.hom]
  exact e
end GlobalTheory.PsiAbelian
