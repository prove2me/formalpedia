-- Prove2me | solution 1 for GlobalTheory.PELFromSiegel.fromC_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:19:50.066859+00:00
-- url     : https://prove2.me/submissions/9e4966a9-88f9-45aa-8074-bd5ab418eade

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_86.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPELTripleOfDenseFibresStatement
import Definitions.hex_56.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelExtensionOverDvrStatement
import Definitions.hex_e7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PelObjectFibreFromComplexCharZeroStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_35.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumModuliFamily
import Theorems.hex_7b.hex_aa.Thm_GlobalTheory_PELFromSiegel_exists_cast
import Theorems.hex_1d.hex_be.Thm_GlobalTheory_T_thetaLevelPullback_id_comp_cancel
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068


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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.PELFromSiegel
namespace GlobalTheory.PELFromSiegel
theorem _root_.solution {o : Type} [CommRing o] {g k : ℕ} {J : Type} {b : TBase o k} {S S' : Scheme.{0}} {s : S ⟶ Sp o}
    {s' : S' ⟶ Sp o} {em : o →+* ℂ} {C : TObj g k J b (spMap em) → Prop} {t : TObj g k J b s} {t' : TObj g k J b s'}
    {f : S' ⟶ S} (hs : s' = f ≫ s) (h : TMap t' t f) {K : Type} [Field K] {x : Sp K ⟶ S'} (hx : FromC em C t' x) :
    FromC em C t (x ≫ f) := by
  obtain ⟨K₀, _, β, i, j, t₀, tx, tc, h1, h2, h3, h4, h5, h6⟩ := hx
  have e : x ≫ s' = (x ≫ f) ≫ s := by rw [hs, Category.assoc]
  obtain ⟨u, hu⟩ := exists_cast e tx
  exact ⟨K₀, _, β, i, j, t₀, u, tc, h1, e ▸ h2,
    hu _ _ _ _ (((GlobalTheory.T.thetaLevelPullback_id_comp_cancel o g k J b S S' (Sp K) s s' _ t t' tx).2 f x h).1 h3), hu _ _ _ _ h4, h5, h6⟩
end GlobalTheory.PELFromSiegel
