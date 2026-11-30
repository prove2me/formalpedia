-- Prove2me | solution 1 for GlobalTheory.LieEigen.prodPts_prodPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:34:15.761793+00:00
-- url     : https://prove2.me/submissions/3d696469-4207-4811-855f-dfc59f97c361

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Theorems.hex_bb.hex_44.Thm_GlobalTheory_LieEigen_prodPts_smul
import Theorems.hex_44.hex_66.Thm_GlobalTheory_SqZero_comp_lieExp
import Theorems.hex_32.hex_00.Thm_GlobalTheory_SqZero_lieExp_add
import Theorems.hex_3d.hex_b8.Thm_GlobalTheory_SqZero_lieExp_congr
import Theorems.hex_0b.hex_51.Thm_GlobalTheory_SqZero_prodPts_eq_lieExp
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LieEigen
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts scaleD dualMapR)
open GlobalTheory.SqZero (prodPts_eq_lieExp lieExp_add comp_lieExp lieExp_congr)
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {n : ℕ}
  {v : Fin n → (epsR R ⟶ G)}
namespace GlobalTheory.LieEigen
theorem _root_.solution (hv : ∀ i, IsTangent (v i)) {m : ℕ} (d : Fin m → R) (b : Fin m → Fin n → R) :
    prodPts d (fun i => prodPts (b i) v) = prodPts (∑ i, d i • b i) v := by
  have h := map_prod (tanHom hv) (fun i => Multiplicative.ofAdd (d i • b i)) Finset.univ
  rw [← ofAdd_sum] at h
  refine Eq.trans ?_ h.symm
  rw [prodPts, List.prod_ofFn]
  exact Finset.prod_congr rfl fun i _ => (prodPts_smul _ _).symm
end GlobalTheory.LieEigen
