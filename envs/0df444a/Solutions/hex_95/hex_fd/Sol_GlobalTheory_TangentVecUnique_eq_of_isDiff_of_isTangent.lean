-- Prove2me | solution 1 for GlobalTheory.TangentVecUnique.eq_of_isDiff_of_isTangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:53:54.327381+00:00
-- url     : https://prove2.me/submissions/6bb460f6-5ca4-4876-b38a-cfefac22c230

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_23.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnimodularSolCoords
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_cc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPeriodChange
import Theorems.hex_67.hex_63.Thm_GlobalTheory_ArchMetricCompare_eq_zero_of_isDiff
import Theorems.hex_7a.hex_f1.Thm_GlobalTheory_ArchMetricCompare_isDiff_zero
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_ArchMetricCompare_isTangent_zero
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_80.hex_39.Thm_GlobalTheory_TangentOrigin_tangent_mem_iff
import Theorems.hex_dd.hex_1a.Thm_GlobalTheory_TorusAlg_isDiff_zero
import Theorems.hex_44.hex_87.Thm_GlobalTheory_TorusAlg_isTangent_zero
import Theorems.hex_e0.hex_82.Thm_GlobalTheory_UnifLieBasis_isDiff_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TangentVecUnique
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory.CMTorsion
open GlobalTheory.WeierstrassCurve (scheme toSpec mapHom)
namespace GlobalTheory.TangentVecUnique
theorem _root_.solution : ∀ (A : Over (Sp ℂ)) [GrpObj A] (L : LB A.left) (n : ℕ) (u : HolUnif A L n)
    (v : epsR ℂ ⟶ A) (w w' : Fin n → ℂ), IsTangent v → u.IsDiff w v → u.IsDiff w' v → w = w' := by
  intro A _ L n u v w w' hv h h'
  have hd : u.IsDiff (w - w') (toUnit (epsR ℂ) ≫ η[A]) := by
    intro U h₁ f
    have hv₁ : ⊤ ≤ v.left ⁻¹ᵁ U := (GlobalTheory.TangentOrigin.tangent_mem_iff (u := u) hv U).2
      ((GlobalTheory.TangentOrigin.tangent_mem_iff (u := u) (GlobalTheory.ArchMetricCompare.isTangent_zero A) U).1 h₁)
    rw [GlobalTheory.ArchMetricCompare.isDiff_zero u U h₁ f, map_zero, map_sub, ← h U hv₁ f, ← h' U hv₁ f, sub_self]
  exact sub_eq_zero.1 (GlobalTheory.ArchMetricCompare.eq_zero_of_isDiff u hd)
end GlobalTheory.TangentVecUnique
