-- Prove2me | solution 1 for GlobalTheory.ToricRank.exists_matrix_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:29:10.509169+00:00
-- url     : https://prove2.me/submissions/f316b229-e575-4adb-949c-efa24fa5f647

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEqSmulOne
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_db.hex_2e.Thm_GlobalTheory_Diag_isLieBasis_dualBasis
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_Diag_isLieComb_iff
import Theorems.hex_48.hex_2a.Thm_GlobalTheory_LieEigen_prodPts_prodPts
import Theorems.hex_bb.hex_39.Thm_GlobalTheory_SqZero_existsUnique_lieMatrix
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ToricRank
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Serre GlobalTheory.EigenSplit GlobalTheory.LieEigen Matrix
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts)
open scoped CategoryTheory.Obj
namespace GlobalTheory.ToricRank
theorem _root_.solution {S X : Type} [CommRing S] [AddCommGroup X] {G : Over (Sp S)} [GrpObj G] [IsCommMonObj G]
    {g r : ℕ} {v : Fin g → (epsR S ⟶ G)} (hv : IsLieBasis v) (b : Module.Basis (Fin r) ℤ X)
    (i : splitTorus (Sp S) X ⟶ G) [IsMonHom i] :
    ∃ C : Matrix (Fin r) (Fin g) S, ∀ c : X →+ S, Diag.lieVec c ≫ i = prodPts ((fun k => c (b k)) ᵥ* C) v := by
  obtain ⟨C, hC, -⟩ := SqZero.existsUnique_lieMatrix i (Diag.isLieBasis_dualBasis (R := S) b).1 hv
  refine ⟨C, fun c => ?_⟩
  have e₀ : Diag.lieVec c = prodPts (fun k => c (b k)) fun k => Diag.lieVec (Diag.dualBasis S b k) :=
    (Chart.isLieComb_iff _ _ _).1 ((Diag.isLieComb_iff _ _ _).2
      (congrArg _ ((Diag.dualBasis S b).sum_repr c).symm))
  have e : Diag.lieVec c ≫ i = prodPts (fun k => c (b k)) fun k => Diag.lieVec (Diag.dualBasis S b k) ≫ i := by
    rw [e₀]
    refine (map_list_prod (IsMonHom.monoidHom i _) _).trans ?_
    rw [prodPts, List.map_ofFn]
    exact congrArg (fun f => (List.ofFn f).prod) (funext fun k => Category.assoc _ _ i)
  rw [e, funext fun i => (Chart.isLieComb_iff _ _ _).1 (hC i), vecMul_eq_sum]
  exact prodPts_prodPts hv.1 _ fun i => C i
end GlobalTheory.ToricRank
