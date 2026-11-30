-- Prove2me | solution 1 for PositivityTheory.Xgn.GeometricOfPeriods.mem_range_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:51:31.236177+00:00
-- url     : https://prove2.me/submissions/9dfe0afa-11fc-450a-8e5c-317415a3b785

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsContraction
import Definitions.hex_28.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SameCompOfIsHolTo
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Definitions.hex_c1.hex_4d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LocallyQuasiFiniteSpMap
import Theorems.hex_cf.hex_95.Thm_PositivityTheory_Xgn_GeometricOfPeriods_exists_point
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GeometricOfPeriods
open Polynomial TensorProduct
namespace PositivityTheory.Xgn.GeometricOfPeriods
theorem _root_.solution {F R : Type} [Field F] [CharZero F] [Algebra F ℂ] [CommRing R] [IsDomain R] [Algebra F R]
    [Algebra.FiniteType F R]
    (h : ∀ p q : R →ₐ[F] ℂ, ∀ e : ℂ ⊗[F] R, IsIdempotentElem e →
      Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) p (fun _ _ => Commute.all _ _) e =
        Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) q (fun _ _ => Commute.all _ _) e)
    (f : R) (hf : IsIntegral F f) : f ∈ (algebraMap F R).range := by
  have hirr := minpoly.irreducible hf
  have hsep : (minpoly F f).Separable := hirr.separable
  have key : ∀ r r' : ℂ, aeval r (minpoly F f) = 0 → aeval r' (minpoly F f) = 0 → r = r' := by
    intro r r' hr hr'
    obtain ⟨p, hp⟩ := exists_point f hf r hr
    obtain ⟨q, hq⟩ := exists_point f hf r' hr'
    have hroot : ((minpoly F f).map (algebraMap F ℂ)).IsRoot r := by
      rwa [IsRoot.def, eval_map_algebraMap]
    obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hroot
    have hs : ((X - C r) * g).Separable := hg ▸ hsep.map
    have hgr : g.eval r ≠ 0 := by
      intro h0
      have h1 : (X - C r) ∣ g := dvd_iff_isRoot.mpr h0
      exact not_isUnit_X_sub_C r (hs.isCoprime.isUnit_of_dvd' dvd_rfl h1)
    let t : ℂ ⊗[F] R := 1 ⊗ₜ f
    have ht : aeval t ((X - C r) * g) = 0 := by
      rw [← hg, aeval_map_algebraMap]
      have := aeval_algHom_apply (Algebra.TensorProduct.includeRight (R := F) (A := ℂ) (B := R)) f (minpoly F f)
      rw [minpoly.aeval, map_zero] at this
      exact this
    obtain ⟨k, hk⟩ : (X - C r) ∣ g - C (g.eval r) := X_sub_C_dvd_sub_C_eval
    have hidem : IsIdempotentElem (aeval t (C (g.eval r)⁻¹ * g)) := by
      have e1 : (C (g.eval r)⁻¹ * g) * (C (g.eval r)⁻¹ * g) =
          C (g.eval r)⁻¹ * g + (C (g.eval r)⁻¹ * C (g.eval r)⁻¹ * k) * ((X - C r) * g) := by
        have e2 : C (g.eval r)⁻¹ * C (g.eval r) = 1 := by rw [← C_mul, inv_mul_cancel₀ hgr, C_1]
        linear_combination (C (g.eval r)⁻¹ * C (g.eval r)⁻¹ * g) * hk + (C (g.eval r)⁻¹ * g) * e2
      unfold IsIdempotentElem
      rw [← map_mul, e1, map_add, map_mul _ _ ((X - C r) * g), ht, mul_zero, add_zero]
    have h2 := h p q _ hidem
    rw [← aeval_algHom_apply, ← aeval_algHom_apply] at h2
    simp only [t, Algebra.TensorProduct.lift_tmul, map_one, _root_.one_mul, hp, hq, coe_aeval_eq_eval, eval_mul,
      eval_C] at h2
    have h3 : g.eval r' ≠ 0 := by
      intro h0
      rw [h0, mul_zero, inv_mul_cancel₀ hgr] at h2
      exact one_ne_zero h2
    have h4 : ((X - C r) * g).eval r' = 0 := by rw [← hg, eval_map_algebraMap, hr']
    rw [eval_mul, eval_sub, eval_X, eval_C] at h4
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right h3)).symm
  rw [← minpoly.natDegree_eq_one_iff]
  have hc := card_rootSet_eq_natDegree (K := ℂ) hsep (IsAlgClosed.splits _)
  have hle : Fintype.card ((minpoly F f).rootSet ℂ) ≤ 1 :=
    Fintype.card_le_one_iff.mpr fun a b => Subtype.ext
      (key _ _ (aeval_eq_zero_of_mem_rootSet a.2) (aeval_eq_zero_of_mem_rootSet b.2))
  have := minpoly.natDegree_pos hf
  omega
end PositivityTheory.Xgn.GeometricOfPeriods
