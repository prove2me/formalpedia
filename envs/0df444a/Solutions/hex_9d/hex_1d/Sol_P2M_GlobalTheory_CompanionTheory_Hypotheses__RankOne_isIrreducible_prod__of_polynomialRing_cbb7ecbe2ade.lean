-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_isIrreducible_prod__of_polynomialRing_cbb7ecbe2ade
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:50:28.145541+00:00
-- url     : https://prove2.me/submissions/5f268614-c98e-4a96-9a35-54e98d6e5e5c

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGL
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_69.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfClsGLEqSingle
import Theorems.hex_be.hex_79.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_prod__cls_906f86d64a1c
import Theorems.hex_ae.hex_43.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__RankOne_isIrreducible_of_cls_eq_mul_c157e2032441
import Theorems.hex_8b.hex_15.Thm_P2M_GlobalTheory_SmGL_isSmooth_prod__6cb49fe9213d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.RankOne
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.JHMult GlobalTheory.LocGL.SupportRing GlobalTheory.LocGL.UnramSupport
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V : Type} [AddCommGroup V] [Module ℂ V]
set_option maxHeartbeats 2000000
namespace GlobalTheory.CompanionTheory.Hypotheses₂.RankOne
theorem _root_.solution (hG : GeometricLemma) (hBZ : BernsteinZelevinskyFiniteness)
    (hZ : ZelevinskyPolynomialRing) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (x y : IrrGL k) (hx : x.IsCusp) (hy : y.IsCusp)
    (hl : ∀ j : ℤ, |j| ≤ 1 → x ≠ y.nu (j : ℂ)) : (prod₂ x.rep y.rep).IsIrreducible := by
  obtain ⟨Z, Ψ, hS, hΨ, hX⟩ := hZ k
  obtain ⟨hB, eB⟩ := prod₂_cls hΨ x y
  exact isIrreducible_of_cls_eq_mul hG hBZ hS hΨ hX hx hy hl hB (isSmooth_prod₂ _ _) eB
end GlobalTheory.CompanionTheory.Hypotheses₂.RankOne
