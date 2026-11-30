-- Prove2me | solution 1 for PositivityTheory.Xgn.LatticeHeightUnit.htOm_eq_omLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:25:53.290981+00:00
-- url     : https://prove2.me/submissions/93cd6c81-2ae3-438a-b590-5948e99b595e

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_17.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HtWSpanSingleton
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_1b.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateEigenLatticeEq
import Definitions.hex_81.hex_4a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_NatAbsDiscrMemDifferent
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_91.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_HtLatCheck_secVal_one
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LatticeHeightUnit
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}
  {Li : Type} [AddCommGroup Li] [Module Ω Li]
namespace PositivityTheory.Xgn.LatticeHeightUnit
theorem _root_.solution {G : Over X} [GrpObj G] (M : LieModel G ξ Li) (L : LB G.left) (n : ℕ) (q : Cpt ξ)
    (hu : unitAt ξ q (n : Ω))
    (h1 : ∀ (k : Type) [Field k] [IsAlgClosed k] (i : Ω →+* k) (xk g : Over.mk (spMap i ≫ ξ) ⟶ G) (c : kˣ),
      xk.left = spMap i ≫ (1 : Over.mk ξ ⟶ G).left → g ^ n = 1 → Out.WeilIs G L n xk g (unitOn c) → (c : k) = 1) :
    M.htOm L n q = M.omLat q := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro w ⟨x, -, hx⟩
    exact hx.1
  · intro w hw
    have hw' : ∀ e ∈ M.lat q, w e ∈ regAt ξ q := hw
    apply Submodule.subset_span
    refine ⟨1, one_pow n, hw, ⊤, 1, by simp, ?_, ?_⟩
    · intro k _ _ i xk g c h hxk hgn hW
      rw [HtLatCheck.secVal_one, h1 k i xk g c hxk hgn hW]
    · intro e v hext h
      refine ⟨(n : Ω)⁻¹ * w e, Subring.mul_mem _ hu.2.2 (hw' e (Submodule.subset_span ⟨v, hext⟩)), ?_⟩
      rw [HtLatCheck.secVal_one, TrivSqZeroExt.snd_one, map_zero, zero_add, ← _root_.mul_assoc,
        mul_inv_cancel₀ hu.1, _root_.one_mul]
end PositivityTheory.Xgn.LatticeHeightUnit
