-- Prove2me | solution 1 for GlobalTheory.LamF.exists_length_of_lieVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:12:02.703293+00:00
-- url     : https://prove2.me/submissions/2140f827-6dd1-48f2-9cf2-a35f6b80b18b

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsFibreOfIffIsPolFibre
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ValuationLeIffExistsSmulMem
import Definitions.hex_90.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsModelAtIntegralIffMemLieLat
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_c2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsDvrModelLieBasisAtPrimeStatement
import Definitions.hex_a0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegersStatement
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_61.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMetrisedLineOfLieVector
import Theorems.hex_79.hex_30.Thm_GlobalTheory_CM_LieMetric_linearIndependent_of_isLieBasis
import Theorems.hex_99.hex_bc.Thm_GlobalTheory_KeyPow_exists_keyPB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.LamF
namespace GlobalTheory.LamF
theorem _root_.solution (hU : ThetaUnifAV) {K : Type} [Field K] (x : KeyIn K) (i : Fin x.P.g) (σ : K →+* ℂ) :
    ∃ r : ℝ, 0 < r ∧ ∃ (xσ : KeyIn ℂ) (u : HolUnif xσ.P.A xσ.P.L xσ.P.g) (Hm : Matrix (Fin xσ.P.g) (Fin xσ.P.g) ℂ)
      (χ : u.Λ → ℂ) (W : Fin xσ.P.g → ℂ) (hg : xσ.P.g = x.P.g),
      KeyPB xσ x σ ∧ u.IsAH Hm χ ∧ u.IsDiff W (xσ.v (i.cast hg.symm)) ∧
      r ^ 2 = Real.pi * (W ⬝ᵥ Hm.mulVec (star W)).re := by
  obtain ⟨xσ, hx⟩ := KeyPow.exists_keyPB x σ
  have hg : xσ.P.g = x.P.g := by
    obtain ⟨_, _, _, hg, _⟩ := hx
    exact hg
  obtain ⟨u, Hm, χ, -, hA, -, hd, hd', -⟩ := hU xσ.P xσ.rig xσ.rig_gen
  choose W hW using fun i => (hd _ (xσ.basis.1 i)).exists
  have hne := (LieMetric.linearIndependent_of_isLieBasis u hd' xσ.basis hW).ne_zero (i.cast hg.symm)
  have hpos := mul_pos Real.pi_pos (hA.2.1 _ hne)
  exact ⟨_, Real.sqrt_pos.2 hpos, xσ, u, Hm, χ, _, hg, hx, hA, hW _, Real.sq_sqrt hpos.le⟩
end GlobalTheory.LamF
