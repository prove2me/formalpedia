-- Prove2me | solution 1 for GlobalTheory.EndOnTorsion.sum_pull_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:04:51.30689+00:00
-- url     : https://prove2.me/submissions/8fac17a9-b5cd-4e20-b9a0-37521064811a

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Theorems.hex_8f.hex_dc.Thm_GlobalTheory_EndOnTorsion_lam_mul_right
import Theorems.hex_ff.hex_d7.Thm_GlobalTheory_EndOnTorsion_lam_self
import Theorems.hex_fa.hex_2d.Thm_GlobalTheory_EndOnTorsion_two_nsmul_pull_act
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EndOnTorsion
open CechPic LBGerm TorsionZero
variable {K : Type} [Field K] (P : PolAV (Sp K))
variable {O : Type} [Ring O] [StarRing O] (ρ : P.OAct O)
namespace GlobalTheory.EndOnTorsion
theorem _root_.solution (hm : MulPullSt) (hc : CubeSt) {r c : ℕ} (a : O) (b : Fin r → O)
    (h : star a * a + ∑ i, star (b i) * b i = (c : O)) :
    pull (ρ.act a).left (4 • cls P.L P.isLB) + ∑ i, pull (ρ.act (b i)).left (4 • cls P.L P.isLB) =
      (4 * c) • cls P.L P.isLB := by
  let Φ : O →+ Pic P.A.left := AddMonoidHom.mk' (fun u => lam (cls P.L P.isLB) (𝟙 P.A) (ρ.act u)) fun u v =>
    (congrArg _ (ρ.map_add u v)).trans (lam_mul_right P hc _ _ _)
  have h₁ : Φ 1 = 2 • cls P.L P.isLB := (congrArg (lam _ _) ρ.map_one).trans (lam_self P hm)
  have h₂ : ∀ u, pull (ρ.act u).left (4 • cls P.L P.isLB) = 2 • Φ (star u * u) := fun u => by
    rw [map_nsmul, show 4 = 2 * 2 from rfl, mul_nsmul, two_nsmul_pull_act P ρ hm]
    rfl
  simp only [h₂]
  rw [← Finset.smul_sum, ← smul_add, ← map_sum, ← map_add, h, ← nsmul_one, map_nsmul, h₁]
  module
end GlobalTheory.EndOnTorsion
