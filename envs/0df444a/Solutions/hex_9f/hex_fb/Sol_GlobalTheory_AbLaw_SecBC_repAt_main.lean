-- Prove2me | solution 1 for GlobalTheory.AbLaw.SecBC.repAt_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:51.477068+00:00
-- url     : https://prove2.me/submissions/ddec6bb2-2876-4bd3-bdc1-fc1647e018b1

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Theorems.hex_5f.hex_23.Thm_GlobalTheory_AbLaw_SecBC_rep_main
import Theorems.hex_bb.hex_f7.Thm_GlobalTheory_AbLaw_SecBC_isPullback_affine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_linComb
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (gs gm gs_eq gs_res gs_pull gs_mul gs_unit fn_ext sec_trans ChartPull chartPullSame
  gm_pull_g gm_linComb mem_pull LBIso iso_linComb isGen_iff)
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.SecBC
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] (L : LB A.left) (n : ℤ) {R : Type} [CommRing R]
  {t₀ : Spec (CommRingCat.of R) ⟶ S} {T T' : Over S}
variable {A L n} (F : Perf (fst (Over.mk t₀) A).left (LPow A L n (Over.mk t₀)))
variable {F}
namespace GlobalTheory.AbLaw.SecBC
theorem _root_.solution [IsAffine T.left] (h : T ⟶ Over.mk t₀) :
    (∀ v, (F.D₀.map (cfun h)).mulVec v = 0 → ∃ s, RepAt F h v s) ∧
    (∀ s, ∃ v, (F.D₀.map (cfun h)).mulVec v = 0 ∧ RepAt F h v s) ∧
    (∀ v v' s, (F.D₀.map (cfun h)).mulVec v = 0 → (F.D₀.map (cfun h)).mulVec v' = 0 →
      RepAt F h v s → RepAt F h v' s → v = v') := by
  refine rep_main (fun _ => snd_eq A h) (cfun h) _ (isPullback_affine A h) _ fun x => ?_
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop]
  exact congrArg (fst T A).left.appTop.hom ((Scheme.ΓSpecIso Γ(T.left, ⊤)).inv_hom_id_apply x).symm
end GlobalTheory.AbLaw.SecBC
