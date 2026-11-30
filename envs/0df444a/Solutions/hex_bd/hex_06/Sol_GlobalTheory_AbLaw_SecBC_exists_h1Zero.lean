-- Prove2me | solution 1 for GlobalTheory.AbLaw.SecBC.exists_h1Zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:10:12.648499+00:00
-- url     : https://prove2.me/submissions/c33c6ead-204f-4ddc-9d5d-8898d3003c00

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Theorems.hex_c0.hex_1d.Thm_GlobalTheory_AbLaw_SecBC_isPullback_snd
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_linComb
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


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
namespace GlobalTheory.AbLaw.SecBC
theorem _root_.solution
    (hV : ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (n : ℕ), 1 ≤ n →
      FirstCohomologyVanishes (pw P.L n))
    (hI : ∀ (X X' : Scheme.{0}) (e : X' ⟶ X) (M : LB X) (M' : LB X'), IsIso e → M.IsLB → M'.IsLB →
      (∃ w : LB.Iso M' (M.pull e), w.IsGen) → FirstCohomologyVanishes M → FirstCohomologyVanishes M')
    (hP : PolBaseChangeSt) {S : Scheme.{0}} (P : PolAV S) (n : ℕ) (hn : 1 ≤ n) (T : Over S) (K : Type) [Field K]
    [IsAlgClosed K] (q : Spec (CommRingCat.of K) ⟶ T.left) :
    ∃ (X' : Scheme.{0}) (π : X' ⟶ (T ⊗ P.A).left) (f' : X' ⟶ Spec (CommRingCat.of K)),
      IsPullback π f' (fst T P.A).left q ∧ FirstCohomologyVanishes ((LPow P.A P.L n T).pull π) := by
  obtain ⟨P', g, hg, -, -, w, hw⟩ := hP S _ (q ≫ T.hom) P
  have H := isPullback_snd P.A T
  let π : P'.A.left ⟶ (T ⊗ P.A).left := H.lift g (P'.A.hom ≫ q) (by rw [hg.w, Category.assoc])
  have e₁ : π ≫ (snd T P.A).left = g := H.lift_fst _ _ _
  have e₂ : π ≫ (fst T P.A).left = P'.A.hom ≫ q := H.lift_snd _ _ _
  refine ⟨P'.A.left, π, P'.A.hom, IsPullback.of_right (by rw [e₁]; exact hg) e₂ H, ?_⟩
  refine hI _ _ (𝟙 _) (pw P'.L n) _ inferInstance (isLB_pw P'.isLB _)
    (LB.isLB_pull (LB.isLB_linComb P.isLB _ _) π) ?_ (hV K P' n hn)
  obtain ⟨w', hw'⟩ := Geo.Tor.LBIso.symm ⟨w, hw⟩
  exact Geo.Tor.LBIso.chartPull (chartOut P.L (fun _ : Fin 1 => (snd T P.A).left) (fun _ => (n : ℤ)) π
    (fun _ => 𝟙 _ ≫ g) fun _ => by rw [e₁, Category.id_comp]) (chartPw P'.L n)
    (Geo.Tor.LBIso.symm (iso_linComb ((isGen_iff w').1 hw') (fun _ : Fin 1 => 𝟙 _) (fun _ => (n : ℤ))))
end GlobalTheory.AbLaw.SecBC
