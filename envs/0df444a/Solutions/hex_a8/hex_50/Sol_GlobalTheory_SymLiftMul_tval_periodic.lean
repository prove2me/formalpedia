-- Prove2me | solution 1 for GlobalTheory.SymLiftMul.tval_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:01:28.549871+00:00
-- url     : https://prove2.me/submissions/890d5a04-3cb1-4177-83ad-9794241a100d

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_75.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftMulOdd
import Theorems.hex_da.hex_8c.Thm_GlobalTheory_SymLiftMul_lift_fst_left
import Theorems.hex_7e.hex_57.Thm_GlobalTheory_SymLiftMul_trans_trivial
import Theorems.hex_59.hex_fb.Thm_GlobalTheory_CommPairing_surj_fst
import Theorems.hex_3c.hex_de.Thm_GlobalTheory_CommutatorPairing_surj_fst
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_8d.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_fst
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SymLiftMul
section Alg
variable {G U : Type} [CommGroup G] [CommGroup U] {a b : G} {fa fb fc ν : G → U} {ρ ε : U}
end Alg
open GlobalTheory.CommPairing GlobalTheory.ThetaAct GlobalTheory.GlobalLift
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T T' : Over S}
private theorem comp_pow_cusp_form_evaluations {X Y : Over S} (f : X ⟶ Y) (x : Y ⟶ A) (m : ℕ) : f ≫ x ^ m = (f ≫ x) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, MonObj.comp_one]
  | succ m ih => rw [pow_succ, pow_succ, MonObj.comp_mul, ih]
end GlobalTheory.SymLiftMul
namespace GlobalTheory
end GlobalTheory
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SymLiftMul
open GlobalTheory.CommPairing GlobalTheory.ThetaAct GlobalTheory.GlobalLift
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T T' : Over S}
namespace GlobalTheory.SymLiftMul
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (hL : L.IsLB) {θ : ThetaGrp A L k T} {n : ℕ}
    (h : LB.Gen.Corr L _ _ _ _ (powGen A L k θ n) (LB.oneGen L)) (ξ : ThetaGrp A L k T) (σ : T' ⟶ T) {z : T'.left} {J}
    (hJ : Good L z J) : tval ξ (lift σ ((σ ≫ θ.pt) ^ n * 1)).left z J = tval ξ (lift σ 1).left z J := by
  by_cases hn : θ.pt ^ n = 1
  · rw [← comp_pow_cusp_form_evaluations, hn, MonObj.comp_one, _root_.one_mul]
  · have htr := fun (y : T ⊗ A ⟶ A) (q : (T ⊗ A).left) (i i' : L.ι) (hi : y.left q ∈ L.U i)
        (hi' : y.left q ∈ L.U i') => trans_trivial hL h hn y q hi hi'
    have hcomp : ∀ (q : (T ⊗ A).left) (j j' : Fin 2 → L.ι),
        q ∈ LB.wchart L ![(snd T A).left, (translPt A ξ.pt).left] j →
        q ∈ LB.wchart L ![(snd T A).left, (translPt A ξ.pt).left] j' →
        trF ![(snd T A).left, (translPt A ξ.pt).left] ![k, -k] (𝟙 _) q j j' = 1 := by
      intro q j j' hj hj'
      have m0 : ∀ j, q ∈ LB.wchart L ![(snd T A).left, (translPt A ξ.pt).left] j → (snd T A).left q ∈ L.U (j 0) :=
        fun j hj => Set.mem_iInter.1 hj 0
      have m1 : ∀ j, q ∈ LB.wchart L ![(snd T A).left, (translPt A ξ.pt).left] j →
          (translPt A ξ.pt).left q ∈ L.U (j 1) := fun j hj => Set.mem_iInter.1 hj 1
      have a0 := htr (snd T A) q (j 0) (j' 0) (m0 j hj) (m0 j' hj')
      have a1 := htr (translPt A ξ.pt) q (j 1) (j' 1) (m1 j hj) (m1 j' hj')
      have ex : trF ![(snd T A).left, (translPt A ξ.pt).left] ![k, -k] (𝟙 _) q j j' =
          gm (snd T A).left q (L.U (j 0) ⊓ L.U (j' 0)) (L.g (j 0) (j' 0)) ^ k *
            gm (translPt A ξ.pt).left q (L.U (j 1) ⊓ L.U (j' 1)) (L.g (j 1) (j' 1)) ^ (-k) := by
        unfold trF
        rw [Fin.prod_univ_two, Category.id_comp, Category.id_comp]
        rfl
      rw [ex, a0, zpow_neg, a1, inv_one, _root_.mul_one]
    obtain ⟨s, hs⟩ := glue_unit (X := (T ⊗ A).left) ⊤
      (fun j : Fin 2 → L.ι => LB.wchart L ![(snd T A).left, (translPt A ξ.pt).left] j) (fun _ => le_top)
      (by
        intro q _
        have hq : ∀ b : Fin 2, ∃ i, (![(snd T A).left, (translPt A ξ.pt).left] b) q ∈ L.U i :=
          fun b => exists_chart hL _
        choose j hj using hq
        exact TopologicalSpace.Opens.mem_iSup.2 ⟨j, Set.mem_iInter.2 hj⟩)
      (fun j => ξ.φ.s j)
      (fun i j q hq => (gen_trans ξ.isGen (𝟙 _) q hq.1 hq.2).trans (by rw [hcomp q i j hq.1 hq.2, _root_.one_mul]))
    have hv : ∀ (r : T'.left ⟶ (T ⊗ A).left), tval ξ r z J = gm r z ⊤ s := fun r =>
      ((gm_res r z le_top (Good.mem hJ _ r) s).symm.trans (congrArg (gm r z _) (hs _))).symm
    obtain ⟨c0, hc0⟩ := GlobalTheory.CommPairing.surj_fst hG hA T s.val
    have hg : ∀ y' : T' ⟶ A, gs (lift σ y').left z ⊤ s.val = gs σ.left z ⊤ c0 := fun y' => by
      rw [← hc0]
      exact (gs_pull (lift σ y').left (fst T A).left z ⊤ trivial c0).trans (by rw [lift_fst_left])
    rw [hv, hv]
    apply Units.ext
    rw [← gs_unit _ z ⊤ trivial s, ← gs_unit _ z ⊤ trivial s, hg, hg]
end GlobalTheory.SymLiftMul
