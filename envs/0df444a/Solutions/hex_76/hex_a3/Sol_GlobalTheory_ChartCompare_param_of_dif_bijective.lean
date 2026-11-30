-- Prove2me | solution 1 for GlobalTheory.ChartCompare.param_of_dif_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:32.327087+00:00
-- url     : https://prove2.me/submissions/cacb74af-fe9b-4b4c-ad8b-1d14e37ab2fd

import Mathlib
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_JetChartLaws
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_c8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCoord
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Theorems.hex_84.hex_50.Thm_GlobalTheory_ChartCompare_tv_dif
import Theorems.hex_b6.hex_90.Thm_GlobalTheory_FrameTangent_tan_pull
import Theorems.hex_13.hex_f5.Thm_GlobalTheory_FrameTangent_tv_comb
import Theorems.hex_92.hex_d0.Thm_GlobalTheory_NilChart_existsUnique_coord
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_f5.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_scaleD_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChartCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.FrameTangent
open MvPolynomial (X C)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {G : Over X0} [GrpObj G] [IsCommMonObj G] {d : ℕ}
  {j : JetPts G x0 d}
set_option maxHeartbeats 800000
namespace GlobalTheory.ChartCompare
theorem _root_.solution (hG : Smooth G.hom)
    (ht : ∀ m, homAt x0 (jetTrunc : Jet S (Fin d) (m + 1) →ₐ[S] Jet S (Fin d) m) ≫ j (m + 1) = j m)
    (h0 : ∀ m, homAt x0 (jetAug : Jet S (Fin d) m →ₐ[S] S) ≫ j m = 1)
    (hb : Function.Bijective (dif x0 (j 1) (h0 1))) : IsFormalParam G x0 j := by
  refine ⟨ht, h0, fun m B _ _ I hI g hg => ?_⟩
  have hp := isGrpPullback_pullback G x0
  have hG' : Smooth ((Over.pullback x0).obj G).hom :=
    smooth_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) hG
  let P : ∀ (A : Type) [CommRing A] [Algebra S A],
      (Chart.sp (R₀ := S) A ⟶ (Over.pullback x0).obj G) →* (overAt x0 A ⟶ G) := fun A _ _ => pushHom hp (Chart.sp A)
  have inj : ∀ (A : Type) [CommRing A] [Algebra S A], Function.Injective (P A) := fun A _ _ u v h =>
    Over.OverMorphism.ext (pullback.hom_ext (congrArg (fun q => q.left) h) ((Over.w u).trans (Over.w v).symm))
  have sur : ∀ (A : Type) [CommRing A] [Algebra S A], Function.Surjective (P A) := fun A _ _ w =>
    ⟨Over.homMk (pullback.lift w.left _ (Over.w w)) (pullback.lift_snd _ _ _),
      Over.OverMorphism.ext (pullback.lift_fst _ _ _)⟩
  have nat : ∀ {A A' : Type} [CommRing A] [Algebra S A] [CommRing A'] [Algebra S A'] (f : A →ₐ[S] A') y,
      P A' (Chart.spMap f ≫ y) = homAt x0 f ≫ P A y := fun f y => Over.OverMorphism.ext (Category.assoc _ _ _)
  choose x hx using fun m => sur (Jet S (Fin d) m) (j m)
  let x' : ∀ m : ℕ, Chart.sp (R₀ := S) (Chart.JetR S (Fin d) m) ⟶ (Over.pullback x0).obj G := x
  have dl : ∀ c : Fin d → S, P _ (Chart.spMap (Chart.dualLift c) ≫ x' 1) = tv (dif x0 (j 1) (h0 1) c) := fun c => by
    have e : (Chart.dualLift c : Jet S (Fin d) 1 →ₐ[S] DualNumber S) = jetVec c :=
      jext fun i => (Chart.dualLift_zR c i).trans (jetVec_z_one c i).symm
    refine (congrArg (fun f : Jet S (Fin d) 1 →ₐ[S] DualNumber S => P _ (Chart.spMap f ≫ x 1)) e).trans ?_
    rw [nat, hx, tv_dif]
  let v : Fin d → (epsR S ⟶ (Over.pullback x0).obj G) := fun i => Chart.spMap (Chart.dualLift (Pi.single i 1)) ≫ x' 1
  have pr : ∀ c : Fin d → S, P _ (Chart.prodPts c v) = tv (dif x0 (j 1) (h0 1) c) := fun c => by
    have e : c = ∑ i, c i • (Pi.single i 1 : Fin d → S) := by
      funext k; simp [Pi.single_apply]
    conv_rhs => rw [e, map_sum]
    simp only [map_smul]
    rw [tv_comb, Chart.prodPts, List.prod_ofFn, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [nat, ← dl]
    rfl
  have tan : ∀ w : Chart.sp (R₀ := S) (DualNumber S) ⟶ (Over.pullback x0).obj G,
      Chart.IsTan w ↔ smT x0 0 (P _ w) = 1 := fun w => by
    constructor
    · intro hw
      have := congrArg (P _) (Chart.spMap_scaleD_zero hw)
      rwa [nat, map_one] at this
    · intro hw
      apply inj
      rw [nat, map_one]
      refine tan_pull x0 _ ?_ _ hw
      rw [homAt_comp]
      congr 1
      exact AlgHom.ext fun r => by simp
  have hv : IsLieBasis v := by
    refine ⟨fun i => (Chart.isTan_iff _).1 ((tan _).2 ?_), fun w hw => ?_⟩
    · rw [dl]; exact tv_zero' _
    · have hw' := (tan w).1 ((Chart.isTan_iff _).2 hw)
      obtain ⟨c, hc, hu⟩ := hb.existsUnique (mkT _ hw')
      refine ⟨c, (Chart.isLieComb_iff _ _ _).2 (inj _ ?_), fun c' hc' => hu c' (tv_injective ?_)⟩
      · rw [pr, hc]; rfl
      · rw [← pr, ← (Chart.isLieComb_iff _ _ _).1 hc']; rfl
  have h₁ : ∀ m, Chart.spMap (Chart.jetTruncR S (Fin d) m) ≫ x' (m + 1) = x' m := fun m => inj (Jet S (Fin d) m) (by
    refine (nat (A := Jet S (Fin d) (m + 1)) (A' := Jet S (Fin d) m) jetTrunc (x (m + 1))).trans ?_
    rw [hx, ht]; exact (hx m).symm)
  have h₂ : ∀ m, Chart.spMap (Chart.jetZeroR S (Fin d) m) ≫ x' m = 1 := fun m => inj (Jet S (Fin d) 0) (by
    have e : (Algebra.ofId S (Jet S (Fin d) 0)).comp (jetAug : Jet S (Fin d) m →ₐ[S] S) =
        Chart.jetZeroR S (Fin d) m :=
      jext fun i => by
        rw [AlgHom.comp_apply, jetAug_z, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.2 (by rw [zero_add, pow_one]; exact X_mem_orig i)).symm
    refine (congrArg (fun f : Jet S (Fin d) m →ₐ[S] Jet S (Fin d) 0 => P _ (Chart.spMap f ≫ x m)) e.symm).trans ?_
    rw [nat, hx, ← hcomp, h0, MonObj.comp_one]
    exact (map_one _).symm)
  obtain ⟨g', rfl⟩ := sur B g
  obtain ⟨ψ, hψ, hu⟩ := NilChart.existsUnique_coord hG' hv h₁ h₂ (fun _ => rfl) hI g'
    (inj _ (by rw [nat, map_one]; exact hg))
  have tr : ∀ f : Jet S (Fin d) m →ₐ[S] B, algMap x0 f ≫ j m = P B (Chart.spMap f ≫ x m) := fun f => by
    rw [nat, hx]; rfl
  exact ⟨ψ, (tr ψ).trans (congrArg _ hψ), fun f hf => hu f (inj _ ((tr f).symm.trans hf))⟩
end GlobalTheory.ChartCompare
