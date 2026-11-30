-- Prove2me | solution 1 for GlobalTheory.memKL_of_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:48:04.970435+00:00
-- url     : https://prove2.me/submissions/fb04d242-eac3-4094-88f3-53ee15bf7de4

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left}
  {L : LB A.left} {L' : LB A'.left}
namespace GlobalTheory
theorem _root_.solution (h : IsGrpPullback A' A f φ) (hL : L.IsLB) (hL' : L'.IsLB) (hw : LBIso L' (L.pull φ))
    {T' : Over S'} (x : T' ⟶ A') (hx : MemKL A L (pushPt h.1.w x)) : MemKL A' L' x := by
  obtain ⟨w, hw⟩ := hw
  replace hw := (isGen_iff w).1 hw
  intro p
  obtain ⟨V, hV, c, hc⟩ := hx p
  refine ⟨V, hV, ?_⟩
  let T : Over S := Over.mk (T'.hom ≫ f)
  let a : Over.mk ((T' ⊗ A').hom ≫ f) ⟶ T := Over.homMk (fst T' A').left (by
    show (fst T' A').left ≫ T'.hom ≫ f = (T' ⊗ A').hom ≫ f
    rw [← Category.assoc, Over.w (fst T' A')])
  let U : Over.mk ((T' ⊗ A').hom ≫ f) ⟶ T ⊗ A := lift a (pushPt h.1.w (snd T' A'))
  have k₁ : U.left ≫ (fst T A).left = (fst T' A').left := congrArg (fun q => q.left) (lift_fst a _)
  have k₂ : U.left ≫ (snd T A).left = (snd T' A').left ≫ φ :=
    congrArg (fun q => q.left) (lift_snd a (pushPt h.1.w (snd T' A')))
  have k₃ : U.left ≫ ((fst T A ≫ pushPt h.1.w x) * snd T A).left =
      ((fst T' A' ≫ x) * snd T' A').left ≫ φ := by
    have e := h.2 (T' ⊗ A') (fst T' A' ≫ x) (snd T' A') (U ≫ fst T A ≫ pushPt h.1.w x) (U ≫ snd T A)
      (by
        show U.left ≫ (fst T A).left ≫ x.left ≫ φ = ((fst T' A').left ≫ x.left) ≫ φ
        rw [← Category.assoc, k₁, Category.assoc]) k₂
    rw [← MonObj.comp_mul] at e
    exact e
  obtain ⟨n, hn⟩ : ∃ n : ((fst T' A').left ⁻¹ᵁ V).toScheme ⟶ ((fst T A).left ⁻¹ᵁ V).toScheme,
      n ≫ ((fst T A).left ⁻¹ᵁ V).ι = ((fst T' A').left ⁻¹ᵁ V).ι ≫ U.left :=
    ⟨IsOpenImmersion.lift _ (((fst T' A').left ⁻¹ᵁ V).ι ≫ U.left) (by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact (congrArg (fun q => q y.1 ∈ V) k₁).mpr y.2), IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨c₁, h₁⟩ := gen_chartPull (chartPullIn L _ _ _) c hc
  let φ' : Fin 2 → (((fst T' A').left ⁻¹ᵁ V).toScheme ⟶ A'.left) := fun k => ((fst T' A').left ⁻¹ᵁ V).ι ≫
    (![(lift (fst T' A' ≫ x) (snd T' A') ≫ μ[A']).left, (snd T' A').left] : Fin 2 → _) k
  obtain ⟨c₂, h₂⟩ := gen_chartPull (chartPullSame L (fun k => φ' k ≫ φ) _ ![1, -1] n (fun k => by
    show (_ ≫ _) ≫ φ = n ≫ _ ≫ _
    rw [← Category.assoc n, hn, Category.assoc, Category.assoc]
    fin_cases k
    exacts [congrArg (_ ≫ ·) k₃.symm, congrArg (_ ≫ ·) k₂.symm])) c₁ h₁
  obtain ⟨c₃, h₃⟩ := exists_down hw hL hL' c₂ h₂
  exact gen_chartPull (chartPullOut L' _ _ _ φ' fun _ => rfl) c₃ h₃
end GlobalTheory
