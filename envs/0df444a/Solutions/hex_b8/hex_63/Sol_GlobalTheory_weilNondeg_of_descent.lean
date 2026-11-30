-- Prove2me | solution 1 for GlobalTheory.weilNondeg_of_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:14:48.832159+00:00
-- url     : https://prove2.me/submissions/508ec64e-ec74-43c0-82e7-9a0d82a62487

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_71.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsGenOfInvariant
import Theorems.hex_1d.hex_0f.Thm_GlobalTheory_exists_isGen_pull
import Theorems.hex_cc.hex_9a.Thm_GlobalTheory_exists_isGen_of_invariant
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    (∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (n : ℕ), (n : K) ≠ 0 → ∀ (U : P.A.left.Opens) (f : Γ(P.A.left, (mulA P.A n).left ⁻¹ᵁ U)), (∀ y : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ P.A, y ^ n = 1 → ∀ (e : (mulA P.A n).left ⁻¹ᵁ U ≤ ((toUnit P.A ≫ y) * 𝟙 P.A).left ⁻¹ᵁ ((mulA P.A n).left ⁻¹ᵁ U)), (((toUnit P.A ≫ y) * 𝟙 P.A).left.appLE _ _ e).hom f = f) → ∃! g : Γ(P.A.left, U), ((mulA P.A n).left.app U).hom g = f) → (∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (n : ℕ) (x : baseOver (Spec (CommRingCat.of K)) ⟶ P.A), x ^ n = 1 → ∃ (u : LB.Gen (LB.LinComb P.L (K := Fin 2) ![(mulT P.A (baseOver (Spec (CommRingCat.of K))) n ≫ translPt P.A x).left, (snd (baseOver (Spec (CommRingCat.of K))) P.A ^ n).left] ![1, -1])) (ε : ℤ), u.IsGen ∧ (ε = 1 ∨ ε = -1) ∧ ∀ (y : baseOver (Spec (CommRingCat.of K)) ⟶ P.A) (c : Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)ˣ), y ^ n = 1 → WeilIs P.A P.L n x y c → LB.Gen.Corr P.L _ _ _ _ (LB.pullGen P.L _ _ u (translT P.A y).left) (LB.mulGen P.L _ _ _ _ u (constGen P.A P.L (c ^ ε)))) → WeilNondegSt := by
  intro hG hC K _ _ P k hk x hx hy
  haveI : IsCommMonObj P.A := P.isAb.comm
  obtain ⟨u, ε, hu, -, hcorr⟩ := hC K P k x hx
  let B := baseOver (Spec (CommRingCat.of K))
  let β : P.A ⟶ B := Over.homMk P.A.hom (Category.comp_id _)
  have hβ : ∀ {T : Over (Spec (CommRingCat.of K))} (a b : T ⟶ B), a = b := fun a b =>
    Over.OverMorphism.ext (((Category.comp_id _).symm.trans (Over.w a)).trans
      ((Category.comp_id _).symm.trans (Over.w b)).symm)
  let σ : P.A ⟶ B ⊗ P.A := lift β (𝟙 _)
  have hσ : snd B P.A ≫ σ = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact hβ _ _
    · simp [σ]
  have hmul : ∀ {Z : Over (Spec (CommRingCat.of K))} (y : Z ⟶ P.A), y ≫ mulA P.A k = y ^ k :=
    fun y => by rw [mulA, MonObj.comp_pow, Category.comp_id]
  have h0 : σ ≫ mulT P.A B k = mulA P.A k ≫ σ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact hβ _ _
    · simp [σ, mulT, mulA, MonObj.comp_pow]
  obtain ⟨v, hv⟩ := exists_isGen_of_invariant P.isLB (K := Fin 2)
    ![(σ ≫ translPt P.A x).left, 𝟙 _] ![1, -1] (mulA P.A k).left
    (I := {y : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ P.A // y ^ k = 1})
    (fun y => ((toUnit P.A ≫ y.1) * 𝟙 P.A).left)
    (fun y => by
      rw [← Over.comp_left, hmul, mul_pow, ← MonObj.comp_pow, y.2, MonObj.comp_one, _root_.one_mul, mulA])
    (fun U f hf => hG K P k hk U f fun y hy => hf ⟨y, hy⟩) _
    (fun i => by
      fin_cases i
      · change (σ ≫ mulT P.A B k ≫ translPt P.A x).left = (mulA P.A k ≫ σ ≫ translPt P.A x).left
        rw [reassoc_of% h0]
      · change (σ ≫ snd B P.A ^ k).left = (mulA P.A k ≫ 𝟙 _).left
        simp [σ, mulA, MonObj.comp_pow])
    (LB.pullGen P.L _ _ u σ.left) (DVR.pullGen_isGen _ _ _ u hu _)
    (fun y z J hJ => by
      have hy' : (toUnit B ≫ y.1) ^ k = 1 := by rw [← MonObj.comp_pow, y.2, MonObj.comp_one]
      have h1 := val_corr hJ (hcorr _ 1 hy' (hy _ hy')) σ.left
      have h2 : ((toUnit P.A ≫ y.1) * 𝟙 P.A) ≫ σ = σ ≫ translT P.A (toUnit B ≫ y.1) := by
        apply CartesianMonoidalCategory.hom_ext
        · exact hβ _ _
        · clear hG hC hcorr h1
          simp only [σ, translT, translPt, Hom.mul_def, Category.assoc, lift_snd, Category.comp_id,
            comp_lift_assoc, lift_fst_assoc, comp_toUnit_assoc]
      rw [val_pull hJ, val_mul hJ, one_zpow] at h1
      rw [val_pull hJ, val_pull hJ, Category.id_comp, ← Over.comp_left, h2]
      refine h1.trans ?_
      refine mul_eq_left.2 ?_
      exact (congrArg _ ((congrArg _ (map_one _)).trans (map_one _))).trans (map_one _))
  refine P.ktriv K (𝟙 _) x fun p => ⟨⊤, trivial, ?_⟩
  have h3 : (fun i => (snd B P.A).left ≫ ![(σ ≫ translPt P.A x).left, 𝟙 _] i) =
      ![(translPt P.A x).left, (snd B P.A).left] := by
    funext i
    fin_cases i
    · change (snd B P.A ≫ σ ≫ translPt P.A x).left = (translPt P.A x).left
      rw [reassoc_of% hσ]
    · exact Category.comp_id _
  have h4 : ∃ w : LB.Gen (LB.LinComb P.L
      (fun i => (snd B P.A).left ≫ ![(σ ≫ translPt P.A x).left, 𝟙 _] i) ![1, -1]), w.IsGen :=
    ⟨_, DVR.pullGen_isGen _ _ _ v hv _⟩
  rw [h3] at h4
  obtain ⟨w, hw⟩ := h4
  exact exists_isGen_pull (translDiff P.A P.L x) w hw _
end GlobalTheory
