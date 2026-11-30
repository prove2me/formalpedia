-- Prove2me | solution 1 for GlobalTheory.GoodPoint.goodPt_of_irred_of_mulPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:06:03.752267+00:00
-- url     : https://prove2.me/submissions/e564163c-d004-4cc0-91aa-fa54d4c7f97c

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
import Theorems.hex_75.hex_ca.Thm_GlobalTheory_GoodPoint_sec_eq_zero_of_flat
import Theorems.hex_43.hex_d4.Thm_GlobalTheory_GoodPoint_comp_mulA
import Theorems.hex_7e.hex_2a.Thm_GlobalTheory_GoodPoint_unitInv_mulT
import Theorems.hex_22.hex_f4.Thm_GlobalTheory_GoodPoint_ptSecT_translT
import Theorems.hex_fa.hex_f2.Thm_GlobalTheory_GoodPoint_ptSecT_mulT
import Theorems.hex_6a.hex_7c.Thm_GlobalTheory_GoodPoint_powVal_act
import Theorems.hex_1d.hex_87.Thm_GlobalTheory_GoodPoint_isUnit_powVal
import Theorems.hex_10.hex_8d.Thm_GlobalTheory_GoodPoint_exists_frame_of_isUnit
import Theorems.hex_e5.hex_9f.Thm_GlobalTheory_GoodPoint_exists_pow_eq
import Theorems.hex_42.hex_e5.Thm_GlobalTheory_GoodPoint_thetaGrp_pt_pow
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodPoint
namespace GlobalTheory.GoodPoint
theorem _root_.solution :
    IrredSt → (∀ (S : Scheme.{0}) (P : PolAV S) (n : ℕ), ∃ α : LB.Gen (LB.LinComb P.L (K := Fin 2) ![𝟙 P.A.left, (mulA P.A n).left] ![(n : ℤ) ^ 2, -1]), α.IsGen) → (∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (n : ℕ), 1 ≤ n → IsFinite (mulA P.A n).left ∧ Flat (mulA P.A n).left ∧ Surjective (mulA P.A n).left ∧ (IsUnit (n : Γ(S, ⊤)) → Etale (mulA P.A n).left)) → (∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (P : PolAV S) (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ S) (n : ℕ), 2 ≤ n → ∀ x : Over.mk t ⟶ P.A, ∃ (s : LB.Sec (LPow P.A P.L n (Over.mk t))) (τ : LB.Gen (LB.LinComb P.L (Y := (Over.mk t).left) (K := Fin 1) (fun _ => x.left) (fun _ => (n : ℤ)))) (v : Γ((Over.mk t).left, ⊤)), τ.IsGen ∧ IsValueAt P.A P.L n s x τ v ∧ IsUnit v) → GoodPtSt := by
  intro hirr hpull hmul hgen K _ _ P n hn hnK th hth a
  obtain ⟨h1, -, h3, h4⟩ := hmul _ P n (by omega)
  have : Etale (mulA P.A n).left := h4 (by
    simpa using (Ne.isUnit hnK).map (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
  have hs : Subsingleton (baseOver (Spec (CommRingCat.of K))).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have z : (baseOver (Spec (CommRingCat.of K))).left := IsLocalRing.closedPoint K
  obtain ⟨α, hα⟩ := hpull _ P n
  obtain ⟨b, rfl⟩ := exists_pow_eq P n a
  by_contra hcon
  have h4 : 4 ≤ n * n := by nlinarith
  have hk : ((n * n : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; ring
  have em : (mulT P.A (baseOver (Spec (CommRingCat.of K))) n).left ≫ (snd _ P.A).left =
      (snd _ P.A).left ≫ (mulA P.A n).left := by
    rw [← Over.comp_left, ← Over.comp_left, comp_mulA, mulT, lift_snd]
  obtain ⟨s₁, hs₁⟩ := exists_sec P.isLB
    (φ' := fun _ : Fin 1 => (snd (baseOver (Spec (CommRingCat.of K))) P.A).left) (ε' := fun _ => ((n * n : ℕ) : ℤ))
    (fun U _ h => by
      rw [hk]
      apply Additive.ofMul.injective
      simp [Fin.prod_univ_succ, Fintype.prod_sum_type, em, -Over.snd_left])
    (pullMulSec (L := P.L) (φ := fun _ : Fin 1 => (snd (baseOver (Spec (CommRingCat.of K))) P.A).left)
      (ε := fun _ => 1) th (mulT P.A (baseOver _) n).left (LB.pullGen P.L _ _ α (snd _ P.A).left)
      (DVR.pullGen_isGen _ _ _ _ hα _))
  have hv : ∀ (Z : Scheme.{0}) r (y : Z) J, Good P.L y J → ∃ c : (Z.presheaf.stalk y)ˣ,
      powVal (a := ((n * n : ℕ) : ℤ)) s₁ r y J = powVal th (r ≫ (mulT P.A (baseOver _) n).left) y J * c.val :=
    fun Z r y J hJ => ⟨_, (hs₁ Z r y J hJ).trans (sval_pullMulSec _ _ _ _ r y hJ)⟩
  let B : Set (baseOver (Spec (CommRingCat.of K)) ⟶ P.A) := {q | ∃ w, (w ^ n) ^ n = 1 ∧ q = b * w}
  rcases hirr K P (n * n) (Or.inr h4) (by push_cast; exact mul_ne_zero hnK hnK) (vanishing P.L _ B)
    (fun θ s s' h hsB q ⟨w, hw, hq⟩ y J hJ => by
      obtain ⟨c, hc⟩ := powVal_act h (ptSecT P.A q).left hJ
      rw [← Over.comp_left, ptSecT_translT] at hc
      refine (congrArg (· ∈ IsLocalRing.maximalIdeal _) hc).mpr (Ideal.mul_mem_left _ _ (hsB _ ⟨θ.pt * w, ?_, ?_⟩ y J hJ))
      · rw [mul_pow, mul_pow, hw, thetaGrp_pt_pow P n α hα hk θ, _root_.one_mul]
      · rw [hq, mul_left_comm]) with h | h
  · have hm : SecM.ofSec P.A (a := ((n * n : ℕ) : ℤ)) s₁ ∈ vanishing P.L _ B := by
      rintro q ⟨w, hw, rfl⟩ y J hJ
      obtain ⟨c, hc⟩ := hv _ (ptSecT P.A (b * w)).left y J hJ
      rw [← Over.comp_left, ptSecT_mulT, mul_pow] at hc
      refine (congrArg (· ∈ IsLocalRing.maximalIdeal _) hc).mpr (Ideal.mul_mem_right _ _ fun hu => hcon ?_)
      obtain ⟨τ, hτ, hval⟩ := exists_frame_of_isUnit th (b ^ n * w ^ n) hJ hu
      have : Nonempty (⊤ : (baseOver (Spec (CommRingCat.of K))).left.Opens) := ⟨⟨z, trivial⟩⟩
      exact ⟨w ^ n, hw, τ, 1, hτ, hval, one_ne_zero⟩
    rw [h, Submodule.mem_bot] at hm
    refine hth (Subtype.ext (funext fun j => ?_))
    have : IsIso (unitInv P.A).left := inferInstanceAs (IsIso ((Over.forget _).map (unitInv P.A)))
    refine sec_eq_zero_of_flat P.isLB ((mulA P.A n).left ≫ (unitInv P.A).left) th (fun y J hJ => ?_) j
    obtain ⟨c, hc⟩ := hv _ (unitInv P.A).left y J hJ
    rw [← Over.comp_left, unitInv_mulT, Over.comp_left] at hc
    refine (Units.mul_left_eq_zero c).1 (hc.symm.trans ?_)
    exact (congrArg (gs _ y _) (congrFun (congrArg Subtype.val hm) _)).trans (gs_zero _ y _)
  · obtain ⟨s, τ, v, -, hval, hv⟩ := hgen _ P K (𝟙 _) (n * n) (by omega) b
    choose J hJ using fun χ : (baseOver (Spec (CommRingCat.of K))).left ⟶ P.A.left => exists_chart P.isLB (χ z)
    have hm : SecM.ofSec P.A s ∈ vanishing P.L _ B := by rw [h]; trivial
    exact hm b ⟨1, by rw [one_pow, one_pow], (_root_.mul_one b).symm⟩ z J hJ (isUnit_powVal hval hv hJ)
end GlobalTheory.GoodPoint
