-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrVB.chg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:56:03.102096+00:00
-- url     : https://prove2.me/submissions/a109b291-606d-4676-a25a-618016d644ce

import Mathlib
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinatesStatement
import Definitions.hex_58.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGoodStatement
import Definitions.hex_c5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstantStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_e2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenFiniteInfIffStatement
import Definitions.hex_11.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVectorBundle
import Theorems.hex_8b.hex_34.Thm_GlobalTheory_CompanionTheory_GrVB_rp_class
import Theorems.hex_28.hex_14.Thm_GlobalTheory_CompanionTheory_GrVB_isLift_res
import Theorems.hex_95.hex_76.Thm_GlobalTheory_CompanionTheory_GrVB_rp_sum
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrVB
open GlobalTheory.CompanionTheory.GrForm
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
namespace GlobalTheory.CompanionTheory.GrVB
theorem _root_.solution (hE : StExists) (hA : StAdd) (hR : StRes) (hAct : StAct) {W W₂ : X.Opens} (h : W ≤ W₂) {da db : ℕ}
    {ta : Fin da → Γ(X, W₂)} {tb : Fin db → Γ(X, W₂)} {ua : Fin da → ∀ T : Thick (LL q), T.B}
    {ub : Fin db → ∀ T : Thick (LL q), T.B} (hua : IsLift W₂ ta ua) (hub : IsLift W₂ tb ub)
    {P P₂ : ObjectProperty (Thick (LL q))} (hPP : P ≤ P₂) (hP : ∀ T, P T → InU W T) (hP₂ : ∀ T, P₂ T → InU W₂ T) {r : ℕ}
    (A : HU (GF q r) P₂ r ≃+ (Idx r da → Γ(X, W₂))) (hA' : ∀ cl, Rp (W := W₂) P₂ ua (A cl) cl)
    (B : HU (GF q r) P₂ r ≃+ (Idx r db → Γ(X, W₂))) (hB' : ∀ cl, Rp (W := W₂) P₂ ub (B cl) cl)
    [DecidableEq (Idx r db)] (x : HU (GF q r) P r) (y : Idx r db → Γ(X, W)) (hy : Rp (W := W) P ub y x) :
    Rp (W := W) P ua (fun k => ∑ k', rs h (A (B.symm (Pi.single k' 1)) k) * y k') x := by
  have hua' : IsLift W (fun i => rs h (ta i)) ua := isLift_res h hua fun _ => rfl
  have hub' : IsLift W (fun i => rs h (tb i)) ub := isLift_res h hub fun _ => rfl
  have hb1 : ∀ k', Rp (W := W₂) P₂ ub (Pi.single k' 1) (B.symm (Pi.single k' 1)) := fun k' => by
    have := hB' (B.symm (Pi.single k' 1))
    rwa [AddEquiv.apply_symm_apply] at this
  choose m hm using fun k' => hAct W P hP r (y k')
  have hd1 : ∀ k', Rp (W := W) P ub (fun I => y k' * rs h ((Pi.single k' 1 : Idx r db → Γ(X, W₂)) I))
      (m k' ((resU (GF q r) hPP).pull r (B.symm (Pi.single k' 1)))) := fun k' =>
    hm k' _ _ hub' _ _ (hR W₂ W h tb ub hub P₂ P hPP hP₂ hP r _ _ (hb1 k'))
  have hd2 : ∀ k', Rp (W := W) P ua (fun I => y k' * rs h (A (B.symm (Pi.single k' 1)) I))
      (m k' ((resU (GF q r) hPP).pull r (B.symm (Pi.single k' 1)))) := fun k' =>
    hm k' _ _ hua' _ _ (hR W₂ W h ta ua hua P₂ P hPP hP₂ hP r _ _ (hA' _))
  have s1 := rp_sum hE hA hub' hP Finset.univ _ _ fun k' _ => hd1 k'
  have s2 := rp_sum hE hA hua' hP Finset.univ _ _ fun k' _ => hd2 k'
  have e1 : (∑ k', fun I => y k' * rs h ((Pi.single k' 1 : Idx r db → Γ(X, W₂)) I)) = y := by
    funext I
    rw [Finset.sum_apply, Finset.sum_eq_single I]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne (Ne.symm hb)]
    · simp
  rw [e1] at s1
  rw [rp_class s1 hy] at s2
  convert s2 using 1
  funext k
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end GlobalTheory.CompanionTheory.GrVB
