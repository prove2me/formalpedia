-- Prove2me | solution 1 for GlobalTheory.AnValThPow.thConst_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T10:14:47.879584+00:00
-- url     : https://prove2.me/submissions/674c3be9-8977-4c62-b930-613d068772dd

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GeneratorReadingCorrMulInv
import Definitions.hex_85.hex_39.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaConstantPowEqOneOfPowerTrivial
import Theorems.hex_47.hex_e3.Thm_GlobalTheory_AnValThPow_telescope
import Theorems.hex_49.hex_4e.Thm_GlobalTheory_AnValThPow_herm_smul_left
import Theorems.hex_95.hex_7a.Thm_GlobalTheory_AnValThPow_herm_nat_right
import Theorems.hex_11.hex_2f.Thm_GlobalTheory_AnValThPow_pt_translPt
import Theorems.hex_bc.hex_0a.Thm_GlobalTheory_AnValThPow_pt_translT
import Theorems.hex_4d.hex_b3.Thm_P2M_GlobalTheory_AnValThPow_pow__zero_f69565d90217
import Theorems.hex_8a.hex_82.Thm_P2M_GlobalTheory_AnValThPow_pow__one_945babf67567
import Theorems.hex_6b.hex_7d.Thm_GlobalTheory_AnValThPow_val_powGen
import Theorems.hex_1b.hex_17.Thm_GlobalTheory_AnValThPow_e_nat
import Theorems.hex_c3.hex_b2.Thm_GlobalTheory_AnValGenCorr_genRd_corr_mul_inv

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
namespace GlobalTheory.AnValThPow
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
section
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] {T : Over S}
private theorem isChart_choose_and_symm_apply (L : LB A.left) (k : ℤ) (θ : ThetaGrp A L k T) (n : ℕ) (q : Sp ℂ ⟶ (T ⊗ A).left)
    (j : Fin n × Fin 2 → L.ι) (hj : ⊤ ≤ q ⁻¹ᵁ LB.wchart L (powφ A θ.pt n) j) (i : Fin n) :
    ⊤ ≤ (q ≫ (translT A (θ.pt ^ (i : ℕ))).left) ⁻¹ᵁ
      LB.wchart L ![(snd T A).left, (translPt A θ.pt).left] (fun b => j (i, b)) := by
  intro p _
  have hp := hj (show p ∈ (⊤ : (Sp ℂ).Opens) from trivial)
  unfold LB.wchart at hp ⊢
  unfold powφ at hp
  simp at hp ⊢
  exact hp i
end
end GlobalTheory.AnValThPow
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AnValThPow
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AnValThPow
theorem _root_.solution : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (L : RigLB A) (x0 : Sp ℂ ⟶ S) (g : ℕ) (Φ : AnFr A L x0 g), ∀ (k : ℤ) (n : ℕ) (U : ThetaGrp A L.L k (Over.mk x0)) (x : Fin g → ℂ) (c : ℂ), Φ.ThConst k U x c → (n : ℂ) • x ∈ Φ.lat → LB.Gen.Corr L.L _ _ _ _ (powGen A L.L k U n) (LB.oneGen L.L) → c ^ n * Φ.χ ((n : ℂ) • x) ^ k = 1 := by
  intro S A _ _ L x0 g Φ k n U x c hT hx hC
  obtain ⟨hpt, hrd⟩ := hT
  have he0 : Φ.e 0 = 1 := (Φ.e_ker 0).mpr Φ.lat.zero_mem
  have hpts : ∀ m : ℕ, (ptSecT A (Φ.e 0)).left ≫ (translPt A (U.pt ^ m)).left = (Φ.e ((m : ℂ) • x)).left := by
    intro m
    rw [← Over.comp_left, pt_translPt, he0, _root_.mul_one, hpt, ← e_nat]
  have hptT : ∀ m : ℕ, (ptSecT A (Φ.e 0)).left ≫ (translT A (U.pt ^ m)).left =
      (ptSecT A (Φ.e ((m : ℂ) • x))).left := by
    intro m
    rw [← Over.comp_left, pt_translT, he0, _root_.mul_one, hpt, ← e_nat]
  have hs : ∀ m : ℕ, (((m + 1 : ℕ)) : ℂ) • x = x + (m : ℂ) • x := by
    intro m; push_cast; rw [add_smul, one_smul, add_comm]
  have hG : Φ.GenRd (powφ A U.pt n) _ (powGen A L.L k U n) (ptSecT A (Φ.e 0)).left
      (fun p => ![((p.1 : ℕ) : ℂ) • x, x + ((p.1 : ℕ) : ℂ) • x] p.2)
      (∏ i : Fin n, c * fock Φ.Hm k x (fun _ => 1) (((i : ℕ) : ℂ) • x)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, b⟩
      rcases (show b = 0 ∨ b = 1 by fin_cases b <;> simp) with rfl | rfl
      · rw [powφ_zero, hpts]; rfl
      · rw [powφ_one, hpts, hs]; rfl
    · intro j hj
      rw [val_powGen A L.L k U n _ j hj, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hc := isChart_choose_and_symm_apply A L.L k U n _ j hj i
      rw [hptT] at hc ⊢
      exact (hrd (((i : ℕ) : ℂ) • x)).2 _ hc
  have h1 : Φ.GenRd _ _ (LB.oneGen L.L) (ptSecT A (Φ.e 0)).left (fun e => e.elim) 1 := by
    refine ⟨fun kk => kk.elim, fun j' hj' => ?_⟩
    unfold valAt'
    rw [dif_pos hj']
    unfold valAt LB.oneGen
    simp only [Units.val_one, Fintype.prod_empty, _root_.mul_one]
    exact (congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom (map_one _)).trans (map_one _)
  obtain ⟨J, hJ, heq⟩ := (GlobalTheory.AnValGenCorr.genRd_corr_mul_inv S A L x0 g Φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hG h1).1 hC
  simp only [Fintype.prod_empty, _root_.one_mul] at heq
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → ℂ, f = fun m : ℕ => Φ.fr (J (translPt A (U.pt ^ m)).left) ((m : ℂ) • x) := ⟨_, rfl⟩
  have hf : ∀ m, f m ≠ 0 := by
    intro m
    rw [hfdef]
    have hc := hJ (translPt A (U.pt ^ m)).left
    rw [hpts m] at hc
    exact Φ.fr_ne _ _ hc
  have key : ∏ i ∈ Finset.range n, (c * Complex.exp (-((k : ℂ) * Real.pi * (i * hermForm Φ.Hm x x)) -
      (k : ℂ) * Real.pi * hermForm Φ.Hm x x / 2) * (f i ^ k * f (i + 1) ^ (-k))) = 1 := by
    refine Eq.trans ?_ heq
    rw [Finset.prod_range, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Fin.prod_univ_two, powφ_zero, powφ_one, hfdef]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, fock, herm_smul_left, hs,
      _root_.mul_one, powε]
  rw [telescope c (hermForm Φ.Hm x x) k f hf n] at key
  have hpn : U.pt ^ n = U.pt ^ 0 := by rw [pow_zero, hpt, ← e_nat, (Φ.e_ker _).mpr hx]
  have hc0 := hJ (translPt A (U.pt ^ 0)).left
  rw [hpts 0] at hc0
  simp only [Nat.cast_zero, zero_smul] at hc0
  have hper := Φ.fr_per _ hx _ 0 hc0
  have h0 : hermForm Φ.Hm 0 ((n : ℂ) • x) = 0 := by simp [hermForm]
  simp only [h0, mul_zero, zero_add] at hper
  have hfn := hf n
  rw [hfdef] at key hfn
  simp only [hpn, Nat.cast_zero, zero_smul] at key hfn
  rw [hper, mul_zpow, mul_zpow] at key
  have hB : Complex.exp (-((k : ℂ) * (Real.pi / 2 * ((n : ℂ) * (n : ℂ) * hermForm Φ.Hm x x)))) *
      Complex.exp (Real.pi / 2 * hermForm Φ.Hm ((n : ℂ) • x) ((n : ℂ) • x)) ^ k = 1 := by
    rw [← Complex.exp_int_mul, ← Complex.exp_add, herm_smul_left, herm_nat_right, ← Complex.exp_zero]
    congr 1
    ring
  have hnk : Φ.fr (J (translPt A (U.pt ^ 0)).left) ((n : ℂ) • x) ^ k *
      Φ.fr (J (translPt A (U.pt ^ 0)).left) ((n : ℂ) • x) ^ (-k) = 1 := by
    rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hfn)]
  linear_combination key - c ^ n * Φ.χ ((n : ℂ) • x) ^ k *
    Complex.exp (-((k : ℂ) * (Real.pi / 2 * ((n : ℂ) * (n : ℂ) * hermForm Φ.Hm x x)))) *
    Complex.exp (Real.pi / 2 * hermForm Φ.Hm ((n : ℂ) • x) ((n : ℂ) • x)) ^ k * hnk -
    c ^ n * Φ.χ ((n : ℂ) • x) ^ k * hB
end GlobalTheory.AnValThPow
