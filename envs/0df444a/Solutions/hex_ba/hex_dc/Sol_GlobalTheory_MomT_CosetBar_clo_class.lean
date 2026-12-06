-- Prove2me | solution 1 for GlobalTheory.MomT.CosetBar.clo_class
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:20:22.532462+00:00
-- url     : https://prove2.me/submissions/6916aa97-9d3f-4ed2-b209-6c6047cb77ac

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexNeZeroOfSmul
import Theorems.hex_52.hex_77.Thm_GlobalTheory_MomT_CosetBar_brkE_add_right
import Theorems.hex_e2.hex_c8.Thm_GlobalTheory_MomT_CosetBar_char_sum
import Theorems.hex_4f.hex_37.Thm_GlobalTheory_MomT_CosetBar_lamC_mul
import Theorems.hex_59.hex_e4.Thm_GlobalTheory_MomT_CosetBar_lamC_sum
import Theorems.hex_9e.hex_91.Thm_GlobalTheory_MomT_CosetBar_mem_scl
import Theorems.hex_9d.hex_6b.Thm_GlobalTheory_MomT_CosetBar_nat_smul_mem
import Theorems.hex_07.hex_07.Thm_GlobalTheory_MomT_clo_comb
import Theorems.hex_a3.hex_47.Thm_P2M_GlobalTheory_MomT_CosetBar_lamC_zero__5337de9a808b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetBar
variable {X : Fields} (A : Amb X) {a b : ℕ}
theorem solution {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (M : AddSubgroup (HomE X.E a b))
    (hsd : ∀ x, x ∈ M ↔ ∀ y ∈ M, ∃ n : ℤ, imH A x y = n)
    (hadj : ∀ (r : X.E) (x y : HomE X.E a b), imH A (r • x) y = imH A x (star r • y))
    (hq : ∀ y t : HomE X.E a b, brkE A y t ∈ TaylorLogMetric.Qbar)
    {u : X.E} (hu : u * star u = 1) {N₀ N₁ : ℕ} (hpu : ∀ y ∈ M, (p : X.E) • u • y ∈ M) (hN : Nat.Coprime N₁ p) (hd : N₀ ∣ N₁)
    {R : Finset (HomE X.E a b)} (hR : IsReps M (scl ((N₁ : X.E) * u) M) R) {t : HomE X.E a b} (ht : (N₁ : X.E) • t ∈ M)
    {I : Type} (tab : HomE X.E a b → I → ℂ_[p]) (J : HomE X.E a b → I → ℂ_[p])
    (hJ : InIntClosure (M : Set (HomE X.E a b)) (fun x (k : HomE X.E a b × I) =>
      TaylorLogMetric.lamC lam (brkE A (((N₀ : X.E) * u) • k.1) x) * tab x k.2) {k | k.1 ∈ M} fun k => J (((N₀ : X.E) * u) • k.1) k.2)
    {γ : ℂ} (hγ : γ ∈ TaylorLogMetric.Qbar) (hγ1 : ‖TaylorLogMetric.lamC lam (γ * R.card)‖ ≤ 1) (Sup : Set (HomE X.E a b))
    (hSup : ∀ x, (N₁ : X.E) • (x - t) ∈ scl u M → x ∈ Sup) :
    InIntClosure Sup tab Set.univ fun m => ∑ y ∈ R, TaylorLogMetric.lamC lam (γ * brkE A y (-t)) * J y m := by
  have hp : p.Prime := Fact.out
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hu
  obtain ⟨k, rfl⟩ := hd
  have hN0 : (N₀ : X.E) ≠ 0 := by
    rintro h
    rw [Nat.cast_eq_zero.1 h] at hN
    exact hp.one_lt.ne' (by simpa using hN)
  have hc : ∀ y : HomE X.E a b, ((N₀ : X.E) * u) • ((N₀ : X.E) * u)⁻¹ • y = y := fun y => smul_inv_smul₀ (mul_ne_zero hN0 hu0) y
  have hs : ∀ x ∈ M, ((N₀ * k : ℕ) : X.E) • (x - t) ∈ M := fun x hx => by
    rw [smul_sub]; exact sub_mem (nat_smul_mem M _ hx) ht
  have := clo_comb (Sup' := Sup) (tab' := tab) (M' := Set.univ) hJ R (fun y _ => TaylorLogMetric.lamC lam (γ * brkE A y (-t)))
    (fun y m => (((N₀ : X.E) * u)⁻¹ • y, m)) (by
      intro y hy m _
      obtain ⟨z, hz, rfl⟩ := mem_scl.1 (hR.1 y hy)
      change ((N₀ : X.E) * u)⁻¹ • (((N₀ * k : ℕ) : X.E) * u) • z ∈ M
      rw [smul_smul, show ((N₀ : X.E) * u)⁻¹ * (((N₀ * k : ℕ) : X.E) * u) = k by push_cast; field_simp]
      exact nat_smul_mem M k hz)
    (fun x => TaylorLogMetric.lamC lam (γ * ∑ y ∈ R, brkE A y (x - t))) (fun x hx => by
      rcases char_sum A M hsd hadj hu hpu hN hR (hs x hx) with h | ⟨h, -⟩
      · simp [h, lamC_zero']
      · rwa [h]) (fun x hx hn => by
      rcases char_sum A M hsd hadj hu hpu hN hR (hs x hx) with h | ⟨-, h⟩
      · simp [h, lamC_zero']
      · exact absurd (hSup x h) hn) (fun x _ m _ => by
      rw [Finset.mul_sum, lamC_sum _ _ _ (fun y _ => mul_mem hγ (hq _ _)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hc]
      rw [← mul_assoc, ← lamC_mul lam (mul_mem hγ (hq _ _)) (hq _ _), mul_assoc γ, ← brkE_add_right, neg_add_eq_sub])
  simpa only [hc] using this
