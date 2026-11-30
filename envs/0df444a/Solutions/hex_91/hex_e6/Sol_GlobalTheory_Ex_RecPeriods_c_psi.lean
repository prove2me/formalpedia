-- Prove2me | solution 1 for GlobalTheory.Ex.RecPeriods.c_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:22:08.673462+00:00
-- url     : https://prove2.me/submissions/2c80362d-4e4d-4eb5-b1d6-8315642d8d07

import Mathlib
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosed
import Definitions.hex_f6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoOnG
import Theorems.hex_30.hex_1b.Thm_GlobalTheory_Ex_RecPeriods_mulq_iso
import Theorems.hex_53.hex_98.Thm_GlobalTheory_Ex_RecPeriods_exists_partner
import Theorems.hex_86.hex_e6.Thm_GlobalTheory_Ex_RecPeriods_uth_prop
import Theorems.hex_16.hex_7b.Thm_GlobalTheory_Ex_RecPeriods_root_eq
import Theorems.hex_5f.hex_54.Thm_GlobalTheory_Ex_NumD_QT_pow_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.RecPeriods
variable {C : Type} [NormedField C] {N N' : NumD C} {n : ℕ} (μ : Match N N' n)
namespace GlobalTheory.Ex.RecPeriods
theorem _root_.solution [IsAlgClosed C] (hn : Odd n) (hN : ∀ b : N.A, ∃ γ : N.Gt, γ.b = b) {g' : ℕ} (ht : N'.Tors n g')
    {e : N.X ≃+ N'.X} (hB : μ.B e) (hT : μ.Term e) {I : NumB.Iso N.toNumB N'.toNumB} (hI : μ.OnB I)
    (p₁ : N.QT (n ^ 1)) : N'.c (e p₁.1.1.toAdd) = I.φ (N.c p₁.1.1.toAdd) ∧
      (I.lam * (N'.ψ (e p₁.1.1.toAdd) * I.h (N.c p₁.1.1.toAdd)) : Cˣ) = μ.c₀ * N.ψ p₁.1.1.toAdd := by
  obtain ⟨p₁', h₁, he⟩ := exists_partner μ hB 1 _ rfl p₁
  have hr := root_eq μ hn hN ht hB hT hI 1 le_rfl p₁ p₁' h₁ he
  have hc : N'.c (e p₁.1.1.toAdd) = I.φ (N.c p₁.1.1.toAdd) := by
    rw [← he, ← N'.QT_pow_b, ← N.QT_pow_b, hr, map_pow]
  refine ⟨hc, ?_⟩
  obtain ⟨t, ht₁, ht₂⟩ := ht.good (I.φ (N.c p₁.1.1.toAdd))
  obtain ⟨b', rfl⟩ := ht.div t
  obtain ⟨b, rfl⟩ := I.φ.surjective b'
  have hb : b ^ (n ^ 1) ^ 2 = 1 := by
    apply I.φ.injective
    rw [map_pow, map_one, pow_one, sq, pow_mul, ht₁]
  have u := uth_prop μ hn hN hB hT hI 1 p₁ p₁' h₁ he b hb
  have u0 : N'.uth (n ^ 1) (I.φ b) (I.φ p₁.1.2.b) ≠ 0 := by
    refine mul_ne_zero (Units.ne_zero _) (mul_ne_zero ?_ (Units.ne_zero _))
    rw [mul_pow, ← map_pow, N.QT_pow_b, show I.φ b ^ n ^ 1 = I.φ b ^ n by rw [pow_one],
      ← norm_ne_zero_iff, ht₂]
    exact one_ne_zero
  rw [hr] at u
  replace u := mul_right_cancel₀ u0 u
  have q := congrArg Units.val (mulq_iso I (n ^ 1) p₁.1.2.b)
  rw [N.QT_pow_b] at q
  refine mul_left_cancel₀ (mulq N.θ N.σ (n ^ 1) p₁.1.2.b).ne_zero ?_
  simp only [Units.val_mul] at u q ⊢
  linear_combination u - (I.lam : C) * (N'.ψ (e p₁.1.1.toAdd) : C) * q
end GlobalTheory.Ex.RecPeriods
