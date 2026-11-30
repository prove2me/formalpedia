-- Prove2me | solution 1 for GlobalTheory.Ex.RecPeriods.exists_iso_onG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:47:10.185774+00:00
-- url     : https://prove2.me/submissions/73ff2454-1b45-4d61-bdc4-ebd03fab7b07

import Mathlib
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotAllMatchRankZero
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataTorsionStructureAlgClosed
import Definitions.hex_f6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoOnG
import Theorems.hex_bf.hex_e4.Thm_GlobalTheory_Ex_RecPeriods_cubN_iso
import Theorems.hex_cb.hex_7d.Thm_GlobalTheory_Ex_RecPeriods_exists_lift
import Theorems.hex_53.hex_98.Thm_GlobalTheory_Ex_RecPeriods_exists_partner
import Theorems.hex_16.hex_7b.Thm_GlobalTheory_Ex_RecPeriods_root_eq
import Theorems.hex_91.hex_e6.Thm_GlobalTheory_Ex_RecPeriods_c_psi
import Theorems.hex_68.hex_90.Thm_GlobalTheory_Ex_NumD_Iso_rel_one
import Theorems.hex_5f.hex_54.Thm_GlobalTheory_Ex_NumD_QT_pow_b
import Theorems.hex_61.hex_6c.Thm_GlobalTheory_Ex_QStr_exists_lift
import Theorems.hex_bf.hex_3c.Thm_GlobalTheory_Ex_QStr_root_over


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
namespace GlobalTheory.Ex.RecPeriods
theorem _root_.solution : AllMatch fun {_} _ {N} {N'} {_} μ _ _ => μ.A → ∀ e, μ.B e → μ.Term e → ∀ I : NumB.Iso N.toNumB N'.toNumB, μ.OnB I → ∃ J : NumD.Iso N N', J.toIso = I ∧ J.e = e ∧ μ.OnG J := by
  intro C _ _ _ _ N N' q q' n g g' _ hn _ _ _ ht ht' μ _ e hB hT I hI
  have hN := QStr.exists_lift N
  have hQ : ∀ (j : ℕ) (y : N.X), ∃ p : N.QT (n ^ j), p.1.1.toAdd = y := fun j y => by
    have hd : ∀ (i : ℕ) (x : N.A), ∃ b, b ^ n ^ i = x := fun i => by
      induction i with
      | zero => exact fun x => ⟨x, pow_one x⟩
      | succ i ih =>
        intro x
        obtain ⟨a, rfl⟩ := ih x
        obtain ⟨b, rfl⟩ := ht.div a
        exact ⟨b, by rw [pow_succ', pow_mul]⟩
    obtain ⟨b, hb⟩ := hd j (N.io y).b
    obtain ⟨γ, -, hγ⟩ := QStr.root_over N hn.pow.pos.ne' (N.io y) b hb
    exact ⟨⟨(Multiplicative.ofAdd y, γ), hγ⟩, rfl⟩
  have main : ∀ χ, N'.c (e χ) = I.φ (N.c χ) ∧ (I.lam * (N'.ψ (e χ) * I.h (N.c χ)) : Cˣ) = μ.c₀ * N.ψ χ := fun χ => by
    obtain ⟨p₁, rfl⟩ := hQ 1 χ
    exact c_psi μ hn hN ht' hB hT hI p₁
  have hl : (I.lam : C) = μ.c₀ := by simpa [I.h_one] using (main 0).2
  refine ⟨⟨I, e, fun χ => (main χ).1, fun χ => ?_⟩, rfl, rfl, fun j p p' h hp hp' => ?_⟩
  · have := (main χ).2
    rw [← hl, ← Units.val_mul, Units.val_inj] at this
    exact mul_left_cancel this
  · have hb := hI j p p' h hp hp'
    have h1 : p.1.2 ^ n ^ j = 1 := by rw [N.mem_QT.1 p.2, hp]; exact N.io_zero
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have h1' : p'.1.2 ^ n ^ 0 = 1 := by rw [N'.mem_QT.1 p'.2, hp']; exact N'.io_zero
      rw [(pow_one p.1.2).symm.trans h1, (pow_one p'.1.2).symm.trans h1']
      exact NumD.Iso.rel_one _
    refine ⟨hb, fun χ => ?_⟩
    obtain ⟨p₁, rfl⟩ := hQ j χ
    obtain ⟨p₁', h₁, he⟩ := exists_partner μ hB j _ rfl p₁
    have hr := root_eq μ hn hN ht' hB hT hI j hj p₁ p₁' h₁ he
    have w := μ.wp _ _ _ _ _ h h₁
    have a := cubN_iso I (n ^ j) p₁.1.2.b p.1.2.b
    have b := cubN_iso I (n ^ j) p.1.2.b p₁.1.2.b
    rw [N.QT_pow_b] at a
    rw [← NumD.Gt.pow_b, h1, NumD.Gt.one_b, I.h_one, one_mul, mul_comm p.1.2.b] at b
    simp only [NumD.wp, NumD.tk, hp, hp', he, hr, hb, toAdd_one, NumD.Gt.s_zero] at w
    change p'.1.2.s (e p₁.1.1.toAdd) * I.h (N.c p₁.1.1.toAdd * p.1.2.b) =
      p.1.2.s p₁.1.1.toAdd * I.h (N.c p₁.1.1.toAdd) * I.h p.1.2.b
    replace a := congrArg Additive.ofMul a
    replace b := congrArg Additive.ofMul b
    replace w := congrArg Additive.ofMul w
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow, ofMul_div, ofMul_one] at a b w ⊢
    linear_combination (norm := module) w - a + b
end GlobalTheory.Ex.RecPeriods
