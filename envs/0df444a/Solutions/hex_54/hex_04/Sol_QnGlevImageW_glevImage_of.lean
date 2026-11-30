-- Prove2me | solution 1 for QnGlevImageW.glevImage_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T05:15:56.785049+00:00
-- url     : https://prove2.me/submissions/3bd6a0fa-cab7-4101-abb6-7c9f00b70274

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Theorems.hex_0c.hex_39.Thm_QnGlevImageW_mulVec_bvec
import Theorems.hex_19.hex_f6.Thm_QnGlevImageW_levPos_mem
import Theorems.hex_83.hex_fa.Thm_QnGlevImageW_sum_block
import Theorems.hex_07.hex_d6.Thm_QnGlevImageW_hpk_shift
import Theorems.hex_83.hex_eb.Thm_QnGlevImageW_hpk_partner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open QnGlevImageW
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
namespace QnGlevImageW
theorem _root_.solution (_hH : LevHom) (hU : LevUH) : GlevImage := by
  intro k i r'
  ext g
  constructor
  · rintro ⟨hg, hfix⟩
    have hg' : gᴴ * Hpk k (i + r') * g = Hpk k (i + r') := hg
    have hcol : ∀ q : Fin (2 * (i + r') + k + 1), ¬(i ≤ q.val ∧ q.val < 2 * r' + k + 1 + i) →
        ∀ p, g p q = if p = q then 1 else 0 := by
      intro q hq p
      have hqlt := q.isLt
      by_cases hqi : q.val < i
      · have h := (hfix ⟨q.val, by omega⟩ (by simpa using hqi)).1
        have e : eI k (i + r') ⟨q.val, by omega⟩ = q := Fin.ext (by simp [eI])
        rw [e, mulVec_bvec] at h
        have := congrFun h p
        simpa [bvec, Pi.single_apply] using this
      · have h := (hfix ⟨2 * (i + r') + k - q.val, by omega⟩ (by simp; omega)).2
        have e : esI k (i + r') ⟨2 * (i + r') + k - q.val, by omega⟩ = q := Fin.ext (by simp [esI]; omega)
        rw [e, mulVec_bvec] at h
        have := congrFun h p
        simpa [bvec, Pi.single_apply] using this
    have hrow : ∀ p : Fin (2 * (i + r') + k + 1), ¬(i ≤ p.val ∧ p.val < 2 * r' + k + 1 + i) →
        ∀ Q, g p Q = if Q = p then 1 else 0 := by
      intro p hp Q
      have hplt := p.isLt
      obtain ⟨X, hXv⟩ : ∃ X : Fin (2 * (i + r') + k + 1), X.val = 2 * (i + r') + k - p.val :=
        ⟨⟨2 * (i + r') + k - p.val, by omega⟩, rfl⟩
      have hX : ¬(i ≤ X.val ∧ X.val < 2 * r' + k + 1 + i) := by omega
      have h1 : ∀ y, (gᴴ * Hpk k (i + r')) X y = Hpk k (i + r') X y := by
        intro y
        rw [Matrix.mul_apply]
        simp only [conjTranspose_apply, hcol X hX]
        rw [Finset.sum_eq_single X (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ X) h)]
        simp
      have h2 := congrFun (congrFun hg' X) Q
      rw [Matrix.mul_apply] at h2
      simp only [h1, hpk_partner k i r' X p hXv hp, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
      exact h2
    have hblk : ∀ p q : Fin (2 * (i + r') + k + 1), ¬(i ≤ p.val ∧ p.val < 2 * r' + k + 1 + i) →
        (i ≤ q.val ∧ q.val < 2 * r' + k + 1 + i) → g p q = 0 := by
      intro p q hp hq
      rw [hrow p hp q, if_neg]
      rintro rfl
      exact hp hq
    refine ⟨Matrix.of fun x y => g (levPos k i r' x) (levPos k i r' y), ?_, ?_⟩
    · show _ = _
      ext s t
      have h := congrFun (congrFun hg' (levPos k i r' s)) (levPos k i r' t)
      rw [hpk_shift] at h
      rw [← h, Matrix.mul_apply, Matrix.mul_apply,
        sum_block k i r' (fun Y => (gᴴ * Hpk k (i + r')) (levPos k i r' s) Y * g Y (levPos k i r' t))
          (fun Y hY => by simp only [hblk Y _ hY (levPos_mem k i r' t), mul_zero])]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply,
        sum_block k i r' (fun x => (gᴴ) (levPos k i r' s) x * Hpk k (i + r') x (levPos k i r' y))
          (fun x hx => by simp only [conjTranspose_apply, hblk x _ hx (levPos_mem k i r' s), star_zero, zero_mul])]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [conjTranspose_apply, hpk_shift, Matrix.of_apply]
    · ext p q
      simp only [ιLev, Matrix.of_apply]
      by_cases hp : i ≤ p.val ∧ p.val < 2 * r' + k + 1 + i
      · rw [dif_pos hp]
        by_cases hq : i ≤ q.val ∧ q.val < 2 * r' + k + 1 + i
        · rw [dif_pos hq]
          congr 1 <;> (apply Fin.ext; simp only [levPos]; omega)
        · rw [dif_neg hq, hcol q hq p, if_neg]
          rintro rfl
          exact hq hp
      · rw [dif_neg hp, hrow p hp q]
        rcases eq_or_ne p q with h | h
        · subst h; simp
        · simp [h, h.symm]
  · rintro ⟨g₀, hg₀, rfl⟩
    refine ⟨hU k i r' g₀ hg₀, ?_⟩
    intro a ha
    have ha' : a.val < i := ha
    have := a.isLt
    constructor
    · rw [mulVec_bvec]
      funext p
      have := p.isLt
      dsimp only [ιLev, bvec, eI]
      simp only [Pi.single_apply, Fin.ext_iff]
      ((split_ifs <;> first | rfl | (exfalso; omega)))
    · rw [mulVec_bvec]
      funext p
      have := p.isLt
      dsimp only [ιLev, bvec, esI]
      simp only [Pi.single_apply, Fin.ext_iff]
      ((split_ifs <;> first | rfl | (exfalso; omega)))
end QnGlevImageW
