-- Prove2me | solution 1 for ProactiveUpgrade.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T21:22:50.84202+00:00
-- url     : https://prove2.me/submissions/81507fa3-3b46-43d6-9d54-6f0293751785

import Mathlib
import Definitions.hex_5b.hex_43.Def_ProactiveUpgrade_Model
import Definitions.hex_72.hex_1d.Def_ProactiveUpgrade_vhat
import Definitions.hex_76.hex_af.Def_ProactiveUpgrade_IsValid
import Definitions.hex_1a.hex_9c.Def_ProactiveUpgrade_subproblems

namespace ProactiveUpgrade.Lemma3Aux

open ProactiveUpgrade

variable {m : ℕ} (i : Fin m)

def lo (x : Fin m → ℕ) : Fin i.val → ℕ := fun k => x (Fin.castLE i.isLt.le k)

def hi (x : Fin m → ℕ) : Fin (m - i.val) → ℕ := fun k => x ⟨i.val + k.val, by omega⟩

lemma dec_apply_i (x : Fin m → ℕ) (hx : x i = 0) (j : Fin m) : dec x j i = 0 := by
  unfold dec
  rcases eq_or_ne i j with rfl | h
  · simp [hx]
  · rw [Function.update_of_ne h]; exact hx

lemma lo_dec_lt (x : Fin m → ℕ) (k : Fin i.val) :
    lo i (dec x (Fin.castLE i.isLt.le k)) = dec (lo i x) k := by
  funext j; simp only [lo, dec, Function.update_apply, Fin.ext_iff, Fin.val_castLE]

lemma hi_dec_lt (x : Fin m → ℕ) (k : Fin i.val) :
    hi i (dec x (Fin.castLE i.isLt.le k)) = hi i x := by
  funext j; simp only [hi, dec, Function.update_apply, Fin.ext_iff, Fin.val_castLE]
  rw [if_neg (by omega)]

lemma lo_dec_ge (x : Fin m → ℕ) (k : Fin (m - i.val)) :
    lo i (dec x ⟨i.val + k.val, by omega⟩) = lo i x := by
  funext j; simp only [lo, dec, Function.update_apply, Fin.ext_iff, Fin.val_castLE]
  rw [if_neg (by omega)]

lemma hi_dec_ge (x : Fin m → ℕ) (k : Fin (m - i.val)) :
    hi i (dec x ⟨i.val + k.val, by omega⟩) = dec (hi i x) k := by
  funext j; simp only [hi, dec, Function.update_apply, Fin.ext_iff]
  by_cases h : j.val = k.val
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

lemma sum_lt (g : Fin m → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m => k < i), g k =
      ∑ k : Fin i.val, g (Fin.castLE i.isLt.le k) := by
  symm
  refine Finset.sum_bij (fun k _ => Fin.castLE i.isLt.le k) ?_ ?_ ?_ ?_
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castLE]
    exact k.isLt
  · intro a _ b _ h; exact Fin.castLE_injective _ h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hb
    exact ⟨⟨b.val, hb⟩, Finset.mem_univ _, by ext; simp⟩
  · intro _ _; rfl

lemma sum_ge (g : Fin m → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin m => i ≤ k), g k =
      ∑ k : Fin (m - i.val), g ⟨i.val + k.val, by omega⟩ := by
  symm
  refine Finset.sum_bij (fun k _ => (⟨i.val + k.val, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  · intro a _ b _ h; simp [Fin.ext_iff] at h; exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hb
    exact ⟨⟨b.val - i.val, by omega⟩, Finset.mem_univ _, by ext; simp; omega⟩
  · intro _ _; rfl

section
variable (M : Model m) (f : (Fin m → ℕ) → ℝ) (fL : (Fin i.val → ℕ) → ℝ)
  (fH : (Fin (m - i.val) → ℕ) → ℝ)
  (hf : ∀ x : Fin m → ℕ, x i = 0 → f x = fL (lo i x) + fH (hi i x))
include hf

lemma noOffer_lt (x : Fin m → ℕ) (hx : x i = 0) (k : Fin i.val) :
    noOfferVal M f x (Fin.castLE i.isLt.le k) =
      noOfferVal (lowModel M i) fL (lo i x) k + fH (hi i x) := by
  unfold noOfferVal
  have e : x (Fin.castLE i.isLt.le k) = lo i x k := rfl
  rw [e]
  split_ifs
  · exact hf x hx
  · rw [hf _ (dec_apply_i i x hx _), lo_dec_lt, hi_dec_lt]; simp only [lowModel]; ring

lemma noOffer_ge (x : Fin m → ℕ) (hx : x i = 0) (k : Fin (m - i.val)) :
    noOfferVal M f x ⟨i.val + k.val, by omega⟩ =
      fL (lo i x) + noOfferVal (highModel M i) fH (hi i x) k := by
  unfold noOfferVal
  have e : x ⟨i.val + k.val, by omega⟩ = hi i x k := rfl
  rw [e]
  split_ifs
  · exact hf x hx
  · rw [hf _ (dec_apply_i i x hx _), lo_dec_ge, hi_dec_ge]; simp only [highModel]; ring

lemma reqOp_lt (x : Fin m → ℕ) (hx : x i = 0) (k : Fin i.val) :
    reqOp M f x (Fin.castLE i.isLt.le k) =
      reqOp (lowModel M i) fL (lo i x) k + fH (hi i x) := by
  have hm : (Fin.castLE i.isLt.le k).val + 1 < m := by simp; omega
  unfold reqOp
  rw [dif_pos hm]
  by_cases hk : k.val + 1 < i.val
  · rw [dif_pos hk]
    have es : succIdx (Fin.castLE i.isLt.le k) hm = Fin.castLE i.isLt.le (succIdx k hk) := by
      ext; simp [succIdx]
    have ex : x (succIdx (Fin.castLE i.isLt.le k) hm) = lo i x (succIdx k hk) := by
      rw [es]; rfl
    have hn := noOffer_lt i M f fL fH hf x hx k
    rw [ex]
    split_ifs
    · exact hn
    · unfold offerVal
      rw [hn, es, hf _ (dec_apply_i i x hx _), lo_dec_lt, hi_dec_lt, ← max_add_add_right]
      congr 1; simp only [lowModel]; ring
  · rw [dif_neg hk]
    have es : succIdx (Fin.castLE i.isLt.le k) hm = i := by
      ext; simp [succIdx]; omega
    rw [es, if_pos hx]
    exact noOffer_lt i M f fL fH hf x hx k

lemma reqOp_ge (x : Fin m → ℕ) (hx : x i = 0) (k : Fin (m - i.val)) :
    reqOp M f x ⟨i.val + k.val, by omega⟩ =
      fL (lo i x) + reqOp (highModel M i) fH (hi i x) k := by
  have hn := noOffer_ge i M f fL fH hf x hx k
  unfold reqOp
  by_cases hk : k.val + 1 < m - i.val
  · have hm : (⟨i.val + k.val, by omega⟩ : Fin m).val + 1 < m := by simp; omega
    rw [dif_pos hm, dif_pos hk]
    have es : succIdx (⟨i.val + k.val, by omega⟩ : Fin m) hm =
        ⟨i.val + (succIdx k hk).val, by simp [succIdx]; omega⟩ := by
      ext; simp [succIdx]; omega
    have ex : x (succIdx (⟨i.val + k.val, by omega⟩ : Fin m) hm) = hi i x (succIdx k hk) := by
      rw [es]; rfl
    rw [ex]
    split_ifs
    · exact hn
    · unfold offerVal
      rw [hn, es, hf _ (dec_apply_i i x hx _), lo_dec_ge, hi_dec_ge, ← max_add_add_left]
      congr 1; simp only [highModel]; ring
  · have hm : ¬ (⟨i.val + k.val, by omega⟩ : Fin m).val + 1 < m := by simp; omega
    rw [dif_neg hm, dif_neg hk]
    exact hn

lemma step_split (x : Fin m → ℕ) (hx : x i = 0) :
    step M f x = step (lowModel M i) fL (lo i x) + step (highModel M i) fH (hi i x) := by
  unfold step
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => k < i)]
  have hnot : Finset.univ.filter (fun k : Fin m => ¬ k < i) =
      Finset.univ.filter (fun k : Fin m => i ≤ k) := by
    ext k; simp
  rw [hnot, sum_lt, sum_ge, hf x hx]
  have h1 : ∀ k : Fin i.val, M.lam * M.β (Fin.castLE i.isLt.le k) * reqOp M f x
      (Fin.castLE i.isLt.le k) = M.lam * (lowModel M i).β k *
        reqOp (lowModel M i) fL (lo i x) k + M.lam * M.β (Fin.castLE i.isLt.le k) * fH (hi i x) := by
    intro k; rw [reqOp_lt i M f fL fH hf x hx k]; simp only [lowModel]; ring
  have h2 : ∀ k : Fin (m - i.val), M.lam * M.β ⟨i.val + k.val, by omega⟩ * reqOp M f x
      ⟨i.val + k.val, by omega⟩ = M.lam * (highModel M i).β k *
        reqOp (highModel M i) fH (hi i x) k + M.lam * M.β ⟨i.val + k.val, by omega⟩ * fL (lo i x) := by
    intro k; rw [reqOp_ge i M f fL fH hf x hx k]; simp only [highModel]; ring
  have hL0 : (lowModel M i).β0 = M.β0 + ∑ k : Fin (m - i.val), M.β ⟨i.val + k.val, by omega⟩ := by
    simp only [lowModel]; rw [sum_ge]
  have hH0 : (highModel M i).β0 = M.β0 + ∑ k : Fin i.val, M.β (Fin.castLE i.isLt.le k) := by
    simp only [highModel]; rw [sum_lt]
  have hLl : (lowModel M i).lam = M.lam := rfl
  have hHl : (highModel M i).lam = M.lam := rfl
  simp only [h1, h2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hL0, hH0, hLl, hHl]
  ring

end

lemma valueToGo_split (M : Model m) (n : ℕ) (x : Fin m → ℕ) (hx : x i = 0) :
    valueToGo M n x =
      valueToGo (lowModel M i) n (lo i x) + valueToGo (highModel M i) n (hi i x) := by
  induction n generalizing x with
  | zero => simp [valueToGo]
  | succ n ih =>
    simp only [valueToGo]
    exact step_split i M _ _ _ (fun y hy => ih y hy) x hx

end ProactiveUpgrade.Lemma3Aux

open ProactiveUpgrade in
theorem solution {m : ℕ} (M : Model m) (hM : IsValid M) (T t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T)
    (i : Fin m) (x : Fin m → ℕ) (hx : x i = 0) :
    vhat M T t x =
      lowValue M T i t (fun k => x (Fin.castLE i.isLt.le k)) +
        highValue M T i t (fun k => x ⟨i.val + 1 + k.val, by omega⟩) := by
  unfold lowValue highValue vhat
  rw [Lemma3Aux.valueToGo_split i M _ x hx]
  congr 1
  congr 1
  funext k
  simp only [Lemma3Aux.hi]
  split_ifs with h
  · rw [← hx]; congr 1; ext; simp; omega
  · congr 1; ext; simp; omega
