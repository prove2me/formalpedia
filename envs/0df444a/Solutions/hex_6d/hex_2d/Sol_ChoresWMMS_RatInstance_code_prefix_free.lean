-- Prove2me | solution 1 for ChoresWMMS.RatInstance.code_prefix_free
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:28:39.207355+00:00
-- url     : https://prove2.me/submissions/f5d9f4e3-ef59-4c1e-b717-899588e83491

import Theorems.hex_0f.hex_44.Thm_ChoresWMMS_enc_prefix_free

open ChoresWMMS ChoresWMMS.RatInstance

namespace CPF

theorem flat_inj {X : Type} (c : X → List Bool)
    (hc : ∀ x y : X, ∀ s t : List Bool, c x ++ s = c y ++ t → x = y ∧ s = t) :
    ∀ (k : ℕ) (f g : Fin k → X) (s t : List Bool),
      (List.finRange k).flatMap (fun i => c (f i)) ++ s =
        (List.finRange k).flatMap (fun i => c (g i)) ++ t → f = g ∧ s = t := by
  intro k
  induction k with
  | zero => intro f g s t h; simp at h; exact ⟨funext fun i => i.elim0, h⟩
  | succ k ih =>
    intro f g s t h
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.append_assoc] at h
    obtain ⟨h0, h⟩ := hc _ _ _ _ h
    obtain ⟨hfg, hst⟩ := ih (fun i => f i.succ) (fun i => g i.succ) s t (by
      simpa [Function.comp_def] using h)
    refine ⟨funext fun i => ?_, hst⟩
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun hfg j

end CPF

open CPF

theorem solution (I J : RatInstance) (s t : List Bool) (h : I.code ++ s = J.code ++ t) :
    I = J ∧ s = t := by
  obtain ⟨hnat, hrat⟩ := enc_prefix_free
  obtain ⟨n, m, w, v⟩ := I
  obtain ⟨n', m', w', v'⟩ := J
  unfold code at h
  simp only [List.append_assoc] at h
  obtain ⟨hn, h⟩ := hnat _ _ _ _ h
  obtain ⟨hm, h⟩ := hnat _ _ _ _ h
  have hn' : n = n' := by omega
  subst hn' hm
  have hrow : ∀ x y : Fin m → ℚ, ∀ s t : List Bool,
      (List.finRange m).flatMap (fun e => encRat (x e)) ++ s =
        (List.finRange m).flatMap (fun e => encRat (y e)) ++ t → x = y ∧ s = t :=
    fun x y s t h => flat_inj encRat hrat m x y s t h
  obtain ⟨hw, h⟩ := flat_inj encRat hrat (n + 1) w w' _ _ h
  obtain ⟨hv, hst⟩ := flat_inj (fun x : Fin m → ℚ => (List.finRange m).flatMap
    (fun e => encRat (x e))) hrow (n + 1) v v' s t h
  subst hw hv
  exact ⟨rfl, hst⟩
