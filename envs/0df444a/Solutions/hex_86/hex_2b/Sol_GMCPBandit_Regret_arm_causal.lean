-- Prove2me | solution 1 for GMCPBandit.Regret.arm_causal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:36:57.953164+00:00
-- url     : https://prove2.me/submissions/07abc123-c802-4d44-9bc9-4ae8cc673da3

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma ca_estOn_congr {d : ℕ} (sel : WLSelector d) (lam a : ℝ) (S : Finset ℕ)
    (x x' : ℕ → Fin d → ℝ) (y y' : ℕ → ℝ) (h : ∀ s ∈ S, x s = x' s ∧ y s = y' s) :
    estOn sel lam a S x y = estOn sel lam a S x' y' := by
  unfold estOn
  split_ifs with hS
  · rfl
  · have : (fun i => (x (S.orderEmbOfFin rfl i), y (S.orderEmbOfFin rfl i))) =
        (fun i => (x' (S.orderEmbOfFin rfl i), y' (S.orderEmbOfFin rfl i))) := by
      funext i
      have hm := S.orderEmbOfFin_mem rfl i
      rw [(h _ hm).1, (h _ hm).2]
    rw [this]

private lemma ca_randomSet_congr {K : ℕ} (t0 : ℝ) (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (k : Fin K) (t : ℕ)
    (h : ∀ s, 1 ≤ s → s ≤ t → v s = v' s ∧ u s = u' s) :
    randomSet t0 v u k t = randomSet t0 v' u' k t := by
  classical
  unfold randomSet explore
  refine Finset.filter_congr fun s hs => ?_
  have := h s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
  rw [this.1, this.2]

private lemma ca_wholeSet_congr {K : ℕ} (p p' : ℕ → Fin K) (k : Fin K) (t : ℕ)
    (h : ∀ s, 1 ≤ s → s ≤ t → p s = p' s) : wholeSet p k t = wholeSet p' k t := by
  classical
  unfold wholeSet
  refine Finset.filter_congr fun s hs => ?_
  rw [h s (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2]

private lemma ca_randomSet_le {K : ℕ} (t0 : ℝ) (v : ℕ → ℝ) (u : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    ∀ s ∈ randomSet t0 v u k t, s ≤ t := by
  classical
  intro s hs; unfold randomSet at hs; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2

private lemma ca_wholeSet_le {K : ℕ} (p : ℕ → Fin K) (k : Fin K) (t : ℕ) :
    ∀ s ∈ wholeSet p k t, s ≤ t := by
  classical
  intro s hs; unfold wholeSet at hs; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2

private lemma ca_banditStep_congr {d K : ℕ} (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (t : ℕ) (x x' : ℕ → Fin d → ℝ) (y y' : ℕ → ℝ)
    (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (p p' : ℕ → Fin K)
    (hx : ∀ s, s ≤ t → x s = x' s) (hy : ∀ s, s + 1 ≤ t → y s = y' s)
    (hv : ∀ s, s ≤ t → v s = v' s) (hu : ∀ s, s ≤ t → u s = u' s)
    (hp : ∀ s, s + 1 ≤ t → p s = p' s) :
    banditStep ν g sel tb θ t x y v u p = banditStep ν g sel tb θ t x' y' v' u' p' := by
  have hR : ∀ k, randomSet θ.t0 v u k (t - 1) = randomSet θ.t0 v' u' k (t - 1) := fun k =>
    ca_randomSet_congr _ _ _ _ _ k _ (fun s _ hs => ⟨hv s (by omega), hu s (by omega)⟩)
  have hW : ∀ k, wholeSet p k (t - 1) = wholeSet p' k (t - 1) := fun k =>
    ca_wholeSet_congr _ _ k _ (fun s h1 hs => hp s (by omega))
  have hβr : ∀ k, estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 v u k (t - 1)) x y =
      estOn sel (lam1 θ.lam10 d (t - 1)) θ.a (randomSet θ.t0 v' u' k (t - 1)) x' y' := by
    intro k
    rw [hR k]
    refine ca_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have h1 := ca_randomSet_le _ _ _ _ _ s hs
    have h2 : 1 ≤ s := by
      classical
      unfold randomSet at hs; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
    exact ⟨hx s (by omega), hy s (by omega)⟩
  have hβw : ∀ k, estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet p k (t - 1)) x y =
      estOn sel (lam2 θ.lam20 d (t - 1)) θ.a (wholeSet p' k (t - 1)) x' y' := by
    intro k
    rw [hW k]
    refine ca_estOn_congr _ _ _ _ _ _ _ _ (fun s hs => ?_)
    have h1 := ca_wholeSet_le _ _ _ s hs
    have h2 : 1 ≤ s := by
      classical
      unfold wholeSet at hs; exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
    exact ⟨hx s (by omega), hy s (by omega)⟩
  unfold banditStep explore
  simp only [hβr, hβw, hv t le_rfl, hu t le_rfl, hx t le_rfl]

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d K : ℕ} [NeZero K] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (θ : AlgParams) (x x' : ℕ → Fin d → ℝ) (r r' : ℕ → Fin K → ℝ)
    (v v' : ℕ → ℝ) (u u' : ℕ → Fin K) (t : ℕ)
    (hx : ∀ s, s ≤ t → x s = x' s) (hr : ∀ s, s + 1 ≤ t → r s = r' s)
    (hv : ∀ s, s ≤ t → v s = v' s) (hu : ∀ s, s ≤ t → u s = u' s) :
    armHistory ν g sel tb θ x r v u t = armHistory ν g sel tb θ x' r' v' u' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (fun s hs => hx s (by omega)) (fun s hs => hr s (by omega))
      (fun s hs => hv s (by omega)) (fun s hs => hu s (by omega))
    rw [armHistory.eq_2, armHistory.eq_2, ih']
    congr 1
    refine ca_banditStep_congr ν g sel tb θ (t + 1) x x' _ _ v v' u u' _ _ hx ?_ hv hu
      (fun _ _ => rfl)
    intro s hs
    rw [hr s hs]

