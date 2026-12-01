-- Prove2me | solution 1 for WiesemannRMDP.SRect.phiImprove_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T19:14:36.594681+00:00
-- url     : https://prove2.me/submissions/c0fe24af-327c-4fe1-a504-041160c65fd8

import Definitions.hex_4e.hex_9b.Def_FoundationsML_ReinforcementLearning_InducedReward
import Definitions.hex_81.hex_15.Def_FoundationsML_ReinforcementLearning_InducedTransition
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_fd.hex_8b.Def_WiesemannRMDP_SRect_Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

namespace WiesemannRMDP.SRect

open FoundationsML.ReinforcementLearning Matrix

/-- §4, proof of Theorem 4.1, p. 26 (Wiesemann, Kuhn & Rustem, *Robust Markov Decision
Processes*, Optimization Online 2610, revision of February 9, 2012): "One can adapt the results
in [12, 18] to show that ϕ is a contraction mapping."

The robust improvement map `ϕ` of (25), `ϕ_s(w) = max_{π∈Π} φ_s(π; w)`, is a contraction of
`ℝ^S` with some modulus `K < 1`.

**Formalization Note.** `ℝ^S` carries Mathlib's sup metric. The paper gives no modulus; only its
existence is asserted. No rectangularity is assumed. -/
theorem _root_.solution {St Act : Type*} [Fintype St] [Fintype Act]
    [Nonempty St] [Nonempty Act] {q L : ℕ} (M : Model St Act q L) (hM : M.Standing) :
    ∃ K : NNReal, K < 1 ∧ ContractingWith K M.phiImprove := by
  classical
  have hprob := hM.2.2.2.1
  have hrew := hM.2.2.2.2.1
  have hd := hM.2.2.2.2.2.1
  obtain ⟨xi0,hxi0⟩ := hM.2.2.1
  letI : Nonempty M.Xi := ⟨⟨xi0,fun j => (hxi0 j).le⟩⟩
  let a0 : Act := Classical.arbitrary Act
  letI : Nonempty {p : St → Act → ℝ // IsPolicy p} :=
    ⟨⟨fun _ a => if a=a0 then 1 else 0,fun s => ⟨fun a => by by_cases ha : a = a0 <;> simp [ha],by simp⟩⟩⟩
  let K : NNReal := ⟨M.lam,hd.1.le⟩
  refine ⟨K,by exact_mod_cast hd.2,⟨by exact_mod_cast hd.2,?_⟩⟩
  apply LipschitzWith.of_dist_le_mul
  intro u v
  let P := {p : St → Act → ℝ // IsPolicy p}
  have hn (p : P) (xi : M.Xi) (s t : St) : 0 ≤ M.Phat p.1 xi.1 s t :=
    Finset.sum_nonneg fun a _ => mul_nonneg ((p.2 s).1 a) ((hprob xi.1 xi.2 s a).1 t)
  have hsum (p : P) (xi : M.Xi) (s : St) : ∑ t, M.Phat p.1 xi.1 s t = 1 := by
    change ∑ t, ∑ a, p.1 s a * M.pXi xi.1 s a t = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,(fun a => (hprob xi.1 xi.2 s a).2),mul_one]
    exact (p.2 s).2
  let R (s : St) := ∑ a, ∑ t, M.r s a t
  have hr (p : P) (xi : M.Xi) (s : St) : 0 ≤ M.rhat p.1 xi.1 s ∧ M.rhat p.1 xi.1 s ≤ R s := by
    change 0 ≤ (∑ a, p.1 s a * ∑ t, M.pXi xi.1 s a t * M.r s a t) ∧
      (∑ a, p.1 s a * ∑ t, M.pXi xi.1 s a t * M.r s a t) ≤ R s
    constructor
    · exact Finset.sum_nonneg (fun a _ => mul_nonneg ((p.2 s).1 a)
        (Finset.sum_nonneg fun t _ => mul_nonneg ((hprob xi.1 xi.2 s a).1 t) (hrew s a t)))
    · apply Finset.sum_le_sum
      intro a ha
      have hpa : p.1 s a ≤ 1 := ((Finset.single_le_sum (f := p.1 s) (fun j _ => (p.2 s).1 j) ha)).trans_eq (p.2 s).2
      have ht : (∑ t, M.pXi xi.1 s a t * M.r s a t) ≤ ∑ t, M.r s a t := by
        apply Finset.sum_le_sum
        intro t ht
        have hpt : M.pXi xi.1 s a t ≤ 1 :=
          (Finset.single_le_sum (f := M.pXi xi.1 s a) (fun j _ => (hprob xi.1 xi.2 s a).1 j) ht).trans_eq
            (hprob xi.1 xi.2 s a).2
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hpt (hrew s a t)
      simpa only [one_mul] using mul_le_mul hpa ht
        (Finset.sum_nonneg fun t _ => mul_nonneg ((hprob xi.1 xi.2 s a).1 t) (hrew s a t)) zero_le_one
  let F (w : St → ℝ) (s : St) (p : P) (xi : M.Xi) :=
    M.rhat p.1 xi.1 s + M.lam * ∑ t, M.Phat p.1 xi.1 s t * w t
  have hshift (x y : St → ℝ) (c : ℝ) (h : ∀ t, x t ≤ y t + c)
      (s : St) (p : P) (xi : M.Xi) : F x s p xi ≤ F y s p xi + M.lam*c := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
      mul_le_mul_of_nonneg_left (h t) (hn p xi s t))
    simp_rw [mul_add] at hh
    rw [Finset.sum_add_distrib,← Finset.sum_mul,hsum,one_mul] at hh
    dsimp [F]
    linarith only [mul_le_mul_of_nonneg_left hh hd.1.le]
  have hzero (s : St) (p : P) (xi : M.Xi) : F 0 s p xi = M.rhat p.1 xi.1 s := by
    simp [F]
  have hb (w : St → ℝ) (s : St) (p : P) (xi : M.Xi) :
      -M.lam*dist w 0 ≤ F w s p xi ∧ F w s p xi ≤ R s + M.lam*dist w 0 := by
    have hp (t : St) : |w t| ≤ dist w 0 := by
      simpa [Real.dist_eq] using dist_le_pi_dist w (0 : St → ℝ) t
    have h1 := hshift w 0 (dist w 0) (by intro t; simpa using (le_abs_self (w t)).trans (hp t)) s p xi
    have h2 := hshift 0 w (dist w 0) (by
      intro t
      have hh := (neg_abs_le (w t))
      change 0 ≤ w t + dist w 0
      linarith only [hh,hp t]) s p xi
    rw [hzero] at h1 h2
    exact ⟨by linarith only [h2,(hr p xi s).1], by linarith only [h1,(hr p xi s).2]⟩
  have hbelow (w : St → ℝ) (s : St) (p : P) : BddBelow (Set.range (F w s p)) :=
    ⟨-M.lam*dist w 0,by
      rintro y ⟨xi,he⟩
      rw [← he]
      exact (hb w s p xi).1⟩
  have habove (w : St → ℝ) (s : St) : BddAbove (Set.range (fun p : P => M.phiEval p.1 w s)) :=
    ⟨R s+M.lam*dist w 0,by
      rintro _ ⟨p,rfl⟩
      change (⨅ xi : M.Xi, F w s p xi) ≤ _
      exact (ciInf_le (hbelow w s p) ⟨xi0,fun j => (hxi0 j).le⟩).trans
        (hb w s p ⟨xi0,fun j => (hxi0 j).le⟩).2⟩
  have hm (x y : St → ℝ) (c : ℝ) (h : ∀ t, x t ≤ y t + c) (s : St) :
      M.phiImprove x s ≤ M.phiImprove y s + M.lam*c := by
    apply ciSup_le
    intro p
    have hp : M.phiEval p.1 x s - M.lam*c ≤ M.phiEval p.1 y s := by
      change (⨅ xi : M.Xi, F x s p xi) - M.lam*c ≤ ⨅ xi : M.Xi, F y s p xi
      apply le_ciInf
      intro xi
      exact sub_le_iff_le_add.mpr ((ciInf_le (hbelow x s p) xi).trans (hshift x y c h s p xi))
    exact (sub_le_iff_le_add.mp hp).trans
      (add_le_add_left (le_ciSup (habove y s) p) _)
  have hc : 0 ≤ M.lam*dist u v := mul_nonneg hd.1.le dist_nonneg
  change dist (M.phiImprove u) (M.phiImprove v) ≤ M.lam * dist u v
  apply (dist_pi_le_iff hc).mpr
  intro s
  rw [Real.dist_eq,abs_le]
  have hmove (x y : St → ℝ) (t : St) : x t ≤ y t + dist x y := by
    have hh := (le_abs_self (x t-y t)).trans (by simpa only [Real.dist_eq] using dist_le_pi_dist x y t)
    linarith
  have h1 := hm u v (dist u v) (hmove u v) s
  have h2 := hm v u (dist v u) (hmove v u) s
  rw [dist_comm v u] at h2
  constructor <;> linarith


end WiesemannRMDP.SRect
