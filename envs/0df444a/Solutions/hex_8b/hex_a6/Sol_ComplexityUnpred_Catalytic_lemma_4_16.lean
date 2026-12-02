-- Prove2me | solution 1 for ComplexityUnpred.Catalytic.lemma_4_16
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:28:08.132835+00:00
-- url     : https://prove2.me/submissions/fb881e08-1ac3-4f30-b7e6-8f07228bfc5e

import Mathlib
import Definitions.hex_22.hex_ff.Def_ComplexityUnpred_Catalytic_LossyCoding

section
namespace ComplexityUnpred.Catalytic.Dev.O415

open InPlaceMachine

variable {n ℓ : ℕ}


lemma prefix_snoc (s : Fin (n - 1) → Bool) (b : Bool) : prefixBits (snocBit s b) = s := by
  funext i
  simp [prefixBits, snocBit, i.isLt]

lemma final_tape (C : (Fin n → Bool) → Fin (n - 1) → Bool)
    (D : (Fin (n - 1) → Bool) → Fin n → Bool) (M : InPlaceMachine n ℓ) (hM : M.ComputesDext D)
    (x : Fin n → Bool) (hx : x ∈ NonSol C D) (b : Bool) :
    (M.run (M.time (snocBit (C x) b)) (snocBit (C x) b, M.start)).1 = x := by
  rw [(hM _).2]
  unfold Dext
  rw [prefix_snoc]
  simpa [NonSol] using hx

end ComplexityUnpred.Catalytic.Dev.O415

namespace ComplexityUnpred.Catalytic
open Classical

end ComplexityUnpred.Catalytic
end

section
namespace ComplexityUnpred.Catalytic.Dev.L416
open Classical

variable {n ℓ : ℕ}

lemma countP_bind' {α β : Type} (s : Multiset α) (f : α → Multiset β) (p : β → Prop) [DecidablePred p] :
    (s.bind f).countP p = (s.map (fun a => (f a).countP p)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.countP_add, ih]

lemma deg_formula (C : (Fin n → Bool) → Fin (n - 1) → Bool)
    (D : (Fin (n - 1) → Bool) → Fin n → Bool) (M : InPlaceMachine n ℓ)
    (p : ((Fin n → Bool) × (Fin n → Bool) × (Fin (ℓ + 1) → Bool)) → Prop) [DecidablePred p] :
    (lossyGraph C D M).E.countP p =
      ∑ z ∈ NonSol C D ×ˢ (Finset.univ : Finset Bool), ∑ t ∈ Finset.range (M.time (snocBit (C z.1) z.2)),
        if p ((M.run t (snocBit (C z.1) z.2, M.start)).1,
              (M.run (t + 1) (snocBit (C z.1) z.2, M.start)).1,
              snocLabel (M.run t (snocBit (C z.1) z.2, M.start)).2 z.2) then 1 else 0 := by
  unfold lossyGraph
  simp only []
  rw [countP_bind']
  simp only [countP_bind', Multiset.countP_map]
  simp only [← Finset.sum_eq_multiset_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_boole]
  rfl


lemma snoc_inj (hn : 1 ≤ n) (C : (Fin n → Bool) → Fin (n - 1) → Bool)
    (D : (Fin (n - 1) → Bool) → Fin n → Bool) (v : Fin n → Bool)
    (z z' : (Fin n → Bool) × Bool) (hz : z.1 ∈ NonSol C D) (hz' : z'.1 ∈ NonSol C D)
    (h : snocBit (C z.1) z.2 = v) (h' : snocBit (C z'.1) z'.2 = v) : z = z' := by
  have hb : z.2 = z'.2 := by
    have e1 := congrFun h ⟨n - 1, by omega⟩
    have e2 := congrFun h' ⟨n - 1, by omega⟩
    simp [snocBit] at e1 e2
    rw [e1, e2]
  have hc : C z.1 = C z'.1 := by
    have e1 := Dev.O415.prefix_snoc (C z.1) z.2
    have e2 := Dev.O415.prefix_snoc (C z'.1) z'.2
    rw [h] at e1; rw [h'] at e2
    rw [← e1, ← e2]
  have hx : z.1 = z'.1 := by
    have a1 : D (C z.1) = z.1 := by simpa [NonSol] using hz
    have a2 : D (C z'.1) = z'.1 := by simpa [NonSol] using hz'
    rw [← a1, ← a2, hc]
  exact Prod.ext hx hb

end ComplexityUnpred.Catalytic.Dev.L416

namespace ComplexityUnpred.Catalytic
open Classical

theorem chk_lemma_4_16 {n ℓ : ℕ} (C : (Fin n → Bool) → Fin (n - 1) → Bool)
    (D : (Fin (n - 1) → Bool) → Fin n → Bool) (M : InPlaceMachine n ℓ)
    (hM : M.ComputesDext D) (v : Fin n → Bool)
    (hv : (lossyGraph C D M).inDeg v ≤ (lossyGraph C D M).outDeg v) :
    D (C v) ≠ v := by
  intro hDv
  have hn : 1 ≤ n := by
    have := (M.inputHead M.start).isLt
    omega
  have hvS : v ∈ NonSol C D := by simpa [NonSol] using hDv
  have key : ((lossyGraph C D M).inDeg v : ℤ) - (lossyGraph C D M).outDeg v =
      ∑ z ∈ NonSol C D ×ˢ (Finset.univ : Finset Bool),
        ((if z.1 = v then 1 else 0) - (if snocBit (C z.1) z.2 = v then 1 else 0) : ℤ) := by
    unfold HypercubeDigraph.inDeg HypercubeDigraph.outDeg
    rw [Dev.L416.deg_formula C D M (fun e => e.2.1 = v), Dev.L416.deg_formula C D M (fun e => e.1 = v)]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [← Finset.sum_sub_distrib]
    have := Finset.sum_range_sub (fun t => if (M.run t (snocBit (C z.1) z.2, M.start)).1 = v then (1 : ℤ) else 0)
      (M.time (snocBit (C z.1) z.2))
    rw [this]
    have hz1 := (Finset.mem_product.mp hz).1
    rw [Dev.O415.final_tape C D M hM z.1 hz1 z.2]
    simp [InPlaceMachine.run]
    congr
  have hA : ∑ z ∈ NonSol C D ×ˢ (Finset.univ : Finset Bool), (if z.1 = v then (1 : ℤ) else 0) = 2 := by
    rw [Finset.sum_product]
    have h2 : ∀ x : Fin n → Bool, ∑ _b ∈ (Finset.univ : Finset Bool), (if x = v then (1 : ℤ) else 0)
        = if x = v then 2 else 0 := by
      intro x; split_ifs <;> simp
    simp_rw [h2]
    rw [Finset.sum_ite_eq' (NonSol C D) v]
    simp [hvS]
  have hB : ∑ z ∈ NonSol C D ×ˢ (Finset.univ : Finset Bool), (if snocBit (C z.1) z.2 = v then (1 : ℤ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    have : ((NonSol C D ×ˢ (Finset.univ : Finset Bool)).filter (fun z => snocBit (C z.1) z.2 = v)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro z hz z' hz'
      rw [Finset.mem_filter, Finset.mem_product] at hz hz'
      exact Dev.L416.snoc_inj hn C D v z z' hz.1.1 hz'.1.1 hz.2 hz'.2
    exact_mod_cast this
  rw [Finset.sum_sub_distrib] at key
  have : ((lossyGraph C D M).inDeg v : ℤ) ≤ (lossyGraph C D M).outDeg v := by exact_mod_cast hv
  linarith

end ComplexityUnpred.Catalytic
end

theorem solution : type_of% @ComplexityUnpred.Catalytic.chk_lemma_4_16 := @ComplexityUnpred.Catalytic.chk_lemma_4_16
