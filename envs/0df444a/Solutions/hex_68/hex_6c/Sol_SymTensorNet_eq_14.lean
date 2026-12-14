-- Prove2me | solution 1 for SymTensorNet.eq_14
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:02:25.728409+00:00
-- url     : https://prove2.me/submissions/66506d60-9ae9-46fc-ba60-0ee2b4c8d6f6

import Mathlib
import Definitions.hex_ae.hex_50.Def_SymTensorNet_FewLegs

open SymTensorNet

universe u v w

open Matrix

namespace P2M_686c1e62

open SymTensorNet Matrix

lemma inner_expand {M N O Q Q' : Type*} [Fintype M] [Fintype N] [Fintype O] [Fintype Q]
    [Fintype Q'] (A : Matrix (M × N) Q ℂ) (A' : Matrix (M × N) Q' ℂ) (B : Q → O → ℂ)
    (B' : Q' → O → ℂ) :
    ∑ m, ∑ n, ∑ o, star (∑ q', A' (m, n) q' * B' q' o) * (∑ q, A (m, n) q * B q o) =
      ∑ q', ∑ q, (A'ᴴ * A) q' q * ∑ o, star (B' q' o) * B q o := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset Q')) (t := (Finset.univ : Finset Q)),
    Finset.sum_comm (s := (Finset.univ : Finset M)) (t := (Finset.univ : Finset Q)),
    Finset.sum_comm (s := (Finset.univ : Finset M)) (t := (Finset.univ : Finset Q')),
    Finset.sum_comm (s := (Finset.univ : Finset N)) (t := (Finset.univ : Finset Q)),
    Finset.sum_comm (s := (Finset.univ : Finset N)) (t := (Finset.univ : Finset Q')),
    Finset.sum_comm (s := (Finset.univ : Finset O)) (t := (Finset.univ : Finset Q)),
    Finset.sum_comm (s := (Finset.univ : Finset O)) (t := (Finset.univ : Finset Q')),
    Finset.sum_comm (s := (Finset.univ : Finset O)) (t := (Finset.univ : Finset M)),
    Finset.sum_comm (s := (Finset.univ : Finset O)) (t := (Finset.univ : Finset N))]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

lemma Q11_ortho {G : Type u} [Group G] (F : FusionData.{u, v} G) {a b c d : F.Charge}
    (e e' : Lab11 F a b c d) (p : Fin (F.dim d)) :
    ∑ m, ∑ n, ∑ o, star (Q11 F e' m n o p) * Q11 F e m n o p = if e' = e then 1 else 0 := by
  obtain ⟨⟨κ1, κ2⟩, h⟩ := e
  obtain ⟨⟨κ1', κ2'⟩, h'⟩ := e'
  simp only [Q11]
  rw [inner_expand]
  by_cases hk1 : κ1' = κ1
  · subst hk1
    rw [F.iso_isometry]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    have hm : ∀ (x' : Fin (F.dim (F.out κ2'))) (x : Fin (F.dim (F.out κ2))),
        ((F.iso κ2')ᴴ * F.iso κ2) x' x =
          ∑ q, ∑ o, star (F.iso κ2' (q, o) x') * F.iso κ2 (q, o) x := by
      intro x' x
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    rw [← hm]
    by_cases hk2 : κ2' = κ2
    · subst hk2
      rw [F.iso_isometry, Matrix.one_apply_eq, if_pos rfl]
    · rw [F.iso_orthogonal _ _ hk2, Matrix.zero_apply, if_neg]
      intro heq
      simp only [Subtype.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at heq
      exact hk2 heq
  · rw [F.iso_orthogonal _ _ hk1]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
    rw [if_neg]
    intro heq
    simp only [Subtype.mk.injEq, Sigma.mk.injEq] at heq
    exact hk1 heq.1

lemma coeff_eq {G : Type u} [Group G] (F : FusionData.{u, v} G) {a b c d : F.Charge}
    (p : Fin (F.dim d)) (x z : Lab11 F a b c d → ℂ)
    (h : ∀ m n o, ∑ e, x e * Q11 F e m n o p = ∑ e, z e * Q11 F e m n o p) : x = z := by
  have key : ∀ (y : Lab11 F a b c d → ℂ) (e' : Lab11 F a b c d),
      ∑ m, ∑ n, ∑ o, star (Q11 F e' m n o p) * ∑ e, y e * Q11 F e m n o p = y e' := by
    intro y e'
    have h1 : ∀ e, ∑ m, ∑ n, ∑ o, star (Q11 F e' m n o p) * (y e * Q11 F e m n o p) =
        y e * (if e' = e then 1 else 0) := by
      intro e
      rw [← Q11_ortho F e e' p]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    simp only [Finset.mul_sum]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin (F.dim a))))
        (t := (Finset.univ : Finset (Lab11 F a b c d))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin (F.dim b))))
        (t := (Finset.univ : Finset (Lab11 F a b c d))),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin (F.dim c))))
        (t := (Finset.univ : Finset (Lab11 F a b c d)))]
    simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  funext e'
  rw [← key x e', ← key z e']
  simp only [h]

lemma core {G : Type u} [Group G] (F : FusionData.{u, v} G) {a b c d : F.Charge}
    (M : Matrix (Lab11 F a b c d) (Lab12 F a b c d) ℂ) (hM : Mᴴ * M = 1)
    (hQ : ∀ (f : Lab12 F a b c d) (m : Fin (F.dim a)) (n : Fin (F.dim b)) (o : Fin (F.dim c))
      (p : Fin (F.dim d)), Q12 F f m n o p = ∑ e : Lab11 F a b c d, M e f * Q11 F e m n o p)
    (x : Lab11 F a b c d → ℂ) (y : Lab12 F a b c d → ℂ)
    (h : ∀ (m : Fin (F.dim a)) (n : Fin (F.dim b)) (o : Fin (F.dim c)) (p : Fin (F.dim d)),
      ∑ e, x e * Q11 F e m n o p = ∑ f, y f * Q12 F f m n o p) :
    ∀ f, y f = ∑ e, star (M e f) * x e := by
  have hpos : 0 < F.dim d := (F.irrep d).1
  have hx : x = M *ᵥ y := by
    apply coeff_eq F ⟨0, hpos⟩
    intro m n o
    rw [h m n o ⟨0, hpos⟩]
    simp only [hQ, Finset.mul_sum, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have hy : y = Mᴴ *ᵥ x := by rw [hx, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
  intro f
  rw [hy]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

end P2M_686c1e62

theorem solution {G : Type u} [Group G] (F : FusionData.{u, v} G) (Fm : (a b c d : F.Charge) → Matrix (Lab11 F a b c d) (Lab12 F a b c d) ℂ) (hFm : ∀ a b c d : F.Charge, Fm a b c d * (Fm a b c d)ᴴ = 1 ∧ (Fm a b c d)ᴴ * Fm a b c d = 1 ∧ ∀ (f : Lab12 F a b c d) (m : Fin (F.dim a)) (n : Fin (F.dim b)) (o : Fin (F.dim c)) (p : Fin (F.dim d)), Q12 F f m n o p = ∑ e : Lab11 F a b c d, Fm a b c d e f * Q11 F e m n o p) {Deg : Fin 4 → Type w} [∀ s, Fintype (Deg s)] [∀ s, DecidableEq (Deg s)] (chg : (s : Fin 4) → Deg s → F.Charge) (P : (α : (s : Fin 4) → Deg s) → Lab11 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) (chg 3 (α 3)) → ℂ) (P' : (α : (s : Fin 4) → Deg s) → Lab12 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) (chg 3 (α 3)) → ℂ) (hT : synth11 F chg P = synth12 F chg P') : ∀ (α : (s : Fin 4) → Deg s) (f : Lab12 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) (chg 3 (α 3))), P' α f = ∑ e : Lab11 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) (chg 3 (α 3)), star (Fm (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) (chg 3 (α 3)) e f) * P α e := by
  intro α f
  obtain ⟨_, hM, hQ⟩ := hFm (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) (chg 3 (α 3))
  have hw : ∀ w : (s : Fin 4) → Fin (F.dim (chg s (α s))),
      ∑ e, P α e * Q11 F e (w 0) (w 1) (w 2) (w 3) =
        ∑ f, P' α f * Q12 F f (w 0) (w 1) (w 2) (w 3) := by
    intro w
    exact congrFun hT (fun s => ⟨α s, w s⟩)
  refine P2M_686c1e62.core F _ hM hQ (P α) (P' α) ?_ f
  intro m n o p
  let w : (s : Fin 4) → Fin (F.dim (chg s (α s))) := fun s =>
    Fin.cases m (fun i => Fin.cases n (fun j => Fin.cases o (fun k => Fin.cases p
      (fun l => l.elim0) k) j) i) s
  have h0 : w 0 = m := rfl
  have h1 : w 1 = n := rfl
  have h2 : w 2 = o := rfl
  have h3 : w 3 = p := rfl
  have key := hw w
  rw [h0, h1, h2, h3] at key
  exact key

