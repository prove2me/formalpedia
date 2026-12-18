-- Prove2me | solution 1 for EFXMultigraph.lemma_G_9_v3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:35:00.849031+00:00
-- url     : https://prove2.me/submissions/1676a792-1918-4940-b5b5-b7b1b11a3928

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_75.hex_33.Thm_EFXMultigraph_lemma_G_6_poly_v3
import Theorems.hex_f8.hex_15.Thm_EFXMultigraph_lemma_G_8_v3

set_option autoImplicit false

open Classical

namespace EFXMultigraph.PkgG9v3

open EFXMultigraph

variable {n m : ℕ}

noncomputable def AsetG (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ X j ∩ Γ.Eij i j = ∅).biUnion
      (fun j => a i j) ∪
    (Finset.univ.filter fun j =>
        j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ (X j ∩ Γ.Eij i j).Nonempty).biUnion
      (fun j => Γ.Eij i j \ X j)

lemma AsetG_eq {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i : Fin n) :
    AsetG I.graph U.a X i = Aset U X i := rfl

noncomputable def LF2 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (Y : Alloc n m) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).flatMap fun p => (List.finRange n).flatMap fun q =>
    [(q, Y q), (q, AsetG Γ a Y q ∪ b p q), (p, Y p), (p, a p q)]

lemma LF2_length (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (Y : Alloc n m) :
    (LF2 Γ a b Y).length = n * (n * 4) := by
  simp [LF2, List.length_flatMap, List.sum_replicate]

lemma mem_LF2 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (Y : Alloc n m)
    (p q : Fin n) (x : Fin n × Finset (Fin m))
    (hx : x ∈ [(q, Y q), (q, AsetG Γ a Y q ∪ b p q), (p, Y p), (p, a p q)]) :
    x ∈ LF2 Γ a b Y :=
  List.mem_flatMap.mpr ⟨p, List.mem_finRange _, List.mem_flatMap.mpr ⟨q, List.mem_finRange _, hx⟩⟩

def violW (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (Y : Alloc n m)
    (w : Fin n → Finset (Fin m) → ℝ) (p q : Fin n) : Prop :=
  p ≠ q ∧ w p (Y p) < w p (a p q) ∧ w q (Y q) < w q (AsetG Γ a Y q ∪ b p q)

noncomputable def updG (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (Y : Alloc n m) (p q : Fin n) : Alloc n m :=
  Function.update (Function.update Y q (AsetG Γ a Y q ∪ b p q)) p ((Y p \ b p q) ∪ a p q)

lemma updG_eq {I : MultigraphInstance n m} (U : UnitBundles I) (Y : Alloc n m) (p q : Fin n) :
    updG I.graph U.a U.b Y p q = updateF2 U Y p q := rfl

noncomputable def stepF2 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (Y : Alloc n m) : OracleProg n m (Option (Alloc n m)) :=
  OracleProg.bind (OracleProg.ask (LF2 Γ a b Y)) fun w => OracleProg.ret (
    if h : ∃ p q, violW Γ a b Y w p q ∧ ∀ q', violW Γ a b Y w p q' → w p (a p q') ≤ w p (a p q)
    then some (updG Γ a b Y h.choose h.choose_spec.choose) else none)

noncomputable def progF2 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) : OracleProg n m (Alloc n m) :=
  OracleProg.bind (verifyEFX X) fun ok =>
    if ok then OracleProg.ret X else OracleProg.loop (stepF2 Γ a b) (n + 1) X

lemma violW_iff {I : MultigraphInstance n m} (U : UnitBundles I) (Y : Alloc n m) (p q : Fin n) :
    violW I.graph U.a U.b Y (OracleProg.restrictTo (LF2 I.graph U.a U.b Y) I.v) p q ↔
      Resents U Y p q ∧ I.v q (Y q) < I.v q (Aset U Y q ∪ U.b p q) := by
  have e : ∀ x ∈ [(q, Y q), (q, AsetG I.graph U.a Y q ∪ U.b p q), (p, Y p), (p, U.a p q)],
      OracleProg.restrictTo (LF2 I.graph U.a U.b Y) I.v x.1 x.2 = I.v x.1 x.2 :=
    fun x hx => OracleProg.restrictTo_of_mem (mem_LF2 _ _ _ Y p q x hx)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  simp only [violW, Resents, e1, e2, e3, e4, and_assoc]
  exact Iff.rfl

lemma wa_eq {I : MultigraphInstance n m} (U : UnitBundles I) (Y : Alloc n m) (p q : Fin n) :
    OracleProg.restrictTo (LF2 I.graph U.a U.b Y) I.v p (U.a p q) = I.v p (U.a p q) :=
  OracleProg.restrictTo_of_mem (mem_LF2 _ _ _ Y p q _ (by simp))

lemma eval_stepF2 {I : MultigraphInstance n m} (U : UnitBundles I) (Y : Alloc n m) :
    (stepF2 I.graph U.a U.b Y).eval I.v =
      (if h : ∃ p q, violW I.graph U.a U.b Y (OracleProg.restrictTo (LF2 I.graph U.a U.b Y) I.v) p q ∧
          ∀ q', violW I.graph U.a U.b Y (OracleProg.restrictTo (LF2 I.graph U.a U.b Y) I.v) p q' →
            OracleProg.restrictTo (LF2 I.graph U.a U.b Y) I.v p (U.a p q') ≤
              OracleProg.restrictTo (LF2 I.graph U.a U.b Y) I.v p (U.a p q)
        then some (updG I.graph U.a U.b Y h.choose h.choose_spec.choose) else none) := by
  simp only [stepF2, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret]

lemma queries_stepF2 {I : MultigraphInstance n m} (U : UnitBundles I) (Y : Alloc n m) :
    (stepF2 I.graph U.a U.b Y).queries I.v = n * (n * 4) := by
  simp [stepF2, LF2_length]

theorem F2loop : PolyTimeFrom
    (fun n m I U X => IsCompleteEFX I.v X ∨ ∃ k u v : Fin n, [k, u, v].Nodup ∧
        FP1 U X ∧ (∀ p, p ≠ u → Possesses I.graph X k p (U.a k p) → U.a k p = U.b p k) ∧ FP4 U X u v ∧ FP5 U X k u v ∧ FP6 U X k ∧ FP7 U X k ∧
        (∀ r j i : Fin n, Resents U X k r → WeakMostResents U X j i → j ≠ k →
          (j = v ∨ ∃ w, Resents U X j w) → I.v r (U.a j r ∪ Dset U X r) ≤ I.v r (X r)))
    (fun n m I U X Y => IsCompleteEFX I.v Y ∨ ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP9 U Y ∧
        FP1 U Y ∧ (∀ p, p ≠ u → Possesses I.graph Y k p (U.a k p) → U.a k p = U.b p k) ∧ FP4 U Y u v ∧ FP5 U Y k u v ∧ FP6 U Y k ∧ FP7 U Y k ∧
        (∀ r j i : Fin n, Resents U Y k r → WeakMostResents U Y j i → j ≠ k →
          (j = v ∨ ∃ w, Resents U Y j w) → I.v r (U.a j r ∪ Dset U Y r) ≤ I.v r (Y r))) := by
  refine ⟨fun n m Γ a b X => progF2 Γ a b X, 8 * (Polynomial.X + 1) ^ 3, ?_⟩
  intro n m I U X hI hP
  have hpoly : Polynomial.eval (n + m) (8 * (Polynomial.X + 1) ^ 3 : Polynomial ℕ) =
      8 * (n + m + 1) ^ 3 := by simp
  rw [hpoly]
  have hN : n + n * (n * m) + (n + 1) * (n * (n * 4)) ≤ 8 * (n + m + 1) ^ 3 := by
    have h1 : n ≤ n + m + 1 := by omega
    have h2 : m ≤ n + m + 1 := by omega
    set N := n + m + 1
    have : n * (n * m) ≤ N * (N * N) := Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h2)
    have : (n + 1) * (n * (n * 4)) ≤ N * (N * (N * 4)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul h1 (Nat.mul_le_mul h1 le_rfl))
    have : n ≤ N * (N * N) := h1.trans (by nlinarith [Nat.one_le_iff_ne_zero.mpr (show N ≠ 0 by omega)])
    nlinarith
  by_cases hE : IsCompleteEFX I.v X
  · have hv : (verifyEFX X).eval I.v = true := by rw [eval_verifyEFX]; simpa using hE
    simp only [progF2, OracleProg.eval_bind, OracleProg.queries_bind, hv, if_true,
      OracleProg.eval_ret, OracleProg.queries_ret, queries_verifyEFX]
    exact ⟨Or.inl hE, by omega⟩
  have hv : (verifyEFX X).eval I.v = false := by rw [eval_verifyEFX]; simpa using hE
  obtain ⟨k0, u0, v0, hnd0, hc0⟩ := hP.resolve_left hE
  let Inv : Alloc n m → Prop := fun Y => ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP1 U Y ∧ (∀ p, p ≠ u → Possesses I.graph Y k p (U.a k p) → U.a k p = U.b p k) ∧ FP4 U Y u v ∧ FP5 U Y k u v ∧ FP6 U Y k ∧ FP7 U Y k ∧
        (∀ r j i : Fin n, Resents U Y k r → WeakMostResents U Y j i → j ≠ k →
          (j = v ∨ ∃ w, Resents U Y j w) → I.v r (U.a j r ∪ Dset U Y r) ≤ I.v r (Y r))
  let R : Alloc n m → Alloc n m → Prop := fun Y Y' =>
    (resentedSet U Y').card < (resentedSet U Y).card
  have hstep : ∀ s, Inv s → ∀ s', (stepF2 I.graph U.a U.b s).eval I.v = some s' →
      R s s' ∧ Inv s' := by
    intro s ⟨k, u, v, hnd, hc⟩ s' hs'
    rw [eval_stepF2] at hs'
    split_ifs at hs' with h
    obtain ⟨hv1, hmax⟩ := h.choose_spec.choose_spec
    have hpre : F2Pre U s h.choose h.choose_spec.choose := by
      refine ⟨hc.1, ((violW_iff U s _ _).mp hv1).1, ((violW_iff U s _ _).mp hv1).2, ?_⟩
      intro q' hq'1 hq'2
      have := hmax q' ((violW_iff U s _ _).mpr ⟨hq'1, hq'2⟩)
      rwa [wa_eq, wa_eq] at this
    obtain ⟨hc', hcard⟩ := lemma_G_8_v3 I hI U s k u v hnd hc _ _ hpre
    cases hs'
    rw [updG_eq]
    exact ⟨hcard, k, u, v, hnd, hc'⟩
  have hdone : ∀ s, Inv s → (stepF2 I.graph U.a U.b s).eval I.v = none → FP9 U s := by
    intro s _ hs p q hpq
    by_contra hlt
    rw [not_le] at hlt
    rw [eval_stepF2] at hs
    split_ifs at hs with h
    apply h
    set w := OracleProg.restrictTo (LF2 I.graph U.a U.b s) I.v
    obtain ⟨q1, hq1, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun q' => violW I.graph U.a U.b s w p q') (fun q' => w p (U.a p q'))
      ⟨q, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
             exact (violW_iff U s p q).mpr ⟨hpq, hlt⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hmax
    exact ⟨p, q1, hq1, hmax⟩
  have hcost : ∀ s, Inv s → (stepF2 I.graph U.a U.b s).queries I.v ≤ n * (n * 4) :=
    fun s _ => (queries_stepF2 U s).le
  have hbound : ∀ (f : ℕ → Alloc n m) (len : ℕ), f 0 = X →
      (∀ i < len, R (f i) (f (i + 1))) → len < n + 1 := by
    intro f len _ hf
    have key : ∀ i ≤ len, (resentedSet U (f i)).card + i ≤ (resentedSet U (f 0)).card := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have := hf i (by omega)
        have := ih (by omega)
        simp only [R] at *
        omega
    have h1 := key len le_rfl
    have h2 : (resentedSet U (f 0)).card ≤ n := by
      simpa using Finset.card_le_univ (resentedSet U (f 0))
    omega
  obtain ⟨hI1, hD, -, hq⟩ := OracleProg.loop_spec I.v (stepF2 I.graph U.a U.b) Inv (FP9 U) R
    (n * (n * 4)) hstep hdone hcost (n + 1) X ⟨k0, u0, v0, hnd0, hc0⟩ hbound
  simp only [progF2, OracleProg.eval_bind, OracleProg.queries_bind, hv, Bool.false_eq_true,
    if_false, queries_verifyEFX]
  obtain ⟨k, u, v, hnd, hc⟩ := hI1
  exact ⟨Or.inr ⟨k, u, v, hnd, hD, hc⟩, by nlinarith⟩

end EFXMultigraph.PkgG9v3

open EFXMultigraph EFXMultigraph.PkgG9v3 in
theorem solution :
    PolyTimeFrom (fun n m I U X => InMainCaseF U X)
      (fun n m I U X Y => IsCompleteEFX I.v Y ∨
        ∃ k u v : Fin n, [k, u, v].Nodup ∧ FP9 U Y ∧
        FP1 U Y ∧ (∀ p, p ≠ u → Possesses I.graph Y k p (U.a k p) → U.a k p = U.b p k) ∧ FP4 U Y u v ∧ FP5 U Y k u v ∧ FP6 U Y k ∧ FP7 U Y k ∧
        (∀ r j i : Fin n, Resents U Y k r → WeakMostResents U Y j i → j ≠ k →
          (j = v ∨ ∃ w, Resents U Y j w) → I.v r (U.a j r ∪ Dset U Y r) ≤ I.v r (Y r))) := by
  refine PolyTimeFrom.mono (PolyTimeFrom.comp lemma_G_6_poly_v3 F2loop ?_) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ _ ⟨_, _, h⟩ => h)
  rintro n m I U X Y - - (hE | ⟨k, u, v, hnd, h1, -, h3, h4, h5, h6, h7, h8⟩)
  · exact Or.inl hE
  · exact Or.inr ⟨k, u, v, hnd, h1, h3, h4, h5, h6, h7, fun r j i a b c _ => h8 r j i a b c⟩
