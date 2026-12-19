-- Prove2me | solution 1 for AssignmentLP.max_weight_perm_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:35:41.14178+00:00
-- url     : https://prove2.me/submissions/c40de095-0bf2-4f04-8803-6666f886d59f

import Theorems.hex_6c.hex_ee.Thm_IntConeFPT_lp_oracle_toolkit
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_ab.hex_0a.Def_Complexitylib_0ebd467_Tactic_PolyTime_Init
import Mathlib.Analysis.Convex.Birkhoff
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

open Turing.MultiTapeTM

namespace AssignmentLP

def nnRow (N t : ℕ) : List ℚ × ℚ := ((List.range N).map (fun s => if s = t then (-1 : ℚ) else 0), 0)
def rowRow (n i : ℕ) (c b : ℚ) : List ℚ × ℚ := ((List.range (n*n)).map (fun s => if s / n = i then c else 0), b)
def colRow (n j : ℕ) (c b : ℚ) : List ℚ × ℚ := ((List.range (n*n)).map (fun s => if s % n = j then c else 0), b)

def vecRows (n : ℕ) : List (List ℚ × ℚ) :=
  (List.range (n*n)).map (fun t => nnRow (n*n) t) ++
  (List.range n).map (fun i => rowRow n i 1 1) ++
  (List.range n).map (fun i => rowRow n i (-1) (-1)) ++
  (List.range n).map (fun j => colRow n j 1 1) ++
  (List.range n).map (fun j => colRow n j (-1) (-1))

def decode (n : ℕ) (x : List ℚ) : List ℕ :=
  (List.range n).map fun i => ((x.drop (i*n)).take n).idxOf 1

theorem vecRows_poly : ComputableInPolyTime vecRows encUnary
    (encList (encPair (encList Encoding.encRat) Encoding.encRat)) := by
  unfold vecRows nnRow rowRow colRow; fun_prop

theorem decode_poly : ComputableInPolyTime (fun p : ℕ × List ℚ => decode p.1 p.2)
    (encPair encUnary (encList Encoding.encRat)) (encList encUnary) := by
  unfold decode; fun_prop

theorem solve_poly (fvtx : List (List ℚ × ℚ) × List ℚ → ℕ × List ℚ)
    (hv : ComputableInPolyTime fvtx
        (encPair (encList (encPair (encList Encoding.encRat) Encoding.encRat)) (encList Encoding.encRat))
        (encPair encUnary (encList Encoding.encRat))) :
    ComputableInPolyTime (fun w : List (List ℚ) => decode w.length (fvtx (vecRows w.length, w.flatten)).2)
      (encList (encList Encoding.encRat)) (encList encUnary) := by
  have h1 := vecRows_poly; have h2 := decode_poly; fun_prop

/-- The LP rows as functions on `Fin (n*n)`. -/
def Lrows (n : ℕ) : List ((Fin (n*n) → ℚ) × ℚ) :=
  (List.finRange (n*n)).map (fun t : Fin (n*n) =>
      ((fun s : Fin (n*n) => if (s : ℕ) = (t : ℕ) then (-1 : ℚ) else 0), (0 : ℚ))) ++
  (List.finRange n).map (fun i : Fin n =>
      ((fun s : Fin (n*n) => if (s : ℕ) / n = (i : ℕ) then (1 : ℚ) else 0), (1 : ℚ))) ++
  (List.finRange n).map (fun i : Fin n =>
      ((fun s : Fin (n*n) => if (s : ℕ) / n = (i : ℕ) then (-1 : ℚ) else 0), (-1 : ℚ))) ++
  (List.finRange n).map (fun j : Fin n =>
      ((fun s : Fin (n*n) => if (s : ℕ) % n = (j : ℕ) then (1 : ℚ) else 0), (1 : ℚ))) ++
  (List.finRange n).map (fun j : Fin n =>
      ((fun s : Fin (n*n) => if (s : ℕ) % n = (j : ℕ) then (-1 : ℚ) else 0), (-1 : ℚ)))

theorem ofFn_val {N : ℕ} (g : ℕ → ℚ) : List.ofFn (fun s : Fin N => g s) = (List.range N).map g := by
  apply List.ext_getElem <;> simp

theorem map_finRange_eq {β : Type} {N : ℕ} (K : Fin N → β) (F : ℕ → β)
    (hF : ∀ t : Fin N, K t = F t) :
    (List.finRange N).map K = (List.range N).map F := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2; simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    exact hF _

theorem Lrows_map (n : ℕ) : (Lrows n).map (fun r => (List.ofFn r.1, r.2)) = vecRows n := by
  simp only [Lrows, vecRows, List.map_append, List.map_map, Function.comp_def]
  congr 1; congr 1; congr 1; congr 1
  · exact map_finRange_eq _ _ (fun t => by
      unfold nnRow; congr 1; exact ofFn_val (fun s => if s = (t:ℕ) then (-1:ℚ) else 0))
  · exact map_finRange_eq _ _ (fun t => by
      unfold rowRow; congr 1; exact ofFn_val (fun s => if s / n = (t:ℕ) then (1:ℚ) else 0))
  · exact map_finRange_eq _ _ (fun t => by
      unfold rowRow; congr 1; exact ofFn_val (fun s => if s / n = (t:ℕ) then (-1:ℚ) else 0))
  · exact map_finRange_eq _ _ (fun t => by
      unfold colRow; congr 1; exact ofFn_val (fun s => if s % n = (t:ℕ) then (1:ℚ) else 0))
  · exact map_finRange_eq _ _ (fun t => by
      unfold colRow; congr 1; exact ofFn_val (fun s => if s % n = (t:ℕ) then (-1:ℚ) else 0))

/-- Matrix view of a vector indexed by `Fin (n*n)`. -/
def mat {R : Type} {n : ℕ} (x : Fin (n*n) → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => x (finProdFinEquiv (i, j))

theorem fpf_div {n : ℕ} (i j : Fin n) : ((finProdFinEquiv (i, j) : Fin (n*n)) : ℕ) / n = i := by
  simp only [finProdFinEquiv_apply_val]
  have hn : 0 < n := Fin.pos i
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.2, zero_add]

theorem fpf_mod {n : ℕ} (i j : Fin n) : ((finProdFinEquiv (i, j) : Fin (n*n)) : ℕ) % n = j := by
  simp only [finProdFinEquiv_apply_val]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]

theorem sum_fpf {R : Type} [AddCommMonoid R] {n : ℕ} (f : Fin (n*n) → R) :
    ∑ s, f s = ∑ i : Fin n, ∑ j : Fin n, f (finProdFinEquiv (i, j)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem sum_row_ite {n : ℕ} (x : Fin (n*n) → R) (i : Fin n) (c : ℚ) :
    ∑ s : Fin (n*n), ((if (s : ℕ) / n = (i : ℕ) then c else 0 : ℚ) : R) * x s =
      (c : R) * ∑ j, mat x i j := by
  rw [sum_fpf, Finset.sum_eq_single i]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [fpf_div, if_pos rfl]; rfl
  · intro a _ ha; refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [fpf_div, if_neg (fun e => ha (Fin.ext e))]; simp
  · simp

theorem sum_col_ite {n : ℕ} (x : Fin (n*n) → R) (j : Fin n) (c : ℚ) :
    ∑ s : Fin (n*n), ((if (s : ℕ) % n = (j : ℕ) then c else 0 : ℚ) : R) * x s =
      (c : R) * ∑ i, mat x i j := by
  rw [sum_fpf, Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single j]
  · rw [fpf_mod, if_pos rfl]; rfl
  · intro b _ hb; rw [fpf_mod, if_neg (fun e => hb (Fin.ext e))]; simp
  · simp

theorem sum_nn_ite {n : ℕ} (x : Fin (n*n) → R) (t : Fin (n*n)) :
    ∑ s : Fin (n*n), ((if (s : ℕ) = (t : ℕ) then (-1 : ℚ) else 0 : ℚ) : R) * x s = - x t := by
  rw [Finset.sum_eq_single t]
  · simp
  · intro b _ hb; rw [if_neg (fun e => hb (Fin.ext e))]; simp
  · simp

theorem mem_rows_iff {n : ℕ} (x : Fin (n*n) → R) :
    (∀ r ∈ Lrows n, ∑ s, ((r.1 s : ℚ) : R) * x s ≤ ((r.2 : ℚ) : R)) ↔
      mat x ∈ doublyStochastic R (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  simp only [Lrows, List.mem_append, List.mem_map, List.mem_finRange, true_and, or_imp, forall_and,
    forall_exists_index, forall_apply_eq_imp_iff, forall_apply_eq_imp_iff₂, sum_nn_ite, sum_row_ite,
    sum_col_ite]
  simp only [Rat.cast_one, Rat.cast_neg, Rat.cast_zero, one_mul, neg_one_mul, neg_le_neg_iff,
    neg_nonpos]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
    exact ⟨fun i j => h0 _, fun i => le_antisymm (h1 i) (h2 i), fun j => le_antisymm (h3 j) (h4 j)⟩
  · rintro ⟨h0, h1, h3⟩
    refine ⟨⟨⟨⟨fun t => ?_, fun i => (h1 i).le⟩, fun i => (h1 i).ge⟩, fun j => (h3 j).le⟩,
      fun j => (h3 j).ge⟩
    have := h0 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
    have e : finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2) = t := by
      rw [Prod.mk.eta]; exact finProdFinEquiv.apply_symm_apply t
    simpa only [mat, e] using this


def eM (n : ℕ) : (Fin (n*n) → ℝ) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv).trans (LinearEquiv.curry ℝ ℝ (Fin n) (Fin n))

theorem eM_apply (n : ℕ) (x : Fin (n*n) → ℝ) : eM n x = mat x := rfl

def pvec {n : ℕ} (τ : Equiv.Perm (Fin n)) : Fin (n*n) → ℚ :=
  fun s => if τ (finProdFinEquiv.symm s).1 = (finProdFinEquiv.symm s).2 then 1 else 0

def cw {n : ℕ} (w : Fin n → Fin n → ℚ) : Fin (n*n) → ℚ :=
  fun s => w (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2

theorem pvec_mem {n : ℕ} (τ : Equiv.Perm (Fin n)) : ∀ r ∈ Lrows n, r.1 ⬝ᵥ pvec τ ≤ r.2 := by
  have hm : mat (fun s => ((pvec τ s : ℚ) : ℚ)) ∈ doublyStochastic ℚ (Fin n) := by
    have : mat (fun s => ((pvec τ s : ℚ) : ℚ)) = τ.permMatrix ℚ := by
      ext i j; simp [mat, pvec, PEquiv.toMatrix_apply]
    rw [this]; exact permMatrix_mem_doublyStochastic
  have := (mem_rows_iff (R := ℚ) (fun s => ((pvec τ s : ℚ) : ℚ))).2 hm
  intro r hr; simpa [dotProduct] using this r hr

theorem dot_pvec {n : ℕ} (w : Fin n → Fin n → ℚ) (τ : Equiv.Perm (Fin n)) :
    cw w ⬝ᵥ pvec τ = ∑ i, w i (τ i) := by
  simp only [dotProduct]; rw [sum_fpf]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single (τ i)]
  · simp [cw, pvec]
  · intro b _ hb; simp [cw, pvec, Ne.symm hb]
  · simp

theorem flatten_eq {n : ℕ} (w : Fin n → Fin n → ℚ) :
    (List.ofFn fun i => List.ofFn (w i)).flatten = List.ofFn (cw w) := by
  rw [List.ofFn_mul]; congr 1; congr 1; funext i; congr 1; funext j
  have key : ∀ s : Fin (n*n), (s : ℕ) = i * n + j → cw w s = w i j := by
    intro s hs
    have : s = finProdFinEquiv (i, j) := Fin.ext (by rw [hs, finProdFinEquiv_apply_val]; ring)
    subst this; simp [cw]
  exact (key _ rfl).symm

theorem decode_eq (n : ℕ) (l : List ℚ) (σ : Equiv.Perm (Fin n))
    (hl : ∀ i j : Fin n, l.getD (i * n + j) 0 = if σ i = j then 1 else 0) :
    decode n l = List.ofFn (fun i => (σ i : ℕ)) := by
  apply List.ext_getElem
  · simp [decode]
  · intro i h1 h2
    have hi : i < n := by simpa [decode] using h1
    simp only [decode, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hget : ∀ j (hj : j < ((l.drop (i*n)).take n).length),
        ((l.drop (i*n)).take n)[j] = l.getD (i*n+j) 0 := by
      intro j hj
      simp only [List.getElem_take, List.getElem_drop]
      have : i * n + j < l.length := by simp at hj; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
    have hσ := hl ⟨i, hi⟩ (σ ⟨i, hi⟩)
    rw [if_pos rfl] at hσ
    change l.getD (i * n + (σ ⟨i, hi⟩ : ℕ)) 0 = 1 at hσ
    have hlen : (σ ⟨i, hi⟩ : ℕ) < ((l.drop (i*n)).take n).length := by
      have : i * n + σ ⟨i, hi⟩ < l.length := by
        by_contra hc
        rw [List.getD_eq_default _ _ (by omega)] at hσ; norm_num at hσ
      simp only [List.length_take, List.length_drop]; have := (σ ⟨i, hi⟩).2; omega
    rw [List.idxOf, List.findIdx_eq hlen]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hget]; simp at hσ; simp [hσ]
    · rw [hget]
      have hj' : j < n := by have := (σ ⟨i, hi⟩).2; omega
      have h := hl ⟨i, hi⟩ ⟨j, hj'⟩
      have hne : σ ⟨i, hi⟩ ≠ ⟨j, hj'⟩ := fun e => by rw [e] at hj; exact lt_irrefl _ hj
      rw [if_neg hne] at h
      simp at h; simp [h]

theorem assignment_solver_aux :
    ∃ solve : List (List ℚ) → List ℕ,
      ComputableInPolyTime solve (encList (encList Encoding.encRat)) (encList encUnary) ∧
      ∀ (n : ℕ) (w : Fin n → Fin n → ℚ), ∃ σ : Equiv.Perm (Fin n),
        solve (List.ofFn fun i => List.ofFn (w i)) = List.ofFn (fun i => (σ i : ℕ)) ∧
        ∀ τ : Equiv.Perm (Fin n), ∑ i, w i (τ i) ≤ ∑ i, w i (σ i) := by
  obtain ⟨fopt, fvtx, fimp, -, hv, -, hspec⟩ := IntConeFPT.lp_oracle_toolkit
  refine ⟨fun w => decode w.length (fvtx (vecRows w.length, w.flatten)).2, solve_poly fvtx hv, ?_⟩
  intro n w
  have hlen : (List.ofFn fun i => List.ofFn (w i)).length = n := by simp
  simp only [hlen, flatten_eq, ← Lrows_map]
  have h := hspec (n*n) (Lrows n) (cw w)
  dsimp only at h
  obtain ⟨-, ⟨h0, h1, h2⟩, hext, -, -⟩ := h
  set o := fvtx ((Lrows n).map (fun r => (List.ofFn r.1, r.2)), List.ofFn (cw w)) with ho
  have hmemQ : ∀ v : Fin (n*n) → ℚ,
      (∀ r ∈ Lrows n, r.1 ⬝ᵥ v ≤ r.2) ↔ mat v ∈ doublyStochastic ℚ (Fin n) := by
    intro v; rw [← mem_rows_iff]; simp [dotProduct]
  have hstat : 2 ≤ o.1 := by
    by_contra hlt
    rcases (by omega : o.1 = 0 ∨ o.1 = 1) with h | h
    · exact h0 h (pvec 1) (pvec_mem 1)
    · obtain ⟨v, hvQ, hlt⟩ := h1 h (∑ s, |cw w s|)
      have hD := (hmemQ v).1 hvQ
      have hb : cw w ⬝ᵥ v ≤ ∑ s, |cw w s| := by
        simp only [dotProduct]; refine Finset.sum_le_sum (fun s _ => ?_)
        have e : finProdFinEquiv ((finProdFinEquiv.symm s).1, (finProdFinEquiv.symm s).2) = s := by
          rw [Prod.mk.eta]; exact finProdFinEquiv.apply_symm_apply s
        have a := nonneg_of_mem_doublyStochastic hD (i := (finProdFinEquiv.symm s).1)
          (j := (finProdFinEquiv.symm s).2)
        have b := le_one_of_mem_doublyStochastic hD (i := (finProdFinEquiv.symm s).1)
          (j := (finProdFinEquiv.symm s).2)
        simp only [mat, e] at a b
        calc cw w s * v s ≤ |cw w s * v s| := le_abs_self _
          _ = |cw w s| * v s := by rw [abs_mul, abs_of_nonneg a]
          _ ≤ |cw w s| * 1 := mul_le_mul_of_nonneg_left b (abs_nonneg _)
          _ = _ := mul_one _
      linarith
  obtain ⟨hxQ, hopt⟩ := h2 hstat
  have hE := hext ⟨1, fun y hy j => by
      have hD := (mem_rows_iff y).1 hy
      have e : finProdFinEquiv ((finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2) = j := by
        rw [Prod.mk.eta]; exact finProdFinEquiv.apply_symm_apply j
      have a := nonneg_of_mem_doublyStochastic hD (i := (finProdFinEquiv.symm j).1)
        (j := (finProdFinEquiv.symm j).2)
      have b := le_one_of_mem_doublyStochastic hD (i := (finProdFinEquiv.symm j).1)
        (j := (finProdFinEquiv.symm j).2)
      simp only [mat, e] at a b
      rw [abs_of_nonneg a]; exact b⟩ hstat
  have himg : (eM n) '' {y : Fin (n*n) → ℝ | ∀ r ∈ Lrows n, ∑ s, ((r.1 s : ℚ) : ℝ) * y s ≤ ((r.2 : ℚ) : ℝ)}
      = doublyStochastic ℝ (Fin n) := by
    ext M; constructor
    · rintro ⟨y, hy, rfl⟩; exact (mem_rows_iff y).1 hy
    · intro hM; refine ⟨(eM n).symm M, (mem_rows_iff _).2 ?_, (eM n).apply_symm_apply M⟩
      rw [← eM_apply, LinearEquiv.apply_symm_apply]; exact hM
  have hE2 := Set.mem_image_of_mem (eM n) hE
  rw [image_extremePoints, himg, extremePoints_doublyStochastic] at hE2
  obtain ⟨σ, hσ⟩ := hE2
  have hxσ : ∀ i j : Fin n, o.2.getD (finProdFinEquiv (i, j) : ℕ) 0 = if σ i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hσ i) j
    rw [eM_apply] at this
    simp only [mat, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
      Option.some.injEq] at this
    by_cases hij : σ i = j
    · rw [if_pos hij] at this ⊢; exact_mod_cast this.symm
    · rw [if_neg hij] at this ⊢; exact_mod_cast this.symm
  have hxp : (fun j : Fin (n*n) => o.2.getD j 0) = pvec σ := by
    funext s
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective s
    rw [hxσ]; simp [pvec]
  refine ⟨σ, decode_eq n o.2 σ (fun i j => ?_), fun τ => ?_⟩
  · have e : (i : ℕ) * n + j = (finProdFinEquiv (i, j) : ℕ) := by
      rw [finProdFinEquiv_apply_val]; ring
    rw [e, hxσ]
  · have := hopt (pvec τ) (pvec_mem τ)
    rw [hxp, dot_pvec, dot_pvec] at this
    exact this

end AssignmentLP

open AssignmentLP in
theorem solution :
    ∃ solve : List (List ℚ) → List ℕ,
      ComputableInPolyTime solve (encList (encList Encoding.encRat)) (encList encUnary) ∧
      ∀ (n : ℕ) (w : Fin n → Fin n → ℚ), ∃ σ : Equiv.Perm (Fin n),
        solve (List.ofFn fun i => List.ofFn (w i)) = List.ofFn (fun i => (σ i : ℕ)) ∧
        ∀ τ : Equiv.Perm (Fin n), ∑ i, w i (τ i) ≤ ∑ i, w i (σ i) :=
  assignment_solver_aux
