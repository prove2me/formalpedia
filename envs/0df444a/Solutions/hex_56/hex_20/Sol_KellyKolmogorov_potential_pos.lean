-- Prove2me | solution 1 for KellyKolmogorov.potential_pos
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-06T07:31:06.648892+00:00
-- url     : https://prove2.me/submissions/28486fbe-3af3-4ad6-a61d-de5350759c4c

import Mathlib
import Definitions.hex_9e.hex_fc.Def_KellyKolmogorov_KolmogorovCycle
import Definitions.hex_f6.hex_a5.Def_KellyKolmogorov_fwdProd
import Definitions.hex_96.hex_d1.Def_KellyKolmogorov_revProd
import Definitions.hex_8f.hex_f6.Def_KellyKolmogorov_IsPathFromTo

open scoped NNReal

namespace KellyPotentialAux

open KellyKolmogorov

variable {𝒮 : Type*}

theorem rev_eq_fwd (w : 𝒮 → 𝒮 → ℝ≥0) (l : List 𝒮) :
    revProd w l = fwdProd (fun a b => w b a) l := rfl

theorem fwd_cons_cons (w : 𝒮 → 𝒮 → ℝ≥0) (a b : 𝒮) (t : List 𝒮) :
    fwdProd w (a :: b :: t) = w a b * fwdProd w (b :: t) := by
  simp [fwdProd]

theorem fwd_single (w : 𝒮 → 𝒮 → ℝ≥0) (a : 𝒮) : fwdProd w [a] = 1 := by
  simp [fwdProd]

theorem fwd_eq_range (w : 𝒮 → 𝒮 → ℝ≥0) (x : 𝒮) : ∀ l : List 𝒮,
    fwdProd w l = ∏ i ∈ Finset.range (l.length - 1), w (l.getD i x) (l.getD (i + 1) x)
  | [] => by simp [fwdProd]
  | [a] => by simp [fwdProd]
  | a :: b :: t => by
      rw [fwd_cons_cons, fwd_eq_range w x (b :: t)]
      rw [show (a :: b :: t).length - 1 = (b :: t).length - 1 + 1 by simp,
        Finset.prod_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, zero_add]
      rw [mul_comm]

theorem fwd_append (w : 𝒮 → 𝒮 → ℝ≥0) (m : List 𝒮) : ∀ (a : 𝒮) (l : List 𝒮),
    fwdProd w (a :: l ++ m) =
      fwdProd w (a :: l) * fwdProd w ((a :: l).getLast (List.cons_ne_nil a l) :: m)
  | a, [] => by simp [fwd_single]
  | a, b :: t => by
      rw [List.cons_append, List.cons_append, fwd_cons_cons, ← List.cons_append,
        fwd_append w m b t, fwd_cons_cons, List.getLast_cons (List.cons_ne_nil b t), mul_assoc]

/-- Kolmogorov's criterion along a closed list: forward and backward products agree. -/
theorem fwd_eq_rev_of_closed (w : 𝒮 → 𝒮 → ℝ≥0) (hw : KolmogorovCycle w) (x : 𝒮)
    (cl : List 𝒮) (hc : cl.head? = cl.getLast?) : fwdProd w cl = revProd w cl := by
  rcases cl with _ | ⟨a, t⟩
  · rfl
  rcases t with _ | ⟨b, t⟩
  · rfl
  set cl := a :: b :: t with hcdef
  have hlen : cl.length = t.length + 2 := by simp [hcdef]
  set f : ℕ → 𝒮 := fun i => cl.getD i x with hf
  have hclose : f (t.length + 1) = f 0 := by
    have h1 : cl[0]? = cl[cl.length - 1]? := by
      rw [← List.head?_eq_getElem?, ← List.getLast?_eq_getElem?]; exact hc
    rw [hlen] at h1
    simp only [hf, List.getD_eq_getElem?_getD]
    rw [show t.length + 2 - 1 = t.length + 1 by omega] at h1
    rw [h1]
  have hrot : ∀ i : Fin (t.length + 1), f ((finRotate (t.length + 1) i : Fin (t.length + 1)) : ℕ) = f (i.val + 1) := by
    intro i
    rw [coe_finRotate]
    split_ifs with h
    · subst h; simp [hclose]
    · rfl
  have key := hw t.length (fun i => f (i : ℕ))
  simp only [hrot] at key
  rw [rev_eq_fwd, fwd_eq_range w x cl, fwd_eq_range _ x cl, hlen,
    show t.length + 2 - 1 = t.length + 1 by omega,
    ← Fin.prod_univ_eq_prod_range (fun i => w (cl.getD i x) (cl.getD (i + 1) x)),
    ← Fin.prod_univ_eq_prod_range (fun i => w (cl.getD (i + 1) x) (cl.getD i x))]
  exact key

end KellyPotentialAux

open KellyPotentialAux KellyKolmogorov in
theorem solution {𝒮 : Type*} (w : 𝒮 → 𝒮 → ℝ≥0) (hw : KolmogorovCycle w)
    (hirr : ∀ a b : 𝒮, ∃ l : List 𝒮, IsPathFromTo l a b ∧ 0 < fwdProd w l)
    (l : List 𝒮) (j j₀ : 𝒮) (hl : IsPathFromTo l j j₀) (hpos : 0 < fwdProd w l) :
    0 < revProd w l := by
  obtain ⟨m, ⟨hmh, hml⟩, hmpos⟩ := hirr j₀ j
  obtain ⟨hlh, hll⟩ := hl
  rcases l with _ | ⟨a, t⟩
  · simp at hlh
  rcases m with _ | ⟨b, m'⟩
  · simp at hmh
  simp only [List.head?_cons, Option.some.injEq] at hlh hmh
  subst hlh hmh
  have hlast : (a :: t).getLast (List.cons_ne_nil a t) = b := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a t)] at hll
    exact Option.some.inj hll
  have hf : fwdProd w (a :: t ++ m') = fwdProd w (a :: t) * fwdProd w (b :: m') := by
    rw [fwd_append, hlast]
  have hr : revProd w (a :: t ++ m') = revProd w (a :: t) * revProd w (b :: m') := by
    rw [rev_eq_fwd, rev_eq_fwd, rev_eq_fwd, fwd_append, hlast]
  have hclosed : (a :: t ++ m').head? = (a :: t ++ m').getLast? := by
    rw [show (a :: t ++ m').head? = some a from rfl]
    rcases m' with _ | ⟨c, m''⟩
    · rw [List.append_nil, hll]
      simp only [List.getLast?_singleton, Option.some.injEq] at hml
      rw [hml]
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c m''), ← hml,
        List.getLast?_cons_cons]
  have hcyc := fwd_eq_rev_of_closed w hw a _ hclosed
  have hpos' : 0 < fwdProd w (a :: t ++ m') := by rw [hf]; exact mul_pos hpos hmpos
  rw [hcyc, hr] at hpos'
  rw [pos_iff_ne_zero] at hpos' ⊢
  exact left_ne_zero_of_mul hpos'
