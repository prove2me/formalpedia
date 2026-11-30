-- Prove2me | solution 1 for KellyKolmogorov.potential_path_independent
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T05:14:35.443886+00:00
-- url     : https://prove2.me/submissions/36bb0b1c-c351-4931-8f9a-71a25d38ce91

import Mathlib
import Definitions.hex_9e.hex_fc.Def_KellyKolmogorov_KolmogorovCycle
import Definitions.hex_f6.hex_a5.Def_KellyKolmogorov_fwdProd
import Definitions.hex_96.hex_d1.Def_KellyKolmogorov_revProd
import Definitions.hex_8f.hex_f6.Def_KellyKolmogorov_IsPathFromTo

open scoped NNReal
open KellyKolmogorov

private def chainProd {α : Type*} (w : α → α → ℝ≥0) (a : α) : List α → ℝ≥0
  | [] => 1
  | b :: bs => w a b * chainProd w b bs

private theorem chain_eq {α : Type*} (w : α → α → ℝ≥0) (a : α) (xs : List α) :
    chainProd w a xs = fwdProd w (a :: xs) := by
  induction xs generalizing a with
  | nil => simp [chainProd, fwdProd]
  | cons b bs ih => simp [chainProd, ih, fwdProd]

private theorem chain_append {α : Type*} (w : α → α → ℝ≥0) (a : α) (xs ys : List α)
    (b : α) (h : (a :: xs).getLast? = some b) :
    chainProd w a (xs ++ ys) = chainProd w a xs * chainProd w b ys := by
  induction xs generalizing a with
  | nil =>
    have hab : a = b := by simpa using h
    simp [chainProd, hab]
  | cons c cs ih =>
    have h' : (c :: cs).getLast? = some b := by simpa using h
    simp [chainProd, ih c h', mul_assoc]

private theorem chain_reverse {α : Type*} (w : α → α → ℝ≥0) (a : α) (xs : List α)
    (b : α) (h : (a :: xs).getLast? = some b) :
    chainProd w b (xs.reverse ++ [a]).tail = chainProd (fun x y => w y x) a xs := by
  induction xs generalizing a with
  | nil => simp [chainProd]
  | cons c cs ih =>
    have h' : (c :: cs).getLast? = some b := by simpa using h
    rw [show (c :: cs).reverse ++ [a] = (cs.reverse ++ [c]) ++ [a] by simp [List.append_assoc]]
    have hne : cs.reverse ++ [c] ≠ [] := by simp
    rw [List.tail_append_of_ne_nil hne]
    have hb : (b :: (cs.reverse ++ [c]).tail).getLast? = some c := by
      have hh : (cs.reverse ++ [c]).head? = some b := by simpa using
        (show (c :: cs).reverse.head? = some b by simpa only [← List.getLast?_eq_head?_reverse] using h')
      obtain ⟨ys, hy⟩ := List.head?_eq_some_iff.mp hh
      simpa [hy] using (show (cs.reverse ++ [c]).getLast? = some c by simp)
    rw [chain_append w b _ _ c hb, ih c h']
    simp [chainProd, mul_comm]

private theorem cycle_factor {α : Type*} (w : α → α → ℝ≥0) (a b : α) (xs : List α)
    (hb : (a :: xs).getLast? = some b) :
    (∏ i : Fin (xs.length + 1), w ((a :: xs).get i)
      ((a :: xs).get (finRotate (xs.length + 1) i))) =
      chainProd w a xs * w b a := by
  rw [Fin.prod_univ_castSucc, chain_eq, fwdProd]
  have hlast : (a :: xs).get (Fin.last xs.length) = b := by
    simpa [List.getLast?_eq_some_getLast, List.getLast_eq_getElem] using hb
  rw [finRotate_last, hlast]
  congr 1
  apply Eq.symm
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp only [List.getElem_zipWith, List.getElem_ofFn, List.get_eq_getElem]
    congr 1
    have hlt : k < xs.length := by simpa using hk'
    have hrot : (finRotate (xs.length + 1) (Fin.castSucc ⟨k, by simpa using hk'⟩) : ℕ) = k + 1 := by
      exact coe_finRotate_of_ne_last (by
        intro h
        have hv := congrArg Fin.val h
        change k = xs.length at hv
        exact (Nat.ne_of_lt hlt) hv)
    simp only [List.getElem_tail, hrot]

private theorem closed_chain {α : Type*} (w : α → α → ℝ≥0) (hw : KolmogorovCycle w)
    (a : α) (xs : List α) (h : (a :: xs).getLast? = some a) :
    chainProd w a xs = chainProd (fun u v => w v u) a xs := by
  obtain ⟨ys, hy⟩ := List.getLast?_eq_some_iff.mp h
  cases ys with
  | nil =>
    have : xs = [] := by simpa using hy
    simp [this, chainProd]
  | cons b bs =>
    have hpair : a = b ∧ xs = bs ++ [a] := by simpa using hy
    obtain ⟨hab, hxs⟩ := hpair
    subst b
    subst xs
    let c := (a :: bs).getLast (by simp)
    have hc : (a :: bs).getLast? = some c := by simp [c, List.getLast?_eq_some_getLast]
    have hw' := hw bs.length (fun i => (a :: bs).get i)
    rw [cycle_factor w a c bs hc, cycle_factor (fun u v => w v u) a c bs hc] at hw'
    simpa [chain_append _ a bs [a] c hc, chainProd] using hw'

theorem solution {𝒮 : Type*} (w : 𝒮 → 𝒮 → ℝ≥0) (hw : KolmogorovCycle w)
    (l l' : List 𝒮) (j j₀ : 𝒮) (hl : IsPathFromTo l j j₀) (hl' : IsPathFromTo l' j j₀)
    (hpos : 0 < fwdProd w l) (hpos' : 0 < fwdProd w l') :
    revProd w l / fwdProd w l = revProd w l' / fwdProd w l' := by
  obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp hl.1
  obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp hl'.1
  have hh : (ys.reverse ++ [j]).head? = some j₀ := by
    simpa using (show (j :: ys).reverse.head? = some j₀ by simpa only [← List.getLast?_eq_head?_reverse] using hl'.2)
  obtain ⟨zs, hz⟩ := List.head?_eq_some_iff.mp hh
  have hlast : (j₀ :: zs).getLast? = some j := by
    rw [← hz]
    simp
  have hclosed : (j :: (xs ++ zs)).getLast? = some j := by
    cases zs with
    | nil =>
      have hj : j₀ = j := by simpa using hlast
      simpa [hj] using hl.2
    | cons z zs =>
      have hh : (z :: zs).getLast? = some j := by simpa using hlast
      rw [← List.cons_append, List.getLast?_append, hh]
      rfl
  have hc := closed_chain w hw j (xs ++ zs) hclosed
  have hr := chain_reverse w j ys j₀ hl'.2
  have hr' := chain_reverse (fun x y => w y x) j ys j₀ hl'.2
  simp only [hz, List.tail_cons] at hr hr'
  rw [chain_append w j xs zs j₀ hl.2,
      chain_append (fun x y => w y x) j xs zs j₀ hl.2, hr, hr'] at hc
  simp only [chain_eq] at hc
  apply (div_eq_div_iff hpos.ne' hpos'.ne').2
  calc
    revProd w (j :: xs) * fwdProd w (j :: ys) =
        fwdProd w (j :: xs) * revProd w (j :: ys) := hc.symm
    _ = _ := mul_comm _ _
