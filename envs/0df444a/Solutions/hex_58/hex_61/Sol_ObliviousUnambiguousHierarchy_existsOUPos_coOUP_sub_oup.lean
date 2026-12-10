-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.existsOUPos_coOUP_sub_oup
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:37:44.956458+00:00
-- url     : https://prove2.me/submissions/7937ef95-94b2-43e1-83d5-20c847d96592

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E
import Theorems.hex_4b.hex_72.Thm_ObliviousUnambiguousHierarchy_zeros_ne_ones

open ObliviousUnambiguousHierarchy

theorem solution (B : VerifierBase) {L : Lang} (h : ExistsOUPos B (InCoOUP B) L) :
    InOUP B L := by
  rcases h with ⟨p, M, w, hp, hp_pos, hMco, hwlen, hcomp, hsound⟩
  rcases hMco with ⟨q, R, v, hq, hR, hvlen, hRcomp, hRsound⟩
  -- For each input length n, define the oblivious probe bit b_n : Bool
  -- b_n = false iff ¬M(0^n ++ 0^{p n}), b_n = true iff M(0^n ++ 0^{p n}) (via Classical.propDecidable).
  let bObs : Nat → Bool := fun n =>
    @ite Bool (M (zeros n ++ zeros (p n))) (Classical.propDecidable _) true false
  let wFull : Nat → BitStr := fun n => bObs n :: (w n ++ v (n + p n))
  let V' : BitStr → BitStr → Bool := fun x bwv =>
    let b := bwv.headD false
    let rest := bwv.tail
    let n := x.length
    let w' := rest.take (p n)
    let v' := rest.drop (p n)
    if b = false then
      R (zeros n ++ zeros (p n)) v' && !(R (x ++ w') v')
    else
      !(R (zeros n ++ zeros (p n)) v') && R (zeros n ++ ones (p n)) v' && !(R (x ++ w') v')
  have hlen_z0 : ∀ n, (zeros n ++ zeros (p n)).length = n + p n := fun n => by
    simp [zeros, List.length_replicate]
  have hlen_z1 : ∀ n, (zeros n ++ ones (p n)).length = n + p n := fun n => by
    simp [zeros, ones, List.length_replicate]
  have hpoly : B.IsPoly (fun n => 1 + (p n + q (n + p n))) := by
    have hsum := B.poly_add hp (B.poly_comp_add hp hq)
    have hsuc := B.poly_succ hsum
    have heq : (fun n => 1 + (p n + q (n + p n))) = (fun n => (p n + q (n + p n)) + 1) := by
      funext n; omega
    rw [heq]; exact hsuc
  refine ⟨fun n => 1 + (p n + q (n + p n)), V', wFull, hpoly, B.verif_dot_probe hp hq hR,
          fun n => by simp [wFull, List.length_append, hwlen n, hvlen (n + p n)]; omega,
          ?_, ?_⟩
  · -- Completeness: L x -> V' x (wFull |x|) = true
    intro x hx
    let n := x.length
    have hMx : M (x ++ w n) := hcomp x hx
    have hlen_xw : (x ++ w n).length = n + p n := by rw [List.length_append, hwlen n]
    have hRxw_false : R (x ++ w n) (v (n + p n)) = false := by
      cases hval : R (x ++ w n) (v (n + p n))
      · rfl
      · exfalso
        have hnotM := (hRsound (x ++ w n) (v (n + p n)) (by rw [hlen_xw, hvlen]) hval).1
        exact hnotM hMx
    have htake : (w n ++ v (n + p n)).take (p n) = w n := List.take_left' (hwlen n)
    have hdrop : (w n ++ v (n + p n)).drop (p n) = v (n + p n) := List.drop_left' (hwlen n)
    show V' x (wFull n) = true
    change (if bObs n = false then
        R (zeros n ++ zeros (p n)) ((w n ++ v (n + p n)).drop (p n)) &&
        !(R (x ++ (w n ++ v (n + p n)).take (p n)) ((w n ++ v (n + p n)).drop (p n)))
      else
        !(R (zeros n ++ zeros (p n)) ((w n ++ v (n + p n)).drop (p n))) &&
        R (zeros n ++ ones (p n)) ((w n ++ v (n + p n)).drop (p n)) &&
        !(R (x ++ (w n ++ v (n + p n)).take (p n)) ((w n ++ v (n + p n)).drop (p n)))) = true
    rw [htake, hdrop]
    by_cases hM0 : M (zeros n ++ zeros (p n))
    · have hb : bObs n = true := by simp [bObs, hM0]
      rw [hb]
      simp only [show (true = false) ↔ False by decide, ite_false]
      -- Since M(0^n ++ 0^{p n}) holds and 0^{p n} != 1^{p n}, ¬M(0^n ++ 1^{p n})!
      have hnotM1 : ¬M (zeros n ++ ones (p n)) := by
        intro hM1
        have heq0 := (hsound (zeros n) (zeros (p n)) (by simp [zeros]) hM0).2
        have heq1 := (hsound (zeros n) (ones (p n)) (by simp [zeros, ones]) hM1).2
        exact zeros_ne_ones (hp_pos n) (heq0.trans heq1.symm)
      have hR0_false : R (zeros n ++ zeros (p n)) (v (n + p n)) = false := by
        cases hval : R (zeros n ++ zeros (p n)) (v (n + p n))
        · rfl
        · exfalso
          exact (hRsound _ _ (by rw [hlen_z0 n, hvlen]) hval).1 hM0
      have hR1_true : R (zeros n ++ ones (p n)) (v (n + p n)) = true := by
        have := hRcomp (zeros n ++ ones (p n)) hnotM1
        rw [hlen_z1 n] at this; exact this
      rw [hR0_false, hR1_true, hRxw_false]
      rfl
    · have hb : bObs n = false := by simp [bObs, hM0]
      rw [hb]
      simp only [ite_true]
      have hR0_true : R (zeros n ++ zeros (p n)) (v (n + p n)) = true := by
        have := hRcomp (zeros n ++ zeros (p n)) hM0
        rw [hlen_z0 n] at this; exact this
      rw [hR0_true, hRxw_false]
      rfl
  · -- Soundness & uniqueness: |u| = 1 + p n + q(n + p n) -> V' x u = true -> L x ∧ u = wFull n
    intro x u hu hacc
    let n := x.length
    cases u with
    | nil => simp only [List.length_nil] at hu; omega
    | cons b rest =>
        dsimp only at hu
        have hrest_len : rest.length = p n + q (n + p n) := by simp only [List.length_cons] at hu; change rest.length + 1 = 1 + (p n + q (n + p n)) at hu; omega
        let w' := rest.take (p n)
        let v' := rest.drop (p n)
        have hw'_len : w'.length = p n := by simp only [w', List.length_take, hrest_len]; omega
        have hv'_len : v'.length = q (n + p n) := by simp only [v', List.length_drop, hrest_len]; omega
        have hxw'_len : (x ++ w').length = n + p n := by rw [List.length_append, hw'_len]
        have hsplit : rest = w' ++ v' := (List.take_append_drop (p n) rest).symm
        change (if b = false then R (zeros n ++ zeros (p n)) v' && !(R (x ++ w') v')
                else !(R (zeros n ++ zeros (p n)) v') && R (zeros n ++ ones (p n)) v' && !(R (x ++ w') v')) = true at hacc
        cases b
        · -- b = false
          simp only [ite_true, Bool.and_eq_true, Bool.not_eq_true'] at hacc
          rcases hacc with ⟨hR0, hRxw⟩
          rcases hRsound (zeros n ++ zeros (p n)) v' (by rw [hlen_z0 n]; exact hv'_len) hR0 with ⟨hnotM0, hv'eq⟩
          rw [hlen_z0 n] at hv'eq
          have hb_eq : false = bObs n := by simp [bObs, hnotM0]
          have hMxw : M (x ++ w') := by
            by_cases hm : M (x ++ w')
            · exact hm
            · exfalso
              have ht := hRcomp (x ++ w') hm
              rw [hxw'_len, ← hv'eq] at ht
              rw [ht] at hRxw; cases hRxw
          rcases hsound x w' hw'_len hMxw with ⟨hlx, hw'eq⟩
          exact ⟨hlx, by change _ = bObs n :: (w n ++ v (n + p n)); rw [← hb_eq, hsplit, hw'eq, hv'eq]⟩
        · -- b = true
          simp only [show (true = false) ↔ False by decide, ite_false, Bool.and_eq_true, Bool.not_eq_true'] at hacc
          rcases hacc with ⟨⟨hR0_f, hR1_t⟩, hRxw⟩
          rcases hRsound (zeros n ++ ones (p n)) v' (by rw [hlen_z1 n]; exact hv'_len) hR1_t with ⟨_, hv'eq⟩
          rw [hlen_z1 n] at hv'eq
          have hM0 : M (zeros n ++ zeros (p n)) := by
            by_cases hm : M (zeros n ++ zeros (p n))
            · exact hm
            · exfalso
              have ht := hRcomp (zeros n ++ zeros (p n)) hm
              rw [hlen_z0 n, ← hv'eq] at ht
              rw [ht] at hR0_f; cases hR0_f
          have hb_eq : true = bObs n := by simp [bObs, hM0]
          have hMxw : M (x ++ w') := by
            by_cases hm : M (x ++ w')
            · exact hm
            · exfalso
              have ht := hRcomp (x ++ w') hm
              rw [hxw'_len, ← hv'eq] at ht
              rw [ht] at hRxw; cases hRxw
          rcases hsound x w' hw'_len hMxw with ⟨hlx, hw'eq⟩
          exact ⟨hlx, by change _ = bObs n :: (w n ++ v (n + p n)); rw [← hb_eq, hsplit, hw'eq, hv'eq]⟩
