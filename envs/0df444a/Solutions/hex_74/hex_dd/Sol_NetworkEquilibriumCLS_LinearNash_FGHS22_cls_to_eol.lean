-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.cls_to_eol
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:05.696004+00:00
-- url     : https://prove2.me/submissions/e21fb8c0-c90c-4d51-89e9-960e3f6e54fa

import Theorems.hex_7c.hex_f0.Thm_ContiguousCake597_Approximate_MEM_sperner_path_graph
import Theorems.hex_d3.hex_71.Thm_ContiguousCake597_Approximate_MEM_eol_instance_tool
import Theorems.hex_31.hex_a5.Thm_ContiguousCake597_Approximate_MEM_encCircuit_append_inj
import Theorems.hex_25.hex_b0.Thm_NetworkEquilibriumCLS_LinearNash_CLSPPAD_room_impl
import Theorems.hex_c9.hex_5a.Thm_NetworkEquilibriumCLS_LinearNash_CLSPPAD_room_answer
import Theorems.hex_93.hex_e1.Thm_NetworkEquilibriumCLS_LinearNash_CLSPPAD_eval_spec
import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine

set_option autoImplicit false

namespace CLSGlue
open ContiguousCake597.Approximate.MEM NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.CLSPPAD

theorem ofFn_getD_eq (z : Fin 3 → ℚ) (i : Fin 3) : (List.ofFn z).getD i.val 0 = z i := by
  fin_cases i <;> rfl

theorem ofFn_getD3 (l : List ℚ) (hl : l.length = 3) : List.ofFn (fun i : Fin 3 => l.getD i 0) = l := by
  apply List.ext_getElem (by simp [hl])
  intro n h1 h2
  rw [List.getElem_ofFn]
  exact List.getD_eq_getElem _ _ h2

theorem getD_map_range (n i : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).getD i 0 = if i < n then f i else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem gq_length (s : List Bool) (x : List ℚ) : (gq s x).length = 3 := by simp [gq]

theorem dist3_cast (l l' : List ℚ) :
    distance3 (fun i : Fin 3 => ((l.getD i.val 0 : ℚ) : ℝ)) (fun i => ((l'.getD i.val 0 : ℚ) : ℝ)) =
      ((dist3 l l' : ℚ) : ℝ) := by
  unfold distance3 dist3
  push_cast
  rfl

theorem fn_eq (z : Fin 3 → ℚ) : (fun i : Fin 3 => ((z i : ℚ) : ℝ)) =
    fun i : Fin 3 => (((List.ofFn z).getD i.val 0 : ℚ) : ℝ) := by
  funext i; rw [ofFn_getD_eq]

section
variable (C : CLSInstance)
  (hev : ∀ (x : Fin 3 → ℚ) (j : Fin 4),
    ((clipQ ((evq (encCLS C) (List.ofFn x)).getD j.val 0) : ℚ) : ℝ) = circuitOutputs C (fun i => (x i : ℝ)) j)
include hev

theorem pot_eq (z : Fin 3 → ℚ) :
    clsPotential C (fun i => (z i : ℝ)) = ((pq (encCLS C) (List.ofFn z) : ℚ) : ℝ) := by
  unfold clsPotential pq
  exact (hev z 0).symm

theorem move_eq (z : Fin 3 → ℚ) :
    clsMove C (fun i => (z i : ℝ)) =
      fun i : Fin 3 => (((gq (encCLS C) (List.ofFn z)).getD i.val 0 : ℚ) : ℝ) := by
  funext i
  unfold clsMove
  rw [← hev z ⟨i.val + 1, by omega⟩]
  have : (gq (encCLS C) (List.ofFn z)).getD i.val 0 =
      clipQ ((evq (encCLS C) (List.ofFn z)).getD (i.val + 1) 0) := by
    unfold gq
    rw [getD_map_range, if_pos i.isLt]
  rw [this]

theorem pot_move_eq (z : Fin 3 → ℚ) :
    clsPotential C (clsMove C (fun i => (z i : ℝ))) =
      ((pq (encCLS C) (gq (encCLS C) (List.ofFn z)) : ℚ) : ℝ) := by
  rw [move_eq C hev z]
  have := pot_eq C hev (fun i => (gq (encCLS C) (List.ofFn z)).getD i.val 0)
  rw [ofFn_getD3 _ (gq_length _ _)] at this
  exact this

end

end CLSGlue

open ContiguousCake597.Approximate.MEM NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.CLSPPAD
  CLSGlue in
theorem solution : SearchReduces clsSearch QuasiStrictNE.EndOfLine := by
  classical
  obtain ⟨nb, hS, hP, g, hnb, hSp, hPp, hgp, hpos, hlen, hspec⟩ := room_impl
  obtain ⟨F, hF, hFs⟩ := eol_instance_tool hS hP hSp hPp nb hnb hpos
    (fun s x hx => (hlen s x hx).1) (fun s x hx => (hlen s x hx).2)
  refine ⟨F, g, hF, hgp, ?_⟩
  intro s hs
  obtain ⟨C, hC, rfl⟩ := hs
  obtain ⟨CS, CP, hFeq, hWS, hWP, hnS, hnP, heval⟩ := hFs (encCLS C)
  obtain ⟨hnbs, hroom, hinj, hS0, hP0, hjunk, hdec⟩ := hspec (encCLS C)
  obtain ⟨hB, hans⟩ := room_answer (encCLS C)
  obtain ⟨he, hl, hbound, hev⟩ := eval_spec C hC
  set s := encCLS C with hsdef
  set M := Mof s
  set W := Wof s
  set lab := fun y : Fin 3 → ℕ => labCLS s ((List.finRange 3).map y) with hlabdef
  have hM : 1 ≤ M := Nat.one_le_two_pow
  have hR0 := (sperner_path_graph M lab hM hB).1
  have zlen : (List.replicate (nb s) false).length = nb s := by simp
  refine ⟨⟨CS, CP, hWS, hWP, hnS.trans hnP.symm, hnS ▸ hpos s, ?_, ?_, hFeq⟩, ?_⟩
  · rw [hnS, (heval _ zlen).2, hP0]
  · rw [hnS, (heval _ zlen).1, hS0]
    exact (hroom _ hR0.1).2.1
  · intro t ht
    obtain ⟨S', P', -, -, -, -, -, -, hFeq', hsol⟩ := ht
    obtain ⟨rfl, rfl⟩ := encCircuit_append_inj _ _ _ _ (hFeq.symm.trans hFeq')
    obtain ⟨htl, hsol⟩ := hsol
    rw [hnS] at htl hsol
    have hSe := fun x (hx : x.length = nb s) => (heval x hx).1
    have hPe := fun x (hx : x.length = nb s) => (heval x hx).2
    have key : ∃ R : Room 3, R.Complete M lab ∧ t = encRoom W R := by
      by_cases hz : t = List.replicate (nb s) false
      · exfalso
        subst hz
        rcases hsol with h1 | ⟨-, h2⟩
        · apply h1
          rw [hSe _ zlen, hS0, hPe _ (hroom _ hR0.1).1, (hroom _ hR0.1).2.2.2, hR0.2]
          simp
        · exact h2 rfl
      by_cases hr : ∃ R : Room 3, R.Valid M lab ∧ t = encRoom W R
      · obtain ⟨R, hRv, rfl⟩ := hr
        obtain ⟨hRl, -, hRS, hRP⟩ := hroom R hRv
        rcases hsucc : R.succ M lab with _ | R'
        · exact ⟨R, (sperner_path_graph M lab hM hB).2.2.2.1 R hRv hsucc, rfl⟩
        · obtain ⟨hR'v, hR'p⟩ := (sperner_path_graph M lab hM hB).2.1 R R' hRv hsucc
          rcases hsol with h1 | ⟨h2, -⟩
          · exfalso; apply h1
            rw [hSe _ hRl, hRS, hsucc]
            simp only [Option.map_some, Option.getD_some]
            rw [hPe _ (hroom R' hR'v).1, (hroom R' hR'v).2.2.2, hR'p]
            simp
          · rcases hpred : R.pred M lab with _ | R''
            · rcases (sperner_path_graph M lab hM hB).2.2.2.2 R hRv hpred with h0 | hc
              · exfalso; apply h2
                rw [hPe _ hRl, hRP, hpred]
                simp only [Option.map_none, Option.getD_none, if_pos h0]
                rw [hSe _ zlen, hS0, h0]
              · exact ⟨R, hc, rfl⟩
            · exfalso; apply h2
              obtain ⟨hR''v, hR''s⟩ := (sperner_path_graph M lab hM hB).2.2.1 R R'' hRv hpred
              rw [hPe _ hRl, hRP, hpred]
              simp only [Option.map_some, Option.getD_some]
              rw [hSe _ (hroom R'' hR''v).1, (hroom R'' hR''v).2.2.1, hR''s]
              simp
      · exfalso
        obtain ⟨hj1, hj2⟩ := hjunk t htl hz hr
        rcases hsol with h1 | ⟨h2, -⟩
        · apply h1; rw [hSe _ htl, hj1, hPe _ htl, hj2]
        · apply h2; rw [hPe _ htl, hj2, hSe _ htl, hj1]
    obtain ⟨R, hRc, rfl⟩ := key
    have hL : 0 < lipOf s := by rw [hl]; exact hC.2.1
    have hεM : lipOf s * (36 * lipOf s + 12) ≤ epsOf s * (Mof s : ℚ) := by rw [he, hl]; exact hbound
    have hA := hans hL hεM R hRc
    change clsSearch.answer s (g (pairEnc s (encRoom W R)))
    rw [hdec R hRc]
    refine ⟨C, hC, rfl, ?_⟩
    rcases hA with ⟨z, hz, hzc, hzp⟩ | ⟨z, w, which, hzw, hzc, hwc, hlt⟩
    · left
      refine ⟨z, hz, fun i => ⟨by dsimp only; exact_mod_cast (hzc i).1, by dsimp only; exact_mod_cast (hzc i).2⟩, ?_⟩
      rw [pot_move_eq C hev z, pot_eq C hev z, ← he]
      exact_mod_cast hzp
    · right
      refine ⟨z, w, which, hzw, fun i => ⟨by dsimp only; exact_mod_cast (hzc i).1, by dsimp only; exact_mod_cast (hzc i).2⟩,
        fun i => ⟨by dsimp only; exact_mod_cast (hwc i).1, by dsimp only; exact_mod_cast (hwc i).2⟩, ?_⟩
      rw [fn_eq z, fn_eq w, dist3_cast, ← fn_eq z, ← fn_eq w, ← hl]
      cases which
      · simp only [Bool.false_eq_true, if_false] at hlt ⊢
        rw [pot_eq C hev z, pot_eq C hev w]
        exact_mod_cast hlt
      · simp only [if_true] at hlt ⊢
        rw [move_eq C hev z, move_eq C hev w, dist3_cast]
        exact_mod_cast hlt
