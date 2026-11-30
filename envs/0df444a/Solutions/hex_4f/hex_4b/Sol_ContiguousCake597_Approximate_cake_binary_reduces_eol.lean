-- Prove2me | solution 1 for ContiguousCake597.Approximate.cake_binary_reduces_eol
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:36.807203+00:00
-- url     : https://prove2.me/submissions/7f62f0f1-d408-49fa-b155-f805a635d35b

import Theorems.hex_7c.hex_f0.Thm_ContiguousCake597_Approximate_MEM_sperner_path_graph
import Theorems.hex_d3.hex_44.Thm_ContiguousCake597_Approximate_MEM_cake_boundary
import Theorems.hex_e4.hex_e7.Thm_ContiguousCake597_Approximate_MEM_room_answer
import Theorems.hex_d3.hex_71.Thm_ContiguousCake597_Approximate_MEM_eol_instance_tool
import Theorems.hex_15.hex_3c.Thm_ContiguousCake597_Approximate_MEM_md_impl
import Theorems.hex_31.hex_a5.Thm_ContiguousCake597_Approximate_MEM_encCircuit_append_inj
import Theorems.hex_2a.hex_79.Thm_ContiguousCake597_Approximate_MEM_mof_ok

open ContiguousCake597.Approximate ContiguousCake597.Approximate.MEM

theorem solution :
    CardinalMatching.SearchReduces (CakeProblem .binary false) QuasiStrictNE.EndOfLine := by
  classical
  obtain ⟨nb, hS, hP, g, hnb, hSp, hPp, hgp, hpos, hlen, hspec⟩ := md_impl
  obtain ⟨F, hF, hFs⟩ := eol_instance_tool hS hP hSp hPp nb hnb hpos
    (fun s x hx => (hlen s x hx).1) (fun s x hx => (hlen s x hx).2)
  refine ⟨F, g, hF, hgp, ?_⟩
  intro s hs
  obtain ⟨D, p, q, hD, -, ⟨hp, hq⟩, rfl⟩ := hs
  have hn1 : 1 ≤ D.n := hD.1
  obtain ⟨d, hd⟩ : ∃ d, D.n = d + 1 := ⟨D.n - 1, by omega⟩
  set s := encInput .binary D p q with hsdef
  have hvb : ValidBin s D p q := ⟨hD, hp, hq, rfl⟩
  obtain ⟨CS, CP, hFeq, hWS, hWP, hnS, hnP, heval⟩ := hFs s
  obtain ⟨hnbs, hroom, hinj, hS0, hP0, hjunk, hdec⟩ := hspec s D p q d hvb hd
  set M := Mof s
  set W := Wof s
  set lab := cakeLab (d := d) D M
  have hM : 1 ≤ M := Nat.one_le_two_pow
  have hB : Boundary M lab := cake_boundary D hD hd M hM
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
    -- t decodes to a complete room
    have key : ∃ R : Room d, R.Complete M lab ∧ t = encRoom W R := by
      by_cases hz : t = List.replicate (nb s) false
      · exfalso
        subst hz
        rcases hsol with h1 | ⟨-, h2⟩
        · apply h1
          rw [hSe _ zlen, hS0, hPe _ (hroom _ hR0.1).1, (hroom _ hR0.1).2.2.2, hR0.2]
          simp
        · exact h2 rfl
      by_cases hr : ∃ R : Room d, R.Valid M lab ∧ t = encRoom W R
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
    have he : (0 : ℚ) < (p : ℚ) / q := by positivity
    obtain ⟨T, hTc, hTa, hTans⟩ := room_answer D hD hd M hM _ he (mof_ok s D p q hvb) R hRc
    refine ⟨D, p, q, T, hD, by simp, ⟨hp, hq⟩, rfl, ?_, hTans⟩
    change g (pairEnc s (encRoom W R)) = _
    rw [hdec R hRc]
    unfold encAllocation
    congr 1
    · unfold CardinalMatching.encRatVec
      congr 1
      apply List.flatMap_congr
      intro j _
      rw [hTc j]
    · apply List.flatMap_congr
      intro i _
      rw [hTa i]
