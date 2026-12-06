-- Prove2me | solution 1 for ssc_ham_boundary_check
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:37.380559+00:00
-- url     : https://prove2.me/submissions/b6568f2c-ad33-4338-9a7e-2d582d1a22f6

import Definitions.hex_31.hex_0d.Def_SscHamDecision
import Theorems.hex_e5.hex_17.Thm_ssc_ham_boundary_certificate
import Theorems.hex_7f.hex_4c.Thm_ssc_ham_empty_representative
import Theorems.hex_ac.hex_82.Thm_ssc_ham_color_test
open Ssc Ssc.HamCuts

private theorem validOK {m n : ℕ} (src dst : Fin m → Fin n) (G T : Finset (Fin m)) :
    validBits src dst G T=true ↔ Valid src dst G T := by simp [validBits,Valid,Finset.card_image_iff]

theorem solution {m n : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G S : Finset (Fin m)) :
    boundaryCheck src dst G S=true ↔ BoundaryMinimum src dst root G S := by
  classical
  unfold boundaryCheck
  split
  next live =>
    let U := terminals src dst S
    let a : U := ⟨U.min' live,U.min'_mem live⟩
    rw [ssc_ham_boundary_certificate src dst root G S a]
    simp only [Bool.and_eq_true,decide_eq_true_eq,validOK]
    exact and_congr_right fun v=>exists_congr (fun c=>ssc_ham_color_test src dst G S v a c)
  next no =>
    have empty : S=∅ := by
      by_contra h
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
      exact no ⟨src i,Finset.mem_union_left _ (Finset.mem_image_of_mem src hi)⟩
    subst S
    simp [ssc_ham_empty_representative src dst root G]
