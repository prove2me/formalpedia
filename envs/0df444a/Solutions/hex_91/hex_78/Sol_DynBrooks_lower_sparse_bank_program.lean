-- Prove2me | solution 1 for DynBrooks.lower_sparse_bank_program
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T14:27:47.979751+00:00
-- url     : https://prove2.me/submissions/5111e2c2-ea4a-40a3-aebe-ebe4a1755b73
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_df.hex_b5.Thm_DynBrooks_compile_packed_bank_steps
import Theorems.hex_20.hex_41.Thm_DynBrooks_bank_step_encoding_online
import Theorems.hex_47.hex_6f.Thm_DynBrooks_sparse_directory_fetch
import Definitions.hex_9b.hex_ad.Def_DynApproxIdx_Main_RetirementSweep

open DynBrooks

theorem solution (hcmp : DynApproxIdx.Main.UnsignedCompareSpec)
    (_herase : DynApproxIdx.Main.EraseBlockSpec) (L : BankProgram) (hdirect : L.direct) :
    ∃ (P : Program) (C : ℝ) (E w₀ : ℕ), 0 ≤ C ∧ ∀ w : ℕ, w₀ ≤ w →
      ∀ (ω : ℕ → BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ),
      (∀ out, DynApproxIdx.Main.opOutput P ω inp ops j = some out →
        bankOutput L ω inp ops j = some out) ∧
      ∀ (T S : ℝ) (h : ℕ),
        BankTrace L ω inp ops j (fun _ z => E+(E+1)*(z+1) < 2^(w-1)) →
        BankTrace L ω inp ops j (fun i z => i = j → Nat.clog 2 (z+2) ≤ h) →
        BankWithin L ω inp ops j T S →
        DynApproxIdx.Main.WithinBounds P ω inp ops j
          (C * ((h:ℝ)+1)^2 * (1+T)) (C * (1+S)) := by
  obtain ⟨P,C,E,w₀,hC,enc⟩ := compile_packed_bank_steps hcmp sparse_directory_fetch L hdirect
  exact ⟨P,C,E,w₀,hC,fun w hw =>
    bank_step_encoding_online L P E C w hC (Classical.choice (enc w hw))⟩
