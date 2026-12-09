-- Prove2me | solution 1 for DynBrooks.build_packed_bank_mutators
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:21:06.189006+00:00
-- url     : https://prove2.me/submissions/ae0935e8-cb14-4f86-a937-b5952aeeb869
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_7c.hex_c3.Thm_DynBrooks_compile_shared_bank_mutations
import Theorems.hex_d4.hex_c3.Thm_DynBrooks_build_shared_word_write_kernel
import Theorems.hex_89.hex_38.Thm_DynBrooks_shared_page_tournament_minima
import Theorems.hex_4f.hex_a4.Thm_DynBrooks_shared_bank_storage_representation
import Theorems.hex_c1.hex_d7.Thm_DynBrooks_overwrite_shared_bank_cell
import Theorems.hex_a9.hex_ba.Thm_DynBrooks_reclaim_packed_page

open DynBrooks

theorem solution (hcmp : DynApproxIdx.Main.UnsignedCompareSpec)
    (hfetch : SparseFetchSpec) (hput : PackedPutSpec) (hmove : RelocatePageSpec)
    (hrepair : TournamentRepairRAMSpec)
    (_hpages : ∀ {w : ℕ} (base banks stride : ℕ)
    (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (c : Config w)
    (aux : ℕ → BitVec w) (_live : LiveDirectoryPages cells pages)
    (_hstride : 0 < stride) (_lanes : 4*banks ≤ stride)
    (_capacity : 2*(base+stride*(cells.support.card+1)) < 2^w),
    let d := {c with mem := packedPageMemory base banks stride pages cells c.mem aux}
    BankPayloadView base banks d cells ∧
    DynApproxIdx.Main.usedCells d ≤
      ((base+stride*(cells.support.card+1)+cells.support.card : ℕ) : ℕ∞) ∧
    (∀ a, a%2 = 0 → a < 2*base → d.mem a = c.mem a) ∧
    (∀ key, (d.mem (directorySlot key)).toNat =
      2*stride*pageNumber pages (directorySlot key)))
    (_htournament : (∀ i, (tournamentPath i).length ≤ Nat.clog 2 (i+2)) ∧
    ∀ n (keys cache : ℕ → ℕ), TournamentValid n keys cache →
      (0 < n → cache 1 ∈ denseKeys n keys ∧ ∀ k ∈ denseKeys n keys, cache 1 ≤ k) ∧
      (∀ v, TournamentValid (n+1) (insertedKeys n keys v) (insertedCache n keys cache v) ∧
        denseKeys (n+1) (insertedKeys n keys v) = insert v (denseKeys n keys)) ∧
      (∀ i, 0 < i → i ≤ n → Set.InjOn keys (Set.Icc 1 n) →
        TournamentValid (n-1) (erasedKeys n keys i) (erasedCache n keys cache i) ∧
          denseKeys (n-1) (erasedKeys n keys i) = (denseKeys n keys).erase (keys i)))
    (hopen : PackedPageAllocationSpec)
    (L : BankProgram) (_hdirect : L.direct) : Nonempty (PackedBankMutators L) := by
  have rows := shared_page_tournament_minima
  have storage := shared_bank_storage_representation rows
  have overwrite := overwrite_shared_bank_cell hput storage
  have close := reclaim_packed_page hmove
  have raw := build_shared_word_write_kernel hcmp hfetch hput hmove hrepair hopen close rows storage overwrite
  exact compile_shared_bank_mutations storage raw L
