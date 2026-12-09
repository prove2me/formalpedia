-- Prove2me | solution 1 for DynBrooks.build_packed_bank_handlers
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:45:12.944402+00:00
-- url     : https://prove2.me/submissions/6b28ca27-624a-4aab-839d-9a3c9f760ca3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_97.hex_56.Thm_DynBrooks_compile_packed_bank_reads
import Theorems.hex_a5.hex_cb.Thm_DynBrooks_build_packed_bank_mutators
import Theorems.hex_3d.hex_8d.Thm_DynBrooks_guarded_packed_page_allocation

open DynBrooks

theorem solution (hcmp : DynApproxIdx.Main.UnsignedCompareSpec)
    (hfetch : SparseFetchSpec) (hput : PackedPutSpec) (hmove : RelocatePageSpec)
    (hrepair : TournamentRepairRAMSpec)
    (hpages : ∀ {w : ℕ} (base banks stride : ℕ)
    (cells : (ℕ × ℕ) →₀ BitVec w) (pages : List ℕ) (c : Config w)
    (aux : ℕ → BitVec w) (live : LiveDirectoryPages cells pages)
    (hstride : 0 < stride) (lanes : 4*banks ≤ stride)
    (capacity : 2*(base+stride*(cells.support.card+1)) < 2^w),
    let d := {c with mem := packedPageMemory base banks stride pages cells c.mem aux}
    BankPayloadView base banks d cells ∧
    DynApproxIdx.Main.usedCells d ≤
      ((base+stride*(cells.support.card+1)+cells.support.card : ℕ) : ℕ∞) ∧
    (∀ a, a%2 = 0 → a < 2*base → d.mem a = c.mem a) ∧
    (∀ key, (d.mem (directorySlot key)).toNat =
      2*stride*pageNumber pages (directorySlot key)))
    (htournament : (∀ i, (tournamentPath i).length ≤ Nat.clog 2 (i+2)) ∧
    ∀ n (keys cache : ℕ → ℕ), TournamentValid n keys cache →
      (0 < n → cache 1 ∈ denseKeys n keys ∧ ∀ k ∈ denseKeys n keys, cache 1 ≤ k) ∧
      (∀ v, TournamentValid (n+1) (insertedKeys n keys v) (insertedCache n keys cache v) ∧
        denseKeys (n+1) (insertedKeys n keys v) = insert v (denseKeys n keys)) ∧
      (∀ i, 0 < i → i ≤ n → Set.InjOn keys (Set.Icc 1 n) →
        TournamentValid (n-1) (erasedKeys n keys i) (erasedCache n keys cache i) ∧
          denseKeys (n-1) (erasedKeys n keys i) = (denseKeys n keys).erase (keys i)))
    (L : BankProgram) (hdirect : L.direct) : Nonempty (PackedBankHandlers L) := by
  obtain ⟨H⟩ := build_packed_bank_mutators hcmp hfetch hput hmove hrepair hpages htournament
    guarded_packed_page_allocation L hdirect
  exact compile_packed_bank_reads hfetch L H
