-- Prove2me | solution 1 for SecondBestMatch.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:26:22.602687+00:00
-- url     : https://prove2.me/submissions/bf6a0096-11c5-4a6c-8f21-7a1480c1a460

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Definitions.hex_34.hex_48.Def_SecondBestMatch_firstBestGFT
import Definitions.hex_7c.hex_ed.Def_SecondBestMatch_secondBest
import Theorems.hex_fb.hex_36.Thm_SecondBestMatch_lemma_C_1
import Theorems.hex_2d.hex_91.Thm_SecondBestMatch_lemma_C_2
import Theorems.hex_cf.hex_a9.Thm_SecondBestMatch_sb_wellposed
import Theorems.hex_35.hex_c4.Thm_SecondBestMatch_roundedMarket_finiteSupport

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.P31

theorem sb_ge_of_feasible {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : IsUnitMarket m) (A : Mechanism B S) (hA : IsSBFeasible m A) :
    ordGFT m A.alloc ≤ secondBest m := by
  apply le_csSup
  · refine ⟨(m.edges.card : ℝ), ?_⟩
    rintro g ⟨A', hA', rfl⟩
    exact (sb_wellposed m hm).2 A' hA'
  · exact ⟨A, hA, rfl⟩

theorem sb_nonneg {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : IsUnitMarket m) : 0 ≤ secondBest m := by
  obtain ⟨A, hA, h0⟩ := (sb_wellposed m hm).1
  rw [← h0]; exact sb_ge_of_feasible m hm A hA

theorem sb_rounded_le {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) (hn : 1 ≤ n) :
    secondBest (roundedMarket m n) ≤ secondBest m := by
  have hmn := (roundedMarket_finiteSupport m hm n).1
  apply csSup_le
  · obtain ⟨A, hA, -⟩ := (sb_wellposed _ hmn).1
    exact ⟨_, A, hA, rfl⟩
  · rintro g ⟨A, hA, rfl⟩
    obtain ⟨A', hA', hle⟩ := lemma_C_2 m hm n hn A hA
    exact hle.trans (sb_ge_of_feasible m hm A' hA')

/-- If `β FB(ℐ_n) ≤ SB(m)` for all `n ≥ 1`, then `β FB ≤ SB`. -/
theorem limit_step {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : IsUnitMarket m) (β : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → β * firstBestGFT (roundedMarket m n) ≤ secondBest m) :
    β * firstBestGFT m ≤ secondBest m := by
  have hlim : Tendsto (fun n : ℕ => β * firstBestGFT (roundedMarket m n)) atTop
      (𝓝 (β * firstBestGFT m)) := ((lemma_C_1 m hm).2).const_mul _
  exact le_of_tendsto hlim (eventually_atTop.2 ⟨1, h⟩)

end SecondBestMatch.P31

open SecondBestMatch SecondBestMatch.P31 in
theorem solution :
    (∀ β : ℝ, β ∈ Icc (0 : ℝ) 1 →
      (∀ (B' S' : Type) [Fintype B'] [Fintype S'] [DecidableEq B'] [DecidableEq S']
          (m' : Market B' S'), IsUnitMarket m' → IsFiniteSupportMarket m' →
            β * firstBestGFT m' ≤ secondBest m') →
      ∀ (B S : Type) [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S] (m : Market B S),
        IsUnitMarket m → β * firstBestGFT m ≤ secondBest m) ∧
    sInf {r : ℝ | ∃ (n k : ℕ) (m : Market (Fin n) (Fin k)),
        IsUnitMarket m ∧ 0 < firstBestGFT m ∧ r = secondBest m / firstBestGFT m} =
      sInf {r : ℝ | ∃ (n k : ℕ) (m : Market (Fin n) (Fin k)),
        IsUnitMarket m ∧ IsFiniteSupportMarket m ∧ 0 < firstBestGFT m ∧
          r = secondBest m / firstBestGFT m} := by
  refine ⟨?_, ?_⟩
  · intro β _ hfin B S _ _ _ _ m hm
    refine limit_step m hm β fun n hn => ?_
    have hfs := roundedMarket_finiteSupport m hm n
    exact (hfin B S (roundedMarket m n) hfs.1 hfs.2).trans (sb_rounded_le m hm n hn)
  · set L := {r : ℝ | ∃ (n k : ℕ) (m : Market (Fin n) (Fin k)),
        IsUnitMarket m ∧ 0 < firstBestGFT m ∧ r = secondBest m / firstBestGFT m} with hL
    set R := {r : ℝ | ∃ (n k : ℕ) (m : Market (Fin n) (Fin k)),
        IsUnitMarket m ∧ IsFiniteSupportMarket m ∧ 0 < firstBestGFT m ∧
          r = secondBest m / firstBestGFT m} with hR
    have hRL : R ⊆ L := by
      rintro r ⟨n, k, m, hm, -, hfb, rfl⟩
      exact ⟨n, k, m, hm, hfb, rfl⟩
    have hLb : BddBelow L := by
      refine ⟨0, ?_⟩
      rintro r ⟨n, k, m, hm, hfb, rfl⟩
      exact div_nonneg (sb_nonneg m hm) hfb.le
    rcases Set.eq_empty_or_nonempty L with hLe | hLne
    · have hRe : R = ∅ := Set.eq_empty_of_subset_empty (hLe ▸ hRL)
      rw [hLe, hRe]
    · -- R is nonempty: round an element of L
      have hLne' := hLne
      obtain ⟨r0, n0, k0, m0, hm0, hfb0, -⟩ := hLne
      have hRne : R.Nonempty := by
        have hlim := (lemma_C_1 m0 hm0).2
        have hev : ∀ᶠ n in atTop, 0 < firstBestGFT (roundedMarket m0 n) :=
          hlim.eventually (lt_mem_nhds hfb0)
        obtain ⟨n, hn⟩ := (hev.and (eventually_ge_atTop 1)).exists
        have hfs := roundedMarket_finiteSupport m0 hm0 n
        exact ⟨_, n0, k0, roundedMarket m0 n, hfs.1, hfs.2, hn.1, rfl⟩
      have hRb : BddBelow R := hLb.mono hRL
      have hβ0 : 0 ≤ sInf R := le_csInf hRne (by
        rintro r ⟨n, k, m, hm, -, hfb, rfl⟩
        exact div_nonneg (sb_nonneg m hm) hfb.le)
      apply le_antisymm
      · exact csInf_le_csInf hLb hRne hRL
      · apply le_csInf hLne'
        rintro r ⟨n, k, m, hm, hfb, rfl⟩
        rw [le_div_iff₀ hfb]
        refine limit_step m hm (sInf R) fun j hj => ?_
        have hfs := roundedMarket_finiteSupport m hm j
        rcases le_or_gt (firstBestGFT (roundedMarket m j)) 0 with hle | hpos
        · exact (mul_nonpos_of_nonneg_of_nonpos hβ0 hle).trans (sb_nonneg m hm)
        · have hmem : secondBest (roundedMarket m j) / firstBestGFT (roundedMarket m j) ∈ R :=
            ⟨n, k, roundedMarket m j, hfs.1, hfs.2, hpos, rfl⟩
          have h1 := csInf_le hRb hmem
          rw [le_div_iff₀ hpos] at h1
          exact h1.trans (sb_rounded_le m hm j hj)
