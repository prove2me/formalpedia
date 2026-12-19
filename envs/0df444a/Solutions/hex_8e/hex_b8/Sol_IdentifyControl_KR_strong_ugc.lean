-- Prove2me | solution 1 for IdentifyControl.KR.strong_ugc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:50:57.796783+00:00
-- url     : https://prove2.me/submissions/c102856c-7a5b-4c80-b73a-8e420c9d4643

import Theorems.hex_8c.hex_71.Thm_IdentifyControl_KR_ugc_loopless
import Theorems.hex_e8.hex_8c.Thm_IdentifyControl_KR_Cover_cover_yes
import Theorems.hex_61.hex_e3.Thm_IdentifyControl_KR_Cover_cover_no
import Theorems.hex_06.hex_87.Thm_IdentifyControl_KR_Cover_cover_polytime
import Theorems.hex_02.hex_8c.Thm_CookPvsNP_polyTimeComputable_comp

set_option autoImplicit false

open IdentifyControl IdentifyControl.KR IdentifyControl.KR.Cover

namespace SUGC

lemma mem_edgesH (G : UGInst) (ℓ L : ℕ) (e : Fin (nX G ℓ L) × Fin (nX G ℓ L) × Equiv.Perm (Fin G.N)) :
    e ∈ edgesH G ℓ L ↔ ∃ x1 j1 x2 j2, x1 ≠ x2 ∧ htgt G (sl G ℓ L x1 j1) = htgt G (sl G ℓ L x2 j2) ∧
      e = (x1, x2, eperm G ℓ L x1 j1 x2 j2) := by
  simp only [edgesH, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
    cnd, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x1, j1, x2, j2, ⟨h1, h2⟩, rfl⟩; exact ⟨x1, j1, x2, j2, h1, h2, rfl⟩
  · rintro ⟨x1, j1, x2, j2, h1, h2, rfl⟩; exact ⟨x1, j1, x2, j2, ⟨h1, h2⟩, rfl⟩

lemma H_loopless (G : UGInst) (ℓ L : ℕ) : ∀ e ∈ (H G ℓ L).edges, e.1 ≠ e.2.1 := by
  intro e he
  obtain ⟨x1, j1, x2, j2, h1, -, rfl⟩ := (mem_edgesH G ℓ L e).mp he
  exact h1

lemma H_pos (G : UGInst) (ℓ L : ℕ) (hℓ : 1 ≤ ℓ) (hM : 0 < G.edges.length) : 0 < (H G ℓ L).n := by
  show 0 < 2 * G.edges.length * (2 * ℓ * G.edges.length) ^ L
  have : 0 < 2 * ℓ * G.edges.length := by positivity
  positivity

theorem strong_main (hU : UGCLoopless) : StrongUGC := by
  intro η r hη hr t
  set T : ℕ := max t 1 with hT
  have hT1 : 1 ≤ T := le_max_right _ _
  have htT : t ≤ T := le_max_left _ _
  have hT1r : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  set L : ℕ := ⌈8 * (T : ℝ) ^ 2 / r⌉₊ + 2 with hLdef
  set ℓ : ℕ := ⌈2 / r⌉₊ + 1 with hℓdef
  have hL2 : 2 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hℓ1 : 1 ≤ ℓ := by omega
  have hLpos : (0 : ℝ) < L := by have : (2 : ℝ) ≤ L := by exact_mod_cast hL2
                                 linarith
  have hLr : 8 * (T : ℝ) ^ 2 ≤ r * L := by
    have h1 : 8 * (T : ℝ) ^ 2 / r ≤ ⌈8 * (T : ℝ) ^ 2 / r⌉₊ := Nat.le_ceil _
    have h2 : (⌈8 * (T : ℝ) ^ 2 / r⌉₊ : ℝ) ≤ L := by rw [hLdef]; push_cast; linarith
    rw [div_le_iff₀ hr] at h1
    nlinarith
  have hℓr : 2 ≤ r * ℓ := by
    have h1 : 2 / r ≤ ⌈2 / r⌉₊ := Nat.le_ceil _
    have h2 : (⌈2 / r⌉₊ : ℝ) ≤ ℓ := by rw [hℓdef]; push_cast; linarith
    rw [div_le_iff₀ hr] at h1
    nlinarith
  set η' : ℝ := η / (2 * L) with hη'
  set γ' : ℝ := r ^ 2 / (256 * (T : ℝ) ^ 4 * L) with hγ'
  have hη'0 : 0 < η' := by positivity
  have hγ'0 : 0 < γ' := by positivity
  have hγlt : γ' < r ^ 2 / (128 * (T : ℝ) ^ 4 * L) := by
    rw [hγ']
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    have : (0 : ℝ) < (T : ℝ) ^ 4 * L := by positivity
    nlinarith
  obtain ⟨N, hN, hred⟩ := hU η' γ' hη'0 hγ'0
  refine ⟨N, ?_⟩
  intro Sym' _ _ Lang hLang
  obtain ⟨red, hpt, hx⟩ := hred Sym' Lang hLang
  obtain ⟨E, hE, hEspec⟩ := cover_polytime N ℓ L
  refine ⟨fun x => H (red x) ℓ L, ?_, ?_⟩
  · have hfun : (fun x => encS (H (red x) ℓ L)) = E ∘ (fun x => (red x).enc) := by
      funext x
      simp only [Function.comp_apply]
      rw [hEspec (red x) (hx x).1]
    rw [hfun]
    exact CookPvsNP.polyTimeComputable_comp _ _ hpt hE
  · intro x
    obtain ⟨hNx, hMx, hloop, hyes, hno⟩ := hx x
    refine ⟨hNx, H_pos (red x) ℓ L hℓ1 hMx, H_loopless (red x) ℓ L, ?_, ?_⟩
    · intro hxL
      obtain ⟨lab, X', hX', hsat⟩ := cover_yes (red x) ℓ L hℓ1 hL1 (hNx ▸ hN) hMx η' (hyes hxL)
      refine ⟨lab, X', ?_, hsat⟩
      have : 1 - 2 * (L : ℝ) * η' = 1 - η := by rw [hη']; field_simp
      rw [this] at hX'
      exact hX'
    · intro hxL Lt hLt X' hX'
      have hv : (red x).val < r ^ 2 / (128 * (T : ℝ) ^ 4 * L) := lt_of_le_of_lt (hno hxL) hγlt
      exact cover_no (red x) ℓ L T r (hNx ▸ hN) hMx hloop hℓ1 hL2 hT1 hr hℓr hLr hv Lt
        (fun y => le_trans (hLt y) htT) X' hX'

end SUGC

theorem solution (hUGC : UGC) : StrongUGC := SUGC.strong_main (ugc_loopless hUGC)
