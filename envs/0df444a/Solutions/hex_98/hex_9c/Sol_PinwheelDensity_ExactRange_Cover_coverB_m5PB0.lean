-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.coverB_m5PB0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:48:24.057135+00:00
-- url     : https://prove2.me/submissions/ab8fe202-7da9-4c47-b38a-c7de82607ac7

import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec
import Definitions.hex_d3.hex_02.Def_PinwheelDensity_ExactRange_Cert_m5PB0_all
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound
import Theorems.hex_0b.hex_6c.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5PB0_all
import Theorems.hex_53.hex_12.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound_gen


section
set_option autoImplicit false

namespace PinwheelDensity.ExactRange.Cover.FS1

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover

def SF1 (Bn Bd : ℕ) (r : List ℚ) : Prop :=
  (r.map fun x => 1 / x).sum ≤ (Bn : ℚ) / Bd + (r.map fun x => 1 / x).getD 1 0 / 2 →
    RatSchedulable r

def dom2 (n Bn Bd : ℕ) (H : Region) : Dom :=
  ⟨n, Nat.add (Nat.mul (Nat.mul 2 Bn) (H.getD 1 (⟨0, 1, false⟩, ⟨0, 1, false⟩)).2.den)
      (Nat.mul Bd (H.getD 1 (⟨0, 1, false⟩, ⟨0, 1, false⟩)).2.num),
    Nat.mul (Nat.mul 2 Bd) (H.getD 1 (⟨0, 1, false⟩, ⟨0, 1, false⟩)).2.den, false⟩

noncomputable def holesOK (n Bn Bd : ℕ) (bt : BT) (hs : List (Region × CTree)) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun p _ ih => checkTree (dom2 n Bn Bd p.1) bt [] p.2 p.1 && ih) hs

theorem map_recip_recip (d : List ℚ) : ((d.map fun x => 1 / x).map fun x => 1 / x) = d := by
  simp [List.map_map]

theorem holesOK_mem (n Bn Bd : ℕ) (bt : BT) (hs : List (Region × CTree))
    (h : holesOK n Bn Bd bt hs = true) :
    ∀ p ∈ hs, checkTree (dom2 n Bn Bd p.1) bt [] p.2 p.1 = true := by
  induction hs with
  | nil => intro p hp; simp at hp
  | cons q t ih =>
    have h' : (checkTree (dom2 n Bn Bd q.1) bt [] q.2 q.1 && holesOK n Bn Bd bt t) = true := h
    simp only [Bool.and_eq_true] at h'
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h'.1
    · exact ih h'.2 p hp

theorem up_le (u : QB) (x : ℚ) (hx0 : 0 < x) (hp : QB.Up u x) :
    x ≤ (u.num : ℚ) / u.den ∧ 0 < u.den := by
  unfold QB.Up at hp
  have hxu : x ≤ (u.num : ℚ) / u.den := by
    split_ifs at hp with hs'
    · exact hp.le
    · exact hp
  refine ⟨hxu, ?_⟩
  rcases Nat.eq_zero_or_pos u.den with h0 | h0
  · rw [h0] at hxu; simp at hxu; linarith
  · exact h0

theorem dom2_mem (n Bn Bd : ℕ) (hBd : 0 < Bd) (H : Region) (d : List ℚ)
    (hm : Dom.Mem ⟨n, Bn, Bd, true⟩ d) (hr : InRegion H d)
    (hh : d.sum ≤ (Bn : ℚ) / Bd + d.getD 1 0 / 2) : (dom2 n Bn Bd H).Mem d := by
  obtain ⟨hl, hs, hpos, _⟩ := hm
  refine ⟨hl, hs, hpos, ?_⟩
  simp only [dom2, Bool.false_eq_true, if_false]
  have hBdQ : (0 : ℚ) < Bd := by exact_mod_cast hBd
  match H, d, hr with
  | [], [], _ => simp only [List.sum_nil]; positivity
  | [p], [x], _ =>
    simp only [List.getD_cons_succ, List.getD_nil] at hh ⊢
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    have : (0 : ℚ) ≤ (2 * Bn * 1 + Bd * 0) / (2 * Bd * 1) := by positivity
    simp at hh ⊢
    have e : (2 * (Bn : ℚ)) / (2 * Bd) = Bn / Bd := by field_simp
    rw [e]; exact hh
  | p0 :: p1 :: H', x0 :: x1 :: d', hr =>
    have hp := (List.forall₂_cons.1 (List.forall₂_cons.1 hr).2).1.2
    have hx : 0 < x1 := hpos x1 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hh ⊢
    set u := p1.2 with hu
    obtain ⟨hxu, hden⟩ := up_le u x1 hx hp
    have hdenQ : (0 : ℚ) < u.den := by exact_mod_cast hden
    have e : ((Nat.add (Nat.mul (Nat.mul 2 Bn) u.den) (Nat.mul Bd u.num) : ℕ) : ℚ) /
        ((Nat.mul (Nat.mul 2 Bd) u.den : ℕ) : ℚ) = (Bn : ℚ) / Bd + ((u.num : ℚ) / u.den) / 2 := by
      simp only [Nat.add_eq, Nat.mul_eq]
      push_cast
      field_simp
    rw [e]
    linarith

theorem holes_cov (n Bn Bd : ℕ) (hBd : 0 < Bd) (bt : BT) (hbt : btOK bt = true)
    (hs : List (Region × CTree)) (h : holesOK n Bn Bd bt hs = true) :
    ∀ H ∈ hs.map Prod.fst, Covered (SF1 Bn Bd) ⟨n, Bn, Bd, true⟩ H := by
  intro H hH
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hH
  have hc := chunk_sound _ bt hbt [] (by simp) p.2 p.1 (holesOK_mem n Bn Bd bt hs h p hp)
  intro d hm hr hh
  rw [map_recip_recip] at hh
  exact hc d (dom2_mem n Bn Bd hBd p.1 d hm hr hh) hr

end PinwheelDensity.ExactRange.Cover.FS1

namespace PinwheelDensity.ExactRange.Cover.Bal

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover

def SB (r : List ℚ) : Prop :=
  (r.map fun x => 1 / x).headD 0 < 2 * (r.map fun x => 1 / x).getD 8 0 → RatSchedulable r

def vac (H : Region) : Bool :=
  Nat.blt 0 (H.headD (⟨0, 1, false⟩, ⟨0, 1, false⟩)).1.den &&
  Nat.blt 0 (H.getD 8 (⟨0, 1, false⟩, ⟨0, 1, false⟩)).2.den &&
  Nat.ble (Nat.mul (Nat.mul 2 (H.getD 8 (⟨0, 1, false⟩, ⟨0, 1, false⟩)).2.num)
      (H.headD (⟨0, 1, false⟩, ⟨0, 1, false⟩)).1.den)
    (Nat.mul (H.headD (⟨0, 1, false⟩, ⟨0, 1, false⟩)).1.num
      (H.getD 8 (⟨0, 1, false⟩, ⟨0, 1, false⟩)).2.den)

theorem lo_le (u : QB) (x : ℚ) (hp : QB.Lo u x) : (u.num : ℚ) / u.den ≤ x := by
  unfold QB.Lo at hp
  split_ifs at hp
  · exact hp.le
  · exact hp

theorem vac_cov (D : Dom) (H : Region) (h : vac H = true) : Covered SB D H := by
  intro d hm hr hb
  exfalso
  have hpos := hm.2.2.1
  simp only [List.map_map] at hb
  have e : ((fun x : ℚ => 1 / x) ∘ fun x : ℚ => 1 / x) = id := by funext x; simp
  rw [e, List.map_id] at hb
  have hlen := hr.length_eq
  unfold vac at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨hd1, hd2⟩, hle⟩ := h
  by_cases h9 : 9 ≤ d.length
  · have g0 : d.headD 0 = d[0] := by
      cases d with
      | nil => simp at h9
      | cons a t => simp
    have g8 : d.getD 8 0 = d[8] := List.getD_eq_getElem _ _ (by omega)
    have h0' : 0 < H.length := by omega
    have h8' : 8 < H.length := by omega
    have k0 : H.headD (⟨0, 1, false⟩, ⟨0, 1, false⟩) = H[0] := by
      cases H with
      | nil => simp at h0'
      | cons a t => simp
    have k8 : H.getD 8 (⟨0, 1, false⟩, ⟨0, 1, false⟩) = H[8] := List.getD_eq_getElem _ _ h8'
    simp only [k0, k8, Nat.mul_eq] at hd1 hd2 hle
    rw [g0, g8] at hb
    unfold InRegion at hr
    rw [List.forall₂_iff_get] at hr
    have r0 := (hr.2 0 h0' (by omega)).1
    have r8 := (hr.2 8 h8' (by omega)).2
    simp only [List.get_eq_getElem] at r0 r8
    have a0 := lo_le _ _ r0
    have a8 : d[8] ≤ ((H[8]).2.num : ℚ) / (H[8]).2.den := by
      unfold QB.Up at r8; split_ifs at r8
      · exact r8.le
      · exact r8
    have hd1Q : (0 : ℚ) < (H[0]).1.den := by exact_mod_cast hd1
    have hd2Q : (0 : ℚ) < (H[8]).2.den := by exact_mod_cast hd2
    have hleQ : (2 * ((H[8]).2.num : ℚ)) * (H[0]).1.den ≤ ((H[0]).1.num : ℚ) * (H[8]).2.den := by
      exact_mod_cast hle
    have k : 2 * (((H[8]).2.num : ℚ) / (H[8]).2.den) ≤ ((H[0]).1.num : ℚ) / (H[0]).1.den := by
      rw [mul_div_assoc', div_le_div_iff₀ hd2Q hd1Q]
      linarith
    linarith
  · have g8 : d.getD 8 0 = 0 := by
      rw [List.getD_eq_default]; omega
    rw [g8, mul_zero] at hb
    cases d with
    | nil => simp at hb
    | cons a t =>
      simp only [List.headD_cons] at hb
      have := hpos a (by simp)
      linarith

theorem vac_all (D : Dom) (hs : List Region) (h : hs.all vac = true) : ∀ H ∈ hs, Covered SB D H := by
  intro H hH
  exact vac_cov D H (List.all_eq_true.1 h H hH)

end PinwheelDensity.ExactRange.Cover.Bal
end


set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace PinwheelDensity.ExactRange.Cover.Bal

def vacHoles_m5PB0 : List Region :=
  []

end PinwheelDensity.ExactRange.Cover.Bal

namespace PinwheelDensity.ExactRange.Cover

def chHoles_m5PB0 : List Region :=
  []

end PinwheelDensity.ExactRange.Cover

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered (fun r : List ℚ => (r.map fun x => 1 / x).headD 0 < 2 * (r.map fun x => 1 / x).getD 8 0 → RatSchedulable r)
    ⟨10, 13, 15, true⟩
    [(⟨0, 1, true⟩, ⟨1, 10, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩)] := by
  refine chunk_sound_gen Bal.SB (fun r h _ => h) _ certM5PB0All certOK_m5PB0_all (Bal.vacHoles_m5PB0 ++ chHoles_m5PB0) ?_
    (bx 0)
    _ (by decide +kernel)
  intro H hH
  rcases List.mem_append.1 hH with h | h
  · exact Bal.vac_all _ Bal.vacHoles_m5PB0 (by decide +kernel) H h
  · simp [chHoles_m5PB0] at h
