-- Prove2me | solution 1 for KColoringFaster.ListBootstrap.seed_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:43:51.94244+00:00
-- url     : https://prove2.me/submissions/99ada756-2236-462e-ac51-d94751d5482c

import Mathlib
import Definitions.hex_7e.hex_6b.Def_KCF_L31_J
import Definitions.hex_06.hex_12.Def_KCF_PT_E
import Definitions.hex_6b.hex_32.Def_KCF_Enc

section
open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

def SRCH (d C CP n0 : ℕ) (P : Program) : PS :=
  .seq (.st (.seq (SETUP d C CP) INIT)) (.seq (.ite (.c n0) (.v 40) (VLOOP P) (.st BF)) (.st FIN))

theorem setup_init_ht (cx : Ctx) (d C : ℕ) (hC : 1 ≤ C) (hE : cx.E = C * (bitSize cx.x + 1) ^ d)
    (hWs : C * (bitSize cx.x + 1) ^ d + bitSize cx.x + CPof cx.P + 10 ≤ cx.W)
    (hRoom : Room cx) (hR4 : cx.R = 4 * cx.L) (σ0 : ℕ → ℤ) (hP : PreS cx.x σ0) :
    SHT cx.W (.seq (SETUP d C (CPof cx.P)) INIT) (· = σ0) (IP cx)
      (CSETUP cx.L (bitSize cx.x) d (C * (bitSize cx.x + 1) ^ d) + INIT.cost) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hs := setup_ht (x := cx.x) (σ0 := σ0) (W := cx.W) d C (CPof cx.P) hP hL1 hC hWs
  refine SHT.seq (R := fun σ => PreS cx.x σ ∧ σ 42 = cx.ST) (hs.mono (fun _ h => h) ?_ le_rfl)
    (SHT.of_forall' fun σ h => init_ht cx σ hRoom hR4 h)
  rintro σ ⟨hfr, h42⟩
  have hLx : cx.x.length = cx.L := rfl
  have hiB : inBase cx.L = cx.inB := rfl
  unfold PreS at hP ⊢
  simp only [hLx, hiB] at hP ⊢
  obtain ⟨p16, p17, p18, pin, pz⟩ := hP
  refine ⟨⟨by rw [hfr 16 (by norm_num) (by norm_num)]; exact p16,
    by rw [hfr 17 (by norm_num) (by norm_num)]; exact p17,
    by rw [hfr 18 (by norm_num) (by norm_num)]; exact p18,
    fun j hj => by rw [hfr _ (by omega) (Or.inr (by omega))]; exact pin j hj,
    fun a ha => by rw [hfr _ (by omega) (Or.inr (by omega))]; exact pz a ha⟩, ?_⟩
  rw [h42]
  simp only [Ctx.ST, hE, hLx]

theorem search_ht (cx : Ctx) (d C n0 : ℕ) (hC : 1 ≤ C) (hn0 : 1 ≤ n0)
    (hE : cx.E = C * (bitSize cx.x + 1) ^ d)
    (hWs : C * (bitSize cx.x + 1) ^ d + bitSize cx.x + CPof cx.P + 10 ≤ cx.W)
    (hRoom : Room cx) (hR4 : cx.R = 4 * cx.L) (hn0W : n0 < 2 ^ cx.W)
    (Bi : ℕ) (e δ : ℝ) (he : 0 ≤ e) (hδ0 : 0 ≤ δ)
    (hδ : n0 ≤ cx.I.n → (1 / 2 : ℝ) ^ cx.R * (1 + 3 * e) ^ cx.R ≤ δ)
    (hO : n0 ≤ cx.I.n → OracleOK cx Bi e) (hB : cx.I.n < n0 → BRoom cx) :
    PSHT cx.W (SRCH d C (CPof cx.P) n0 cx.P) (PreS cx.x)
      (fun σ => ∃ out : List ℤ, out.length ≤ cx.L ∧ PostS cx.W out σ)
      (goodPot cx.W (IsColoringOutput cx.I))
      (fun _ => (if ListColorable cx.I then 1 else 0) - δ * cx.L)
      (0 + ((if n0 ≤ cx.I.n then cx.I.n * (cx.L * (cx.R * Bi)) else 0) + 0))
      (CSETUP cx.L (bitSize cx.x) d (C * (bitSize cx.x + 1) ^ d) + INIT.cost +
        ((Ex.size (.c n0) + Ex.size (.v 40) +
          ((if n0 ≤ cx.I.n then forCost cx.I.n (Ex.size (.v 40)) (VBc cx Bi) else 0) +
            (if n0 ≤ cx.I.n then 0 else BFc cx) + 2)) + FIN.cost)) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hLn : cx.I.n ≤ cx.L := by have := Nat.le_mul_self cx.I.n; omega
  have hs1 : PSHT cx.W (.st (.seq (SETUP d C (CPof cx.P)) INIT)) (PreS cx.x) (IP cx)
      (fun _ => (if ListColorable cx.I then 1 else 0) - δ * cx.L)
      (fun _ => (if ListColorable cx.I then 1 else 0) - δ * cx.L) 0
      (CSETUP cx.L (bitSize cx.x) d (C * (bitSize cx.x + 1) ^ d) + INIT.cost) :=
    PSHT.st (fun σ0 hP => (setup_init_ht cx d C hC hE hWs hRoom hR4 σ0 hP).mono (fun _ h => h)
      (fun σ h => ⟨h, le_rfl⟩) le_rfl) (Inv16.const _) (Inv16.const _)
  have hite : PSHT cx.W (.ite (.c n0) (.v 40) (VLOOP cx.P) (.st BF)) (IP cx)
      (fun σ => σ 18 = cx.OB ∧ σ 40 = cx.I.n) (gF cx)
      (fun _ => (if ListColorable cx.I then 1 else 0) - δ * cx.L)
      (if n0 ≤ cx.I.n then cx.I.n * (cx.L * (cx.R * Bi)) else 0)
      (Ex.size (.c n0) + Ex.size (.v 40) +
          ((if n0 ≤ cx.I.n then forCost cx.I.n (Ex.size (.v 40)) (VBc cx Bi) else 0) +
            (if n0 ≤ cx.I.n then 0 else BFc cx) + 2)) := by
    apply PSHT.ite (Inv16.const _) (by simp [Ex.depth]) (by simp [Ex.depth])
    · intro σ _
      simp only [Ex.ok]
      exact ⟨by simpa using hn0W, by norm_num⟩
    · by_cases hn : n0 ≤ cx.I.n
      · simp only [if_pos hn]
        refine (vloop_ht cx Bi e δ he (hδ hn) (hO hn) hRoom).mono (fun σ h => h.1.vi (by omega))
          (fun σ h => ⟨h.1.sb.h18, h.1.sb.h40⟩) (hV_inv16 _ _ _) (gF_inv16 cx) (hV_inv16 _ _ _)
          (Inv16.const _) (fun σ h => hV_le_gF cx δ hδ0 σ h.1) ?_ le_rfl le_rfl
        rintro σ ⟨hI, -⟩
        unfold hV GoodV
        rw [hI.h77, hI.h78, fixI_zero]
        simp
      · apply PSHT.of_forall
        rintro σ0 ⟨hI, hle⟩
        exfalso
        simp only [Ex.eval, hI.h40] at hle
        exact hn (by exact_mod_cast hle)
    · by_cases hn : n0 ≤ cx.I.n
      · apply PSHT.of_forall
        rintro σ0 ⟨hI, hle⟩
        exfalso
        simp only [Ex.eval, hI.h40] at hle
        exact hle (by exact_mod_cast hn)
      · simp only [if_neg hn]
        apply PSHT.st _ (gF_inv16 cx) (Inv16.const _)
        rintro σ0 ⟨hI, -⟩
        refine (bf_ht cx σ0 hI.bs (hB (by omega))).mono (fun _ h => h) ?_ le_rfl
        rintro σ ⟨hbs, -, h69, hcol⟩
        refine ⟨⟨hbs.h18, hbs.h40⟩, ?_⟩
        have hδL : 0 ≤ δ * cx.L := by positivity
        unfold gF
        by_cases hc : ListColorable cx.I
        · rw [if_pos hc, if_pos (h69 (hcol hc))]; linarith
        · rw [if_neg hc]; split_ifs <;> linarith
  exact PSHT.seq hs1 (PSHT.seq hite (fin_psht cx hRoom))

end KColoringFaster.ListBootstrap.L31
end

section
open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

theorem fc_pow (M Y a k N S Tb : ℕ) (hM : 64 ≤ M) (hY : 1 ≤ Y) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hN : N ≤ M ^ a) (hS : S ≤ M) (hT : Tb ≤ M ^ k * Y) : forCost N S Tb ≤ M ^ (a + k + 1) * Y := by
  obtain ⟨A, hA⟩ : ∃ A, A = M ^ a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = M ^ k * Y := ⟨_, rfl⟩
  have hA1 : M ≤ A := by rw [hA]; exact Nat.le_self_pow (by omega) M
  have hB1 : M ≤ B := by
    rw [hB]; exact (Nat.le_self_pow (by omega) M).trans (Nat.le_mul_of_pos_right _ (by omega))
  have e : M ^ (a + k + 1) * Y = A * B * M := by rw [hA, hB]; ring
  rw [e]
  unfold forCost
  have h1 : N * (Tb + 4 + (1 + (S + 2)) + 2) ≤ A * (B + M + 9) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : A * (B + M + 9) = A * B + A * M + 9 * A := by ring
  have h3 : 64 * (A * B) ≤ A * B * M := by rw [mul_comm 64]; exact Nat.mul_le_mul_left _ hM
  have h4 : A * M ≤ A * B := Nat.mul_le_mul_left _ hB1
  have h5 : M * M ≤ A * M := Nat.mul_le_mul_right _ hA1
  have h6 : 64 * M ≤ M * M := Nat.mul_le_mul_right _ hM
  have h7 : A * 64 ≤ A * M := Nat.mul_le_mul_left _ hM
  omega

theorem fc_pow' (M Y a k e N S Tb : ℕ) (hM : 64 ≤ M) (hY : 1 ≤ Y) (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hN : N ≤ M ^ a) (hS : S ≤ M) (hT : Tb ≤ M ^ k * Y) (he : a + k + 1 = e := by omega) :
    forCost N S Tb ≤ M ^ e * Y :=
  he ▸ fc_pow M Y a k N S Tb hM hY ha hk hN hS hT

theorem pw_step (M Y k : ℕ) (hM : 64 ≤ M) : 64 * (M ^ k * Y) ≤ M ^ (k + 1) * Y := by
  rw [pow_succ, mul_comm (M ^ k) M, mul_assoc, mul_comm M, mul_assoc]
  exact Nat.mul_le_mul_right _ hM |>.trans_eq (by ring)

theorem pw_mono (M Y k k' : ℕ) (hM : 1 ≤ M) (h : k ≤ k') : M ^ k * Y ≤ M ^ k' * Y :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM h)

theorem pw_M (M Y k : ℕ) (hM : 1 ≤ M) (hY : 1 ≤ Y) (hk : 1 ≤ k) : M ≤ M ^ k * Y :=
  (Nat.le_self_pow (by omega) M).trans (Nat.le_mul_of_pos_right _ (by omega))

set_option maxHeartbeats 1000000 in
theorem cost_bound (cx : Ctx) (d C n0 Bi M : ℕ)
    (hM : M = 4 * bitSize cx.x + (3 * cx.P.length + C + d + 200)) (hR4 : cx.R = 4 * cx.L)
    (hn0 : 1 ≤ n0) :
    proCost cx.L + 3 +
      (CSETUP cx.L (bitSize cx.x) d (C * (bitSize cx.x + 1) ^ d) + INIT.cost +
        ((Ex.size (.c n0) + Ex.size (.v 40) +
          ((if n0 ≤ cx.I.n then forCost cx.I.n (Ex.size (.v 40)) (VBc cx Bi) else 0) +
            (if n0 ≤ cx.I.n then 0 else BFc cx) + 2)) + FIN.cost)) + emCost cx.L ≤
      M ^ (d + n0 + 30) * (Bi + 1) ∧
    0 + ((if n0 ≤ cx.I.n then cx.I.n * (cx.L * (cx.R * Bi)) else 0) + 0) ≤
      M ^ (d + n0 + 30) * (Bi + 1) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hLb : cx.L ≤ bitSize cx.x := length_le_bitSize cx.x
  have hnL : cx.I.n ≤ cx.L := by have := Nat.le_mul_self cx.I.n; omega
  obtain ⟨b, hb⟩ : ∃ b, b = bitSize cx.x := ⟨_, rfl⟩
  rw [← hb] at hM hLb ⊢
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = Bi + 1 := ⟨_, rfl⟩
  rw [← hYd]
  have hY : 1 ≤ Y := by omega
  have hM64 : 64 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hp : ∀ k k', k + 1 = k' → 64 * (M ^ k * Y) ≤ M ^ k' * Y := fun k k' h => h ▸ pw_step M Y k hM64
  have hm : ∀ k, 1 ≤ k → M ≤ M ^ k * Y := fun k hk => pw_M M Y k hM1 hY hk
  have hmo : ∀ k k', k ≤ k' → M ^ k * Y ≤ M ^ k' * Y := fun k k' h => pw_mono M Y k k' hM1 h
  have hM1' : ∀ z, z ≤ M → z ≤ M ^ 1 := fun z h => by simpa using h
  have hc : ∀ z, z ≤ 64 → z ≤ M ^ 1 * Y := fun z h => by have := hm 1 le_rfl; omega

  have cRPO : CRPO cx.L ≤ M ^ 4 * Y := by
    unfold CRPO
    have := fc_pow' M Y 1 1 3 cx.L 3 RPC.cost hM64 hY le_rfl le_rfl (hM1' _ (by omega)) (by omega)
      (hc _ (by rw [show RPC.cost = 14 from rfl]; norm_num))
    have := hp 3 4 rfl; have := hm 3 (by norm_num); omega
  have cRPU : CRPU cx.L ≤ M ^ 5 * Y := by
    unfold CRPU; rw [show RPV.cost = 18 from rfl]; have := hp 4 5 rfl; have := hm 4 (by norm_num); omega
  have cREPL : CREPL cx.I.n cx.L ≤ M ^ 8 * Y := by
    unfold CREPL
    have hn1 : cx.I.n + 1 ≤ M := by omega
    have h1 := fc_pow' M Y 2 1 4 (1 + cx.I.n * cx.I.n) 5 RP1.cost hM64 hY (by norm_num) le_rfl
      (by rw [pow_two]; nlinarith [Nat.mul_le_mul hn1 hn1]) (by omega)
      (hc _ (by rw [show RP1.cost = 10 from rfl]; norm_num))
    have h2 := fc_pow' M Y 1 5 7 cx.I.n 1 (CRPU cx.L) hM64 hY le_rfl (by norm_num) (hM1' _ (by omega))
      (by omega) cRPU
    have := hmo 4 7 (by norm_num); have := hp 7 8 rfl; have := hm 7 (by norm_num); omega

  have hPY : (3 * cx.P.length + 40) * Y ≤ M ^ 8 * Y :=
    (Nat.mul_le_mul_right _ (show 3 * cx.P.length + 40 ≤ M by omega)).trans
      (by have := hmo 1 8 (by norm_num); simpa using this)
  have cTB : TBc cx Bi ≤ M ^ 9 * Y := by
    unfold TBc; rw [show TRPOST.cost = 28 from rfl, ← hYd]
    have := hp 8 9 rfl; have := hm 8 (by norm_num); omega
  have cTP : TPc cx ≤ M ^ 9 * Y := by
    unfold TPc; have := hp 8 9 rfl; have := hm 8 (by norm_num); omega
  have cTEST : CTEST cx Bi ≤ M ^ 12 * Y := by
    unfold CTEST; rw [show TPRE.cost = 13 from rfl]
    have h1 := fc_pow' M Y 1 9 11 cx.R (Ex.size (.v 41)) (TBc cx Bi) hM64 hY le_rfl (by norm_num)
      (hM1' _ (by omega)) (by simp [Ex.size]; omega) cTB
    have := hmo 9 11 (by norm_num); have := hp 11 12 rfl; have := hm 11 (by norm_num); omega
  have cVB : VBc cx Bi ≤ M ^ 16 * Y := by
    unfold VBc; rw [show VPRE.cost = 5 from rfl, show VPOST.cost = 12 from rfl]
    have h0 : 1 + 1 + (CTEST cx Bi + 0 + 2) ≤ M ^ 13 * Y := by
      have := hp 12 13 rfl; have := hm 12 (by norm_num); omega
    have h1 := fc_pow' M Y 1 13 15 cx.L (Ex.size (.v 48)) _ hM64 hY le_rfl (by norm_num)
      (hM1' _ (by omega)) (by simp [Ex.size]; omega) h0
    have := hp 15 16 rfl; have := hm 15 (by norm_num); omega
  have cVL : forCost cx.I.n (Ex.size (.v 40)) (VBc cx Bi) ≤ M ^ 18 * Y :=
    fc_pow' M Y 1 16 18 cx.I.n _ _ hM64 hY le_rfl (by norm_num) (hM1' _ (by omega))
      (by simp [Ex.size]; omega) cVB

  have cCHK : CHKc cx ≤ M ^ 6 * Y := by
    unfold CHKc
    have h1 := fc_pow' M Y 1 1 3 cx.I.n 1 CHKB.cost hM64 hY le_rfl le_rfl (hM1' _ (by omega)) (by omega)
      (hc _ (by rw [show CHKB.cost = 48 from rfl]; norm_num))
    have h2 := fc_pow' M Y 1 3 5 cx.I.n 1 _ hM64 hY le_rfl (by norm_num) (hM1' _ (by omega)) (by omega) h1
    have := hp 5 6 rfl; have := hm 5 (by norm_num); omega
  have cBFB : BFBc cx ≤ M ^ 7 * Y := by
    unfold BFBc; rw [show DECB.cost = 27 from rfl, show OFF0.size = 7 from rfl]
    have h1 := fc_pow' M Y 1 1 3 cx.I.n 1 27 hM64 hY le_rfl le_rfl (hM1' _ (by omega)) (by omega)
      (hc _ (by norm_num))
    have h2 := fc_pow' M Y 1 1 3 cx.I.n 1 (5 + 4 + 1) hM64 hY le_rfl le_rfl (hM1' _ (by omega)) (by omega)
      (hc _ (by norm_num))
    have := hmo 3 6 (by norm_num); have := hp 6 7 rfl; have := hm 6 (by norm_num); omega
  have cBF : cx.I.n < n0 → BFc cx ≤ M ^ (n0 + 9) * Y := by
    intro hlt
    unfold BFc; rw [show PRODB.cost = 13 from rfl, show OFF0.size = 7 from rfl]
    have hPP : PP (szN cx.I) cx.I.n ≤ M ^ n0 :=
      (PP_le_L cx cx.I.n le_rfl).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right hM1 hlt.le))
    have h1 := fc_pow' M Y 1 1 3 cx.I.n 1 13 hM64 hY le_rfl le_rfl (hM1' _ (by omega)) (by omega)
      (hc _ (by norm_num))
    have h2 := fc_pow' M Y n0 7 (n0 + 8) _ 1 _ hM64 hY hn0 (by norm_num) hPP (by omega) cBFB
    have := hmo 3 (n0 + 8) (by omega); have := hp (n0 + 8) (n0 + 9) rfl; have := hm (n0 + 8) (by omega); omega

  have cSET : CSETUP cx.L b d (C * (b + 1) ^ d) ≤ M ^ (d + 6) * Y := by
    unfold CSETUP; rw [show SZP.cost = 17 from rfl, show SZB.cost = 8 from rfl]
    have h0 : 17 + (1 + 1 + ((b + 1) * (8 + (1 + 1) + 2) + 2)) ≤ M ^ 3 * Y := by
      have e1 : 12 * M ≤ M ^ 2 * Y := by
        have := hp 1 2 rfl; have := hm 1 le_rfl; omega
      have := hp 2 3 rfl; have := hm 2 (by norm_num); nlinarith
    have h1 := fc_pow' M Y 1 3 5 cx.L 1 _ hM64 hY le_rfl (by norm_num) (hM1' _ (by omega)) (by omega) h0
    have h2 := fc_pow' M Y 1 1 3 d 1 6 hM64 hY le_rfl le_rfl (hM1' _ (by omega)) (by omega) (hc _ (by norm_num))
    have hE : C * (b + 1) ^ d ≤ M ^ (d + 1) := by
      rw [pow_succ, mul_comm (M ^ d)]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have h3 := fc_pow' M Y (d + 1) 1 (d + 3) _ 1 4 hM64 hY (by omega) le_rfl hE (by omega) (hc _ (by norm_num))
    have := hmo 5 (d + 5) (by omega); have := hmo 3 (d + 5) (by omega)
    have := hmo (d + 3) (d + 5) (by omega)
    have := hp (d + 5) (d + 6) rfl; have := hm (d + 5) (by omega); omega

  have hD := hp (d + n0 + 29) (d + n0 + 30) rfl
  have hmD := hm (d + n0 + 29) (by omega)
  have m1 := hmo (d + 6) (d + n0 + 29) (by omega)
  have m2 := hmo 18 (d + n0 + 29) (by omega)
  have m3 := hmo (n0 + 9) (d + n0 + 29) (by omega)
  have m4 := hmo 3 (d + n0 + 29) (by omega)
  have hpro : proCost cx.L ≤ 7 * cx.L + 60 := by unfold proCost; omega
  have hem : emCost cx.L ≤ 6 * cx.L + 23 := by unfold emCost; omega
  rw [show INIT.cost = 27 from rfl, show L31.FIN.cost = 5 from rfl]
  simp only [Ex.size] at cVL ⊢
  have hK : cx.I.n * (cx.L * (cx.R * Bi)) ≤ M ^ 3 * Y := by
    have e : M ^ 3 * Y = M * (M * (M * Y)) := by ring
    rw [e]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  constructor
  · split_ifs with h
    · omega
    · have := cBF (by omega); omega
  · split_ifs <;> omega

end KColoringFaster.ListBootstrap.L31
end

section
open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

def WOf (E b CP n0 : ℕ) : ℕ := E + 3 * (b + CP + 1) + 30 + (b + 8) * 2 ^ 55 + n0 * (b + 1)

theorem room_of_W (cx : Ctx) (n0 : ℕ) (hR4 : cx.R = 4 * cx.L)
    (hW : cx.W = WOf cx.E (bitSize cx.x) (CPof cx.P) n0) :
    Room cx ∧ (cx.I.n < n0 → BRoom cx) ∧ n0 < 2 ^ cx.W ∧
      growL proPre (2 ^ (bitSize cx.x + 8)) < 2 ^ cx.W ∧ bitSize cx.x ≤ cx.W := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hLb : cx.L ≤ bitSize cx.x := length_le_bitSize cx.x
  obtain ⟨b, hb⟩ : ∃ b, b = bitSize cx.x := ⟨_, rfl⟩
  rw [← hb] at hLb hW ⊢
  obtain ⟨U, hU⟩ : ∃ U, U = b + CPof cx.P + 1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ cx.E := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 2 ^ U := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 ^ (n0 * (b + 1)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2 ^ ((b + 8) * 2 ^ 55) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_two_pow
  have hV1 : 1 ≤ V := hV ▸ Nat.one_le_two_pow
  have hZ1 : 1 ≤ Z := hZ ▸ Nat.one_le_two_pow
  have hG1 : 1 ≤ G := hG ▸ Nat.one_le_two_pow
  have hUV : U < V := hV ▸ Nat.lt_two_pow_self
  have h2W : 2 ^ cx.W = A * V * V * V * (2 ^ 30 * G * Z) := by
    rw [hW, hA, hV, hG, hZ, WOf, ← hU]
    rw [show cx.E + 3 * U + 30 + (b + 8) * 2 ^ 55 + n0 * (b + 1) =
      cx.E + U + U + U + (30 + (b + 8) * 2 ^ 55 + n0 * (b + 1)) by ring]
    simp only [pow_add]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = A * V * V * V := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = G * Z := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := hH ▸ Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hAV : A ≤ A * V := Nat.le_mul_of_pos_right _ hV1
  have hVA : V ≤ A * V := Nat.le_mul_of_pos_left _ hA1
  have hQ1 : A * V ≤ Q := by
    rw [hQ]; calc A * V ≤ A * V * V := Nat.le_mul_of_pos_right _ hV1
      _ ≤ A * V * V * V := Nat.le_mul_of_pos_right _ hV1
  have hQH : Q ≤ Q * H := Nat.le_mul_of_pos_right _ hH1
  have h2W' : 2 ^ cx.W = 2 ^ 30 * (Q * H) := by rw [h2W, hQ, hH]; ring
  have hST : cx.ST = A + cx.L + CPof cx.P + 1 := by rw [hA]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Room
    rw [← hA]
    have h1 : (cx.L + 1) * (cx.R + 1) * cx.ST ≤ V * (4 * V) * (2 * (A * V)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have e : V * (4 * V) * (2 * (A * V)) = 8 * Q := by rw [hQ]; ring
    omega
  · intro hlt
    unfold BRoom
    have hLn : cx.L ^ cx.I.n ≤ Z := by
      rw [hZ]
      calc cx.L ^ cx.I.n ≤ (2 ^ b) ^ cx.I.n :=
            Nat.pow_le_pow_left ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) hLb)) _
        _ = 2 ^ (b * cx.I.n) := by rw [← pow_mul]
        _ ≤ 2 ^ (n0 * (b + 1)) := Nat.pow_le_pow_right (by norm_num) (by
            calc b * cx.I.n ≤ b * n0 := Nat.mul_le_mul_left _ hlt.le
              _ ≤ n0 * (b + 1) := by rw [mul_add, mul_one, mul_comm]; omega)
    have hZH : Z ≤ H := by rw [hH]; exact Nat.le_mul_of_pos_left _ hG1
    have hVQ : V ≤ Q := hVA.trans hQ1
    have : Z ≤ Q * H := hZH.trans (Nat.le_mul_of_pos_left _ (by omega))
    omega
  · have : n0 < 2 ^ (n0 * (b + 1)) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega)))
    have hZH : Z ≤ H := by rw [hH]; exact Nat.le_mul_of_pos_left _ hG1
    have : H ≤ Q * H := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have h := growL_le_pow proPre (2 ^ (b + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at h
    refine lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) ?_)
    rw [hW, WOf]; omega
  · rw [hW, WOf]; omega

theorem delta_bound (L n : ℕ) (hn : n ≤ L) (e : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1 / 16) :
    (1 / 2 : ℝ) ^ (4 * L) * (1 + 3 * e) ^ (4 * L) * L ≤ Real.exp (-(1 * (n : ℝ))) := by
  have h1 : (1 / 2 : ℝ) ^ (4 * L) * (1 + 3 * e) ^ (4 * L) ≤ (1 / 8 : ℝ) ^ L := by
    rw [← mul_pow]
    calc (1 / 2 * (1 + 3 * e)) ^ (4 * L) ≤ (19 / 32 : ℝ) ^ (4 * L) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = ((19 / 32 : ℝ) ^ 4) ^ L := by rw [pow_mul]
      _ ≤ (1 / 8 : ℝ) ^ L := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (1 / 8 : ℝ) ^ L * L ≤ (1 / 4 : ℝ) ^ L := by
    have hL : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast Nat.lt_two_pow_self.le
    calc (1 / 8 : ℝ) ^ L * L ≤ (1 / 8 : ℝ) ^ L * 2 ^ L :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ = (1 / 4 : ℝ) ^ L := by rw [← mul_pow]; norm_num
  have h3 : (1 / 4 : ℝ) ^ L ≤ Real.exp (-(L : ℝ)) := by
    have e1 : Real.exp (-(L : ℝ)) = Real.exp (-1) ^ L := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e1]
    apply pow_le_pow_left₀ (by norm_num)
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith
  have h4 : Real.exp (-(L : ℝ)) ≤ Real.exp (-(1 * (n : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have : (n : ℝ) ≤ L := by exact_mod_cast hn
    linarith
  calc (1 / 2 : ℝ) ^ (4 * L) * (1 + 3 * e) ^ (4 * L) * L ≤ (1 / 8 : ℝ) ^ L * L :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ _ := h2.trans (h3.trans h4)

theorem dom_fixI (Dom : ListInstance → Prop)
    (hDom : ∀ I, Dom I → ∀ v, ∀ c ∈ I.L v, Dom (restrictAt I v c)) (I : ListInstance) (hI : Dom I)
    (f : ℕ → ℕ) : ∀ w, w ≤ I.n → (∀ u < w, f u ∈ LN I u) → Dom (fixI I w f)
  | 0, _, _ => by rw [fixI_zero]; exact hI
  | w + 1, hw, hf => by
    have ih := dom_fixI Dom hDom I hI f w (by omega) (fun u hu => hf u (by omega))
    rw [fixI_succ]
    have hwn : w < (fixI I w f).n := by rw [fixI_n]; omega
    have e := rInst_eq_restrictAt (fixI I w f) ⟨w, hwn⟩ (f w)
    simp only at e
    rw [e]
    apply hDom _ ih
    have h := hf w (by omega)
    unfold LN at h
    rw [dif_pos (by omega)] at h
    simpa [fixI] using h

theorem budget_mono (p : Polynomial ℕ) (x y : List ℤ) (T : ℝ) (hT : 0 ≤ T)
    (h : bitSize y ≤ bitSize x) : budget p y T ≤ budget p x T := by
  unfold budget
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_right _ hT
  exact_mod_cast peval_mono p h

theorem oracle_ok (Dom : ListInstance → Prop)
    (hDom : ∀ I, Dom I → ∀ v, ∀ c ∈ I.L v, Dom (restrictAt I v c)) (T : ℕ → ℝ) (hT : ∀ n, 1 ≤ T n)
    (c : ℝ) (P : Program) (p q : Polynomial ℕ)
    (hP : RandDecidesBy P p q encList ListInstance.n Dom ListColorable (fun I => T I.n)
      (expErr c) (expErr c))
    (cx : Ctx) (hI : Dom cx.I) (hcP : cx.P = P) (hcq : cx.q = q)
    (hqE : q.eval 1 * (bitSize cx.x + 1) ^ q.natDegree ≤ cx.E) :
    OracleOK cx (budget p (encList cx.I) (T cx.I.n)) (expErr c cx.I.n) := by
  intro w f hw hf
  have hD := dom_fixI Dom hDom cx.I hI f w hw hf
  obtain ⟨hR, hY, hN⟩ := hP _ hD
  have hle := fixI_le cx.I f w (fun u hu _ => hf u hu)
  refine ⟨budget p (encList (fixI cx.I w f)) (T cx.I.n), ?_, ?_, ?_, ?_, ?_⟩
  · exact budget_mono p _ _ _ (by linarith [hT cx.I.n]) hle.2
  · rw [hcP, hcq]; exact hR
  · intro h; rw [hcP]; exact hY h
  · intro h; rw [hcP]; exact hN h
  · rw [hcq]
    calc q.eval (bitSize (encList (fixI cx.I w f))) ≤ q.eval (bitSize cx.x) := peval_mono q hle.2
      _ ≤ q.eval 1 * (bitSize cx.x + 1) ^ q.natDegree := eval_le_one_mul q _
      _ ≤ cx.E := hqE

end KColoringFaster.ListBootstrap.L31
end

section
open Classical

namespace KColoringFaster.RAM
open CongruencyTU

theorem PSHT.of_forall' {W : ℕ} {s : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : ∀ σ0, P σ0 → PSHT W s (· = σ0) Q f g K T) : PSHT W s P Q f g K T := by
  rintro m ⟨σ, hP, hA⟩
  exact h σ hP m ⟨σ, rfl, hA⟩

theorem PSHT.coin {W : ℕ} (i : ℕ) (hi : 16 ≤ i) (hW : 1 ≤ W) (P : (ℕ → ℤ) → Prop)
    (f : (ℕ → ℤ) → ℝ) (hf : Inv16 f) :
    PSHT W (.coin i) P (fun σ => ∃ σ0, P σ0 ∧ ∃ z : ℤ, (z = 0 ∨ z = 1) ∧ σ = Function.update σ0 i z)
      f (fun σ => (f (Function.update σ i 1) + f (Function.update σ i 0)) / 2) 1 2 := by
  have h1 := PT.coin (W := W) 0 (Lift P) (fun r => f (Function.update r i (r 0))) hW
  have h2 : PT W (.op (.copy i 0))
      (fun r => ∃ r0, Lift P r0 ∧ ∃ z : ℤ, (z = 0 ∨ z = 1) ∧ r = Function.update r0 0 z)
      (Lift (fun σ => ∃ σ0, P σ0 ∧ ∃ z : ℤ, (z = 0 ∨ z = 1) ∧ σ = Function.update σ0 i z))
      f (fun r => f (Function.update r i (r 0))) 0 1 := by
    apply PT.of_HT
    rintro r0 ⟨r1, ⟨σ, hP, hA⟩, z, hz, rfl⟩
    apply HT.op (by rfl)
    · rintro r rfl
      refine ⟨⟨Function.update σ i z, ⟨σ, hP, z, hz, rfl⟩, fun j hj => ?_⟩, le_of_eq rfl⟩
      simp only [HT.regOp]
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji, Function.update_of_ne hji, Function.update_of_ne (by omega)]
        exact hA j hj
    · intro r _ hb; exact allBnd_regOp_auto _ r hb (Or.inl ⟨_, _, rfl⟩)
  have := PT.seq h1 h2
  refine PT.mono this (fun _ h => h) (fun _ h => h) (fun _ _ => le_rfl) ?_ le_rfl
  rintro r ⟨σ, hP, hA⟩
  apply le_of_eq
  have e : ∀ z : ℤ, f (Function.update (Function.update r 0 z) i ((Function.update r 0 z) 0)) =
      f (Function.update r i z) := by
    intro z
    apply hf
    intro j hj
    simp only [Function.update_self]
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji, Function.update_of_ne (by omega)]
  simp only [e]

def RAND (r i c t : ℕ) : PS :=
  .seq (.st (.asg r (.c 0)))
    (PS.forL i (.c t) (.seq (.coin c) (.st (.asg r (.add (.mul (.c 2) (.v r)) (.v c))))))

def CRAND (t : ℕ) : ℕ := 2 + forCost t 1 (2 + 6)

theorem sum_split_pow (F : ℤ → ℝ) (R : ℤ) (m : ℕ) :
    ∑ v ∈ Finset.range (2 ^ (m + 1)), F (R * 2 ^ (m + 1) + v) =
      ∑ v ∈ Finset.range (2 ^ m), F ((2 * R) * 2 ^ m + v) +
        ∑ v ∈ Finset.range (2 ^ m), F ((2 * R + 1) * 2 ^ m + v) := by
  rw [show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by ring, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl; intro v _; congr 1; ring
  · apply Finset.sum_congr rfl; intro v _; congr 1; push_cast; ring

noncomputable def avgP (f : (ℕ → ℤ) → ℝ) (r m : ℕ) (σ : ℕ → ℤ) : ℝ :=
  (∑ v ∈ Finset.range (2 ^ m), f (Function.update σ r (σ r * 2 ^ m + v))) / 2 ^ m

theorem avgP_succ (f : (ℕ → ℤ) → ℝ) (r m : ℕ) (σ : ℕ → ℤ) :
    avgP f r (m + 1) σ = (avgP f r m (Function.update σ r (2 * σ r + 1)) +
      avgP f r m (Function.update σ r (2 * σ r))) / 2 := by
  unfold avgP
  simp only [Function.update_self, Function.update_idem]
  have := sum_split_pow (fun z => f (Function.update σ r z)) (σ r) m
  rw [this, pow_succ]
  field_simp
  ring

theorem avgP_zero (f : (ℕ → ℤ) → ℝ) (r : ℕ) (σ : ℕ → ℤ) : avgP f r 0 σ = f σ := by
  simp [avgP]

theorem natAbs_lin {j t W : ℕ} (x z : ℤ) (hz : z = 0 ∨ z = 1) (h0 : 0 ≤ x) (hx : x < 2 ^ j)
    (hjt : j < t) (hW : 2 ^ (t + 1) + 2 < 2 ^ W) :
    (2 * x + z).natAbs < 2 ^ W ∧ (2 * x).natAbs < 2 ^ W := by
  obtain ⟨R, rfl⟩ : ∃ R : ℕ, x = R := ⟨x.toNat, by omega⟩
  have hR : R < 2 ^ j := by exact_mod_cast hx
  have h1 : 2 ^ (j + 1) ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := pow_succ 2 j
  rcases hz with rfl | rfl
  · rw [show 2 * (R : ℤ) + 0 = ((2 * R : ℕ) : ℤ) by push_cast; ring,
      show 2 * (R : ℤ) = ((2 * R : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
    omega
  · rw [show 2 * (R : ℤ) + 1 = ((2 * R + 1 : ℕ) : ℤ) by push_cast; ring,
      show 2 * (R : ℤ) = ((2 * R : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast, Int.natAbs_natCast]
    omega

theorem rand_psht {W : ℕ} (r i c t : ℕ) (hr : 16 ≤ r) (hi : 16 ≤ i) (hc : 16 ≤ c)
    (hri : r ≠ i) (hrc : r ≠ c) (hic : i ≠ c) (hW : 2 ^ (t + 1) + 2 < 2 ^ W)
    (σ0 : ℕ → ℤ) (f : (ℕ → ℤ) → ℝ) (hf : Inv16 f)
    (hfi : ∀ σ (z : ℤ), f (Function.update σ i z) = f σ)
    (hfc : ∀ σ (z : ℤ), f (Function.update σ c z) = f σ) :
    PSHT W (RAND r i c t) (· = σ0)
      (fun σ => (∀ a, a ≠ r → a ≠ i → a ≠ c → σ a = σ0 a) ∧ 0 ≤ σ r ∧ σ r < 2 ^ t)
      f (fun _ => (∑ v ∈ Finset.range (2 ^ t), f (Function.update σ0 r v)) / 2 ^ t)
      t (CRAND t) := by
  have hW1 : 1 ≤ W := by
    rcases Nat.eq_zero_or_pos W with h | h
    · subst h; simp at hW
    · exact h
  have h2W : 2 < 2 ^ W := by have := Nat.one_le_two_pow (n := t + 1); omega
  have ht2 : 2 ^ t < 2 ^ W := by
    have : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ =>
    (∀ a, a ≠ r → a ≠ i → a ≠ c → σ a = σ0 a) ∧ 0 ≤ σ r ∧ σ r < 2 ^ j
  let g : ℕ → (ℕ → ℤ) → ℝ := fun j σ => avgP f r (t - j) σ
  have hg16 : ∀ j, Inv16 (g j) := by
    intro j σ σ' hA
    simp only [g, avgP]
    rw [hA r hr]
    congr 1; apply Finset.sum_congr rfl; intro v _
    apply hf; intro a ha
    by_cases har : a = r
    · subst har; simp
    · rw [Function.update_of_ne har, Function.update_of_ne har]; exact hA a ha
  have hgi : ∀ j σ (z : ℤ), g j (Function.update σ i z) = g j σ := by
    intro j σ z
    simp only [g, avgP, Function.update_of_ne hri]
    congr 1; apply Finset.sum_congr rfl; intro v _
    rw [Function.update_comm hri.symm, hfi]
  have hgc : ∀ j σ (z : ℤ), g j (Function.update σ c z) = g j σ := by
    intro j σ z
    simp only [g, avgP, Function.update_of_ne hrc]
    congr 1; apply Finset.sum_congr rfl; intro v _
    rw [Function.update_comm hrc.symm, hfc]
  have hloop := PSHT.forL (W := W) (i := i) (hi := .c t) (body := .seq (.coin c)
    (.st (.asg r (.add (.mul (.c 2) (.v r)) (.v c)))))
    (P := fun σ => (∀ a, a ≠ r → a ≠ i → a ≠ c → σ a = σ0 a) ∧ σ r = 0) t Inv g
    (Kb := 1 + 0) (Tb := 2 + 6) hi (by simp [Ex.depth]) (by
      have : t + 2 < 2 ^ (t + 1) + 2 := by
        have := Nat.lt_two_pow_self (n := t + 1); omega
      omega)
    (fun σ ⟨hfr, h0⟩ => ⟨fun a h1 h2 h3 => by rw [Function.update_of_ne h2]; exact hfr a h1 h2 h3,
      by rw [Function.update_of_ne hri, h0], by rw [Function.update_of_ne hri, h0]; simp⟩)
    (fun j σ _ _ => ⟨by have := Nat.lt_two_pow_self (n := t); simp [Ex.ok]; omega, by simp [Ex.eval]⟩)
    (fun j σ z ⟨hfr, h0, h1⟩ => ⟨fun a h1' h2 h3 => by rw [Function.update_of_ne h2]; exact hfr a h1' h2 h3,
      by rw [Function.update_of_ne hri]; exact h0, by rw [Function.update_of_ne hri]; exact h1⟩)
    hg16 hgi (fun j hj => by
      apply PSHT.of_forall'
      rintro σ1 ⟨⟨hfr, h0, h1⟩, hij⟩
      have hc1 := PSHT.coin (W := W) c hc hW1 (· = σ1)
        (fun σ => g (j + 1) (Function.update σ r (2 * σ r + σ c))) (by
          intro a b hA
          have e1 : a r = b r := hA r hr
          have e2 : a c = b c := hA c hc
          apply hg16; intro x hx
          by_cases hxr : x = r
          · subst hxr; simp [e1, e2]
          · rw [Function.update_of_ne hxr, Function.update_of_ne hxr]; exact hA x hx)
      have hs := PSHT.st (W := W) (s := .asg r (.add (.mul (.c 2) (.v r)) (.v c)))
        (P := fun σ => ∃ σ0', σ0' = σ1 ∧ ∃ z : ℤ, (z = 0 ∨ z = 1) ∧ σ = Function.update σ0' c z)
        (Q := fun σ => Inv (j + 1) σ ∧ σ i = j)
        (f := g (j + 1)) (g := fun σ => g (j + 1) (Function.update σ r (2 * σ r + σ c)))
        (T := 6) (fun σa ⟨σ', e, z, hz, hσa⟩ => by
          rw [e] at hσa
          apply SHT.asg (by simp [Ex.depth])
          rintro σ rfl
          rw [hσa]
          have hcz : Function.update σ1 c z c = z := Function.update_self _ _ _
          have hrz : Function.update σ1 c z r = σ1 r := Function.update_of_ne hrc _ _
          obtain ⟨hb, hb2⟩ := natAbs_lin (σ1 r) z hz h0 h1 hj hW
          simp only [Ex.ok, Ex.eval, hcz, hrz]
          refine ⟨hr, ⟨⟨by simpa using (show 2 < 2 ^ W by omega), hr, hb2⟩, hc, hb⟩, ⟨⟨fun a h1' h2 h3 => ?_, ?_, ?_⟩, ?_⟩, le_rfl⟩
          · rw [Function.update_of_ne h1', Function.update_of_ne h3]; exact hfr a h1' h2 h3
          · rw [Function.update_self]; rcases hz with rfl | rfl <;> omega
          · rw [Function.update_self, pow_succ]; rcases hz with rfl | rfl <;> omega
          · rw [Function.update_of_ne hri.symm, Function.update_of_ne hic]; exact hij)
        (hg16 _) (by
          intro a b hA
          have e1 : a r = b r := hA r hr
          have e2 : a c = b c := hA c hc
          apply hg16; intro x hx
          by_cases hxr : x = r
          · subst hxr; simp [e1, e2]
          · rw [Function.update_of_ne hxr, Function.update_of_ne hxr]; exact hA x hx)
      refine (PSHT.seq hc1 hs).mono (fun σ e => e) (fun _ h => h) (hg16 _) (hg16 _) ?_ (hg16 _)
        (fun _ _ => le_rfl) ?_ le_rfl le_rfl
      · intro a b hA
        simp only
        have e : ∀ z : ℤ, A16 (Function.update a c z) (Function.update b c z) := fun z x hx => by
          by_cases hxc : x = c
          · subst hxc; simp
          · rw [Function.update_of_ne hxc, Function.update_of_ne hxc]; exact hA x hx
        have hh : Inv16 (fun σ => g (j + 1) (Function.update σ r (2 * σ r + σ c))) := by
          intro a b hA
          have e1 : a r = b r := hA r hr
          have e2 : a c = b c := hA c hc
          apply hg16; intro x hx
          by_cases hxr : x = r
          · subst hxr; simp [e1, e2]
          · rw [Function.update_of_ne hxr, Function.update_of_ne hxr]; exact hA x hx
        exact congrArg₂ (fun x y => (x + y) / 2) (hh _ _ (e 1)) (hh _ _ (e 0))
      · intro σ hσ
        rw [hσ]
        apply le_of_eq
        have hrz : ∀ z : ℤ, Function.update σ1 c z r = σ1 r := fun z => Function.update_of_ne hrc _ _
        have e : ∀ z : ℤ, g (j + 1) (Function.update (Function.update σ1 c z) r
            (2 * Function.update σ1 c z r + Function.update σ1 c z c)) =
            g (j + 1) (Function.update σ1 r (2 * σ1 r + z)) := by
          intro z
          rw [hrz, Function.update_self, Function.update_comm hrc.symm, hgc]
        rw [e 1, e 0]
        simp only [g]
        rw [show t - j = (t - (j + 1)) + 1 by omega, avgP_succ, add_zero])
  have h0 : PSHT W (.st (.asg r (.c 0))) (· = σ0)
      (fun σ => (∀ a, a ≠ r → a ≠ i → a ≠ c → σ a = σ0 a) ∧ σ r = 0) (g 0)
      (fun _ => (∑ v ∈ Finset.range (2 ^ t), f (Function.update σ0 r v)) / 2 ^ t) 0 2 := by
    apply PSHT.st _ (hg16 0) (Inv16.const _)
    intro σa hσa
    rw [hσa]
    apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    refine ⟨hr, by simp [Ex.ok], ⟨fun a h1 _ _ => Function.update_of_ne h1 _ _, by simp [Ex.eval]⟩, ?_⟩
    apply le_of_eq
    simp only [g, avgP, Nat.sub_zero, Function.update_self, Function.update_idem, Ex.eval]
    simp
  have := PSHT.seq h0 hloop
  refine this.mono (fun σ e => e) (fun σ ⟨⟨hfr, h1, h2⟩, _⟩ => ⟨hfr, h1, h2⟩) (hg16 _) hf
    (Inv16.const _) (Inv16.const _) (fun σ _ => by simp [g, avgP_zero]) (fun _ _ => le_rfl)
    (by simp) (by simp [CRAND, Ex.size])

end KColoringFaster.RAM
end

section
open Classical

namespace KColoringFaster.ListBootstrap.XL
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

noncomputable def fInst (I : ListInstance) (K : ℕ → ℕ → Prop) : ListInstance :=
  ⟨I.n, I.G, fun v => (I.L v).filter (fun c => K v.val c)⟩

theorem LN_fInst (I : ListInstance) (K : ℕ → ℕ → Prop) (v : ℕ) :
    LN (fInst I K) v = (LN I v).filter (K v) := by
  unfold LN fInst
  by_cases h : v < I.n
  · simp [h]
  · simp [h]

theorem sort_filter (s : Finset ℕ) (p : ℕ → Prop) :
    (s.filter p).sort (· ≤ ·) = (s.sort (· ≤ ·)).filter p := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
    ((Finset.pairwise_sort _ _).filter _)
  apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((Finset.sort_nodup _ _).filter _)).mpr
  intro a
  simp [Finset.mem_sort]

noncomputable def lst (I : ListInstance) (v : ℕ) : List ℕ := (LN I v).sort (· ≤ ·)

theorem length_lst (I : ListInstance) (v : ℕ) : (lst I v).length = szN I v := by
  simp [lst, szN]

theorem lst_getD (I : ListInstance) (v i : ℕ) : (lst I v).getD i 0 = colN I v i := rfl

noncomputable def kl (I : ListInstance) (K : ℕ → ℕ → Prop) (v i : ℕ) : List ℕ :=
  ((lst I v).take i).filter (K v)

theorem kl_succ (I : ListInstance) (K : ℕ → ℕ → Prop) (v i : ℕ) (hi : i < szN I v) :
    kl I K v (i + 1) = if K v (colN I v i) then kl I K v i ++ [colN I v i] else kl I K v i := by
  unfold kl
  rw [← lst_getD, List.getD_eq_getElem _ _ (by rw [length_lst]; exact hi),
    List.take_add_one, List.getElem?_eq_getElem (by rw [length_lst]; exact hi)]
  simp only [Option.toList_some, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs with h1 h2 h2 <;> simp_all

theorem kl_full (I : ListInstance) (K : ℕ → ℕ → Prop) (v : ℕ) :
    kl I K v (szN I v) = lst (fInst I K) v := by
  unfold kl lst
  rw [LN_fInst, sort_filter, ← length_lst]
  simp only [lst]
  rw [List.take_of_length_le le_rfl]

theorem kl_prefix (I : ListInstance) (K : ℕ → ℕ → Prop) (v i i' : ℕ) (h : i ≤ i') :
    kl I K v i <+: kl I K v i' := by
  unfold kl
  exact (List.take_prefix_take_left h).filter _

theorem fInst_n (I : ListInstance) (K : ℕ → ℕ → Prop) : (fInst I K).n = I.n := rfl

theorem szN_fInst (I : ListInstance) (K : ℕ → ℕ → Prop) (v : ℕ) :
    szN (fInst I K) v = (kl I K v (szN I v)).length := by
  rw [kl_full, length_lst]

theorem szN_fInst_le (I : ListInstance) (K : ℕ → ℕ → Prop) (v : ℕ) :
    szN (fInst I K) v ≤ szN I v := by
  unfold szN; rw [LN_fInst]; exact Finset.card_filter_le _ _

theorem offN_fInst_le (I : ListInstance) (K : ℕ → ℕ → Prop) (v : ℕ) :
    offN (fInst I K) v ≤ offN I v := by
  unfold offN
  rw [fInst_n]
  have := Finset.sum_le_sum (s := Finset.range v) (fun u _ => Nat.add_le_add_left (szN_fInst_le I K u) 1)
  omega

theorem enc_fInst_prefix (I : ListInstance) (K : ℕ → ℕ → Prop) (j : ℕ) (hj : j < 1 + I.n * I.n) :
    (encList (fInst I K)).getD j 0 = (encList I).getD j 0 := by
  rw [encList_eq, encList_eq]
  have h1 := length_adjBits (fInst I K).G
  have h2 : (fInst I K).n = I.n := rfl
  rw [List.getD_append _ _ _ _ (by simp only [List.length_cons, h1]; rw [h2]; omega),
    List.getD_append _ _ _ _ (by simp only [List.length_cons, length_adjBits]; omega)]
  rfl

theorem enc_fInst_count (I : ListInstance) (K : ℕ → ℕ → Prop) (v : ℕ) (hv : v < I.n) :
    (encList (fInst I K)).getD (offN (fInst I K) v) 0 = ((kl I K v (szN I v)).length : ℤ) := by
  rw [encList_size (fInst I K) v hv, szN_fInst]

theorem enc_fInst_col (I : ListInstance) (K : ℕ → ℕ → Prop) (v p : ℕ) (hv : v < I.n)
    (hp : p < szN (fInst I K) v) :
    (encList (fInst I K)).getD (offN (fInst I K) v + 1 + p) 0 = ((kl I K v (szN I v)).getD p 0 : ℤ) := by
  rw [encList_col (fInst I K) v p hv hp, ← lst_getD, kl_full]

theorem length_fInst_le (I : ListInstance) (K : ℕ → ℕ → Prop) :
    (encList (fInst I K)).length ≤ (encList I).length := by
  rw [encList_length, encList_length, fInst_n]; exact offN_fInst_le I K I.n

def Kf (fl : ℕ → ℤ) (I : ListInstance) (v c : ℕ) : Prop :=
  ∃ i, i < szN I v ∧ colN I v i = c ∧ fl (offN I v + 1 + i) = 1

theorem colN_inj (I : ListInstance) (v i i' : ℕ) (hi : i < szN I v) (hi' : i' < szN I v)
    (h : colN I v i = colN I v i') : i = i' := by
  rw [← lst_getD, ← lst_getD, List.getD_eq_getElem _ _ (by rw [length_lst]; exact hi),
    List.getD_eq_getElem _ _ (by rw [length_lst]; exact hi')] at h
  exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp h

theorem Kf_iff (fl : ℕ → ℤ) (I : ListInstance) (v i : ℕ) (hi : i < szN I v) :
    Kf fl I v (colN I v i) ↔ fl (offN I v + 1 + i) = 1 := by
  constructor
  · rintro ⟨i', hi', e, hf⟩
    rwa [colN_inj I v i' i hi' hi e] at hf
  · intro h; exact ⟨i, hi, rfl, h⟩

theorem prefix_getD {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) (p : ℕ) (hp : p < l₁.length) :
    l₂.getD p 0 = l₁.getD p 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hp]

def FA : St := St.forL 85 (.add (.mul (.v 84) (.v 84)) (.c 1))
  (.wr (.add (.add (.v 83) (.c 1)) (.v 85)) (.rd (.add (.v 81) (.v 85))))
def FLG : Ex := .rd (.add (.add (.add (.v 82) (.v 87)) (.c 1)) (.v 91))
def FCB : St := St.ifEq FLG (.c 1) (.asg 90 (.add (.v 90) (.c 1))) .skip
def FCNT : St := .seq (.asg 90 (.c 0)) (St.forL 91 (.v 92) FCB)
def FEB : St := St.ifEq FLG (.c 1)
  (.seq (.wr (.add (.add (.v 83) (.c 1)) (.v 88)) (.rd (.add (.add (.add (.v 81) (.v 87)) (.c 1)) (.v 91))))
    (.asg 88 (.add (.v 88) (.c 1)))) .skip
def FENT : St := St.forL 91 (.v 92) FEB
def FVB : St := .seq (.asg 92 (.rd (.add (.v 81) (.v 87))))
  (.seq FCNT (.seq (.wr (.add (.add (.v 83) (.c 1)) (.v 88)) (.v 90))
    (.seq (.asg 88 (.add (.v 88) (.c 1))) (.seq FENT (.asg 87 (.add (.add (.v 87) (.c 1)) (.v 92)))))))
def FILTER : St := .seq (.asg 84 (.rd (.v 81)))
  (.seq FA (.seq (.seq (.asg 87 (.add (.mul (.v 84) (.v 84)) (.c 1)))
    (.asg 88 (.add (.mul (.v 84) (.v 84)) (.c 1))))
    (.seq (St.forL 86 (.v 84) FVB) (.wr (.v 83) (.v 88)))))

section
variable (I : ListInstance) (src KEB dst W : ℕ) (σ0 : ℕ → ℤ)

def flOf (pos : ℕ) : ℤ := σ0 (KEB + pos)

noncomputable def yOf : List ℤ := encList (fInst I (Kf (flOf KEB σ0) I))

structure FPre : Prop where
  h81 : σ0 81 = src
  h82 : σ0 82 = KEB
  h83 : σ0 83 = dst
  hsrc : ∀ j, j < (encList I).length → σ0 (src + j) = (encList I).getD j 0
  hs100 : 100 ≤ src
  hk100 : 100 ≤ KEB
  hsd : src + (encList I).length ≤ dst
  hkd : KEB + (encList I).length ≤ dst
  hfresh : ∀ a, dst ≤ a → σ0 a = 0
  hW : dst + 2 * (encList I).length + 100 < 2 ^ W

def FF (σ : ℕ → ℤ) : Prop := ∀ a, a < dst → (a < 84 ∨ 92 < a) → σ a = σ0 a

def FG (m : ℕ) (σ : ℕ → ℤ) : Prop :=
  σ dst = 0 ∧ ∀ j, σ (dst + 1 + j) = if j < m then (yOf I KEB σ0).getD j 0 else 0

end

end KColoringFaster.ListBootstrap.XL
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.XL
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

theorem xtn (x y : ℕ) : ((x : ℤ) + (y : ℤ)).toNat = x + y := by omega
theorem xtn1 (x y : ℕ) : ((x : ℤ) + 1 + (y : ℤ)).toNat = x + 1 + y := by omega
theorem xtn11 (x y z : ℕ) : ((x : ℤ) + (y : ℤ) + 1 + (z : ℤ)).toNat = x + y + 1 + z := by omega
theorem xtnA (x y z : ℕ) : ((x : ℤ) + 1 + ((y : ℤ) + 1 + (z : ℤ))).toNat = x + 1 + (y + 1 + z) := by omega
theorem xtn0 (x : ℕ) : ((x : ℤ)).toNat = x := by omega

theorem xoffN_le_len (J : ListInstance) (u : ℕ) (hu : u ≤ J.n) : offN J u ≤ (encList J).length := by
  rw [encList_length]
  unfold offN
  have : ∑ w ∈ Finset.range u, (1 + szN J w) ≤ ∑ w ∈ Finset.range J.n, (1 + szN J w) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hu)
  omega

theorem xoffN_succ_le_len (J : ListInstance) (u : ℕ) (hu : u < J.n) :
    offN J u + 1 + szN J u ≤ (encList J).length := by
  rw [← offN_succ]; exact xoffN_le_len J (u + 1) hu

theorem xnn_le_len (J : ListInstance) : 1 + J.n * J.n ≤ (encList J).length := by
  rw [encList_length, offN]; omega

theorem xforCost_mono_N {N N' S T : ℕ} (h : N ≤ N') : forCost N S T ≤ forCost N' S T := by
  unfold forCost; have := Nat.mul_le_mul_right (T + 4 + (1 + (S + 2)) + 2) h; omega

theorem encList_getD_zero (J : ListInstance) : (encList J).getD 0 0 = J.n := by
  rw [encList_eq]; rfl

noncomputable def FJ (I : ListInstance) (KEB : ℕ) (σ0 : ℕ → ℤ) : ListInstance :=
  fInst I (Kf (flOf KEB σ0) I)

theorem yOf_eq (I : ListInstance) (KEB : ℕ) (σ0 : ℕ → ℤ) : yOf I KEB σ0 = encList (FJ I KEB σ0) := rfl

section
variable {I : ListInstance} {src KEB dst W : ℕ} {σ0 : ℕ → ℤ}

theorem FF_upd_hi {σ : ℕ → ℤ} (h : FF dst σ0 σ) (a : ℕ) (z : ℤ) (ha : dst ≤ a) :
    FF dst σ0 (Function.update σ a z) := fun b hb hb' => by
  rw [Function.update_of_ne (by omega)]; exact h b hb hb'

theorem FF_upd_scr {σ : ℕ → ℤ} (h : FF dst σ0 σ) (a : ℕ) (z : ℤ) (h1 : 84 ≤ a) (h2 : a ≤ 92) :
    FF dst σ0 (Function.update σ a z) := fun b hb hb' => by
  rw [Function.update_of_ne (by omega)]; exact h b hb hb'

theorem FG_upd_low {σ : ℕ → ℤ} {m : ℕ} (h : FG I KEB dst σ0 m σ) (a : ℕ) (z : ℤ) (ha : a < dst) :
    FG I KEB dst σ0 m (Function.update σ a z) := by
  obtain ⟨h0, h1⟩ := h
  exact ⟨by rw [Function.update_of_ne (by omega)]; exact h0,
    fun j => by rw [Function.update_of_ne (by omega)]; exact h1 j⟩

theorem FG_write {σ : ℕ → ℤ} {m : ℕ} (h : FG I KEB dst σ0 m σ) :
    FG I KEB dst σ0 (m + 1)
      (Function.update σ (dst + 1 + m) ((yOf I KEB σ0).getD m 0)) := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨by rw [Function.update_of_ne (by omega)]; exact h0, fun j => ?_⟩
  by_cases hj : j = m
  · subst hj; simp
  · rw [Function.update_of_ne (by omega), h1 j]
    split_ifs <;> first | rfl | omega

theorem FF_const (hP : FPre I src KEB dst W σ0) {σ : ℕ → ℤ} (h : FF dst σ0 σ) :
    σ 81 = src ∧ σ 82 = KEB ∧ σ 83 = dst := by
  have hd : 100 ≤ dst := le_trans hP.hs100 (by have := hP.hsd; omega)
  exact ⟨(h 81 (by omega) (by omega)).trans hP.h81, (h 82 (by omega) (by omega)).trans hP.h82,
    (h 83 (by omega) (by omega)).trans hP.h83⟩

theorem FF_src (hP : FPre I src KEB dst W σ0) {σ : ℕ → ℤ} (h : FF dst σ0 σ) (j : ℕ)
    (hj : j < (encList I).length) : σ (src + j) = (encList I).getD j 0 := by
  have := hP.hsd; have := hP.hs100
  rw [h (src + j) (by omega) (by omega)]; exact hP.hsrc j hj

theorem FF_flag (hP : FPre I src KEB dst W σ0) {σ : ℕ → ℤ} (h : FF dst σ0 σ) (j : ℕ)
    (hj : j < (encList I).length) : σ (KEB + j) = flOf KEB σ0 j := by
  have := hP.hkd; have := hP.hk100
  rw [h (KEB + j) (by omega) (by omega)]; rfl

theorem len_y_le : (yOf I KEB σ0).length ≤ (encList I).length := length_fInst_le I _

def FB0 (j : ℕ) (σ : ℕ → ℤ) : Prop := FF dst σ0 σ ∧ σ 84 = I.n ∧ FG I KEB dst σ0 j σ

theorem fa_body (hP : FPre I src KEB dst W σ0) (j : ℕ) (hj : j < I.n * I.n + 1) :
    SHT W (.wr (.add (.add (.v 83) (.c 1)) (.v 85)) (.rd (.add (.v 81) (.v 85))))
      (fun σ => FB0 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) j σ ∧ σ 85 = j)
      (fun σ => FB0 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) (j + 1) σ ∧ σ 85 = j) 10 := by
  have hW := hP.hW; have hsd := hP.hsd; have hs := hP.hs100
  have hjl := xnn_le_len I
  apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
  rintro σ ⟨⟨hF, h84, hG⟩, h85⟩
  obtain ⟨c81, c82, c83⟩ := FF_const hP hF
  have ev : σ (src + j) = (yOf I KEB σ0).getD j 0 := by
    rw [FF_src hP hF j (by omega), yOf, enc_fInst_prefix I _ j (by omega)]
  simp only [wp, Ex.ok, Ex.eval, c81, c83, h85, xtn, xtn1]
  rw [ev]
  refine ⟨by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)),
    by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega, ?_⟩
  refine ⟨⟨FF_upd_hi hF _ _ (by omega), ?_, FG_write hG⟩, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h84
  · rw [Function.update_of_ne (by omega)]; exact h85

def FI2 (u : ℕ) (σ : ℕ → ℤ) : Prop :=
  FF dst σ0 σ ∧ σ 84 = I.n ∧ σ 87 = offN I u ∧ σ 88 = offN (FJ I KEB σ0) u ∧
    FG I KEB dst σ0 (offN (FJ I KEB σ0) u) σ

def FIC (u i : ℕ) (σ : ℕ → ℤ) : Prop :=
  FI2 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u σ ∧ σ 86 = u ∧ σ 92 = szN I u ∧
    σ 90 = (kl I (Kf (flOf KEB σ0) I) u i).length

def FIE (u i : ℕ) (σ : ℕ → ℤ) : Prop :=
  FF dst σ0 σ ∧ σ 84 = I.n ∧ σ 87 = offN I u ∧ σ 86 = u ∧ σ 92 = szN I u ∧
    σ 88 = offN (FJ I KEB σ0) u + 1 + (kl I (Kf (flOf KEB σ0) I) u i).length ∧
    FG I KEB dst σ0 (offN (FJ I KEB σ0) u + 1 + (kl I (Kf (flOf KEB σ0) I) u i).length) σ

theorem flag_eval (hP : FPre I src KEB dst W σ0) {σ : ℕ → ℤ} (hF : FF dst σ0 σ) (u i : ℕ)
    (hu : u < I.n) (hi : i < szN I u) (h87 : σ 87 = offN I u) (h91 : σ 91 = i) :
    FLG.ok W σ ∧ (FLG.eval σ = (Ex.c 1).eval σ ↔ Kf (flOf KEB σ0) I u (colN I u i)) := by
  have hW := hP.hW; have hkd := hP.hkd; have hs := hP.hk100
  have hl1 := xoffN_succ_le_len I u hu
  obtain ⟨c81, c82, c83⟩ := FF_const hP hF
  simp only [FLG, Ex.ok, Ex.eval, c82, h87, h91, xtn11]
  rw [show KEB + offN I u + 1 + i = KEB + (offN I u + 1 + i) by ring,
    FF_flag hP hF _ (by omega), Kf_iff _ I u i hi]
  refine ⟨by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), Iff.rfl⟩

theorem fcb_ht (hP : FPre I src KEB dst W σ0) (u i : ℕ) (hu : u < I.n) (hi : i < szN I u) :
    SHT W FCB (fun σ => FIC (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u i σ ∧ σ 91 = i)
      (fun σ => FIC (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u (i + 1) σ ∧ σ 91 = i) FCB.cost := by
  have hW := hP.hW; have hsd := hP.hsd
  have hl1 := xoffN_succ_le_len I u hu
  have hk : (kl I (Kf (flOf KEB σ0) I) u (i + 1)).length ≤ szN I u := by
    have := (kl_prefix I (Kf (flOf KEB σ0) I) u (i + 1) (szN I u) (by omega)).length_le
    rw [kl_full, length_lst] at this; have := szN_fInst_le I (Kf (flOf KEB σ0) I) u; omega
  apply SHT.ifEq (by simp [FLG, Ex.depth]) (by simp [Ex.depth])
    (fun σ ⟨⟨⟨hF, _, h87, _⟩, _⟩, h91⟩ => ⟨(flag_eval hP hF u i hu hi h87 h91).1, by simp only [Ex.ok, Int.natAbs_one]; omega⟩)
  · apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨⟨⟨hF, h84, h87, h88, hG⟩, h86, h92, h90⟩, h91⟩, e⟩
    have hK := (flag_eval hP hF u i hu hi h87 h91).2.mp e
    rw [kl_succ _ _ _ _ hi, if_pos hK, List.length_append, List.length_singleton] at hk
    simp only [Ex.ok, Ex.eval, h90]
    have hd : 100 ≤ dst := by have := hP.hs100; omega
    refine ⟨by norm_num, ⟨by norm_num, by simp only [Int.natAbs_one]; omega, by omega⟩,
      ⟨⟨FF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, ?_, FG_upd_low hG _ _ (by omega)⟩, ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h84
    · rw [Function.update_of_ne (by omega)]; exact h87
    · rw [Function.update_of_ne (by omega)]; exact h88
    · rw [Function.update_of_ne (by omega)]; exact h86
    · rw [Function.update_of_ne (by omega)]; exact h92
    · rw [Function.update_self, kl_succ _ _ _ _ hi, if_pos hK, List.length_append,
        List.length_singleton]; push_cast; ring
    · rw [Function.update_of_ne (by omega)]; exact h91
  · rintro σ ⟨⟨⟨hI2, h86, h92, h90⟩, h91⟩, e⟩
    have hK : ¬ Kf (flOf KEB σ0) I u (colN I u i) := fun hK => e ((flag_eval hP hI2.1 u i hu hi hI2.2.2.1 h91).2.mpr hK)
    exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨hI2, h86, h92, by rw [kl_succ _ _ _ _ hi, if_neg hK]; exact h90⟩, h91⟩, hr⟩)

theorem getD_snoc (l : List ℕ) (c : ℕ) : (l ++ [c]).getD l.length 0 = c := by simp

theorem kl_len_le (u i : ℕ) (hi : i ≤ szN I u) :
    (kl I (Kf (flOf KEB σ0) I) u i).length ≤ szN (FJ I KEB σ0) u := by
  have := (kl_prefix I (Kf (flOf KEB σ0) I) u i (szN I u) hi).length_le
  rw [FJ, szN_fInst]; exact this

theorem feb_ht (hP : FPre I src KEB dst W σ0) (u i : ℕ) (hu : u < I.n) (hi : i < szN I u) :
    SHT W FEB (fun σ => FIE (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u i σ ∧ σ 91 = i)
      (fun σ => FIE (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u (i + 1) σ ∧ σ 91 = i) FEB.cost := by
  have hW := hP.hW; have hsd := hP.hsd; have hs := hP.hs100
  have hd : 100 ≤ dst := by omega
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hl1 := xoffN_succ_le_len I u hu
  have hl2 := xoffN_succ_le_len (FJ I KEB σ0) u hu
  have hly : (encList (FJ I KEB σ0)).length ≤ (encList I).length := length_fInst_le I _
  have hk := kl_len_le (I := I) (KEB := KEB) (σ0 := σ0) u (i + 1) (by omega)
  apply SHT.ifEq (by simp [FLG, Ex.depth]) (by simp [Ex.depth])
    (fun σ ⟨⟨hF, _, h87, _⟩, h91⟩ => ⟨(flag_eval hP hF u i hu hi h87 h91).1,
      by simp only [Ex.ok, Int.natAbs_one]; omega⟩)
  · apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ le_rfl
    rintro σ ⟨⟨⟨hF, h84, h87, h86, h92, h88, hG⟩, h91⟩, e⟩
    have hK := (flag_eval hP hF u i hu hi h87 h91).2.mp e
    have ek : kl I (Kf (flOf KEB σ0) I) u (i + 1) = kl I (Kf (flOf KEB σ0) I) u i ++ [colN I u i] := by
      rw [kl_succ _ _ _ _ hi, if_pos hK]
    rw [ek, List.length_append, List.length_singleton] at hk
    obtain ⟨c81, c82, c83⟩ := FF_const hP hF
    set p := (kl I (Kf (flOf KEB σ0) I) u i).length with hp
    have ev : σ (src + offN I u + 1 + i) = (yOf I KEB σ0).getD (offN (FJ I KEB σ0) u + 1 + p) 0 := by
      rw [show src + offN I u + 1 + i = src + (offN I u + 1 + i) by ring, FF_src hP hF _ (by omega),
        encList_col I u i hu hi, yOf_eq, FJ, enc_fInst_col I _ u p hu (by rw [← FJ]; omega),
        prefix_getD (kl_prefix I _ u (i + 1) (szN I u) (by omega)) p (by rw [ek]; simp [hp]), ek, getD_snoc]
    simp only [wp, Ex.ok, Ex.eval, c81, c83, h87, h88, h91, xtn11, xtnA]
    rw [ev, Function.update_of_ne (show 88 ≠ dst + 1 + (offN (FJ I KEB σ0) u + 1 + p) by omega), h88]
    have hkk : (kl I (Kf (flOf KEB σ0) I) u (i + 1)).length = p + 1 := by
      rw [ek, List.length_append, List.length_singleton]
    refine ⟨by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)),
      by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), by omega,
      by norm_num, ⟨by norm_num, by simp only [Int.natAbs_one]; omega, by omega⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact FF_upd_scr (FF_upd_hi hF _ _ (by omega)) _ _ (by norm_num) (by norm_num)
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h84
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h87
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h86
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h92
    · rw [Function.update_self, hkk]; push_cast; ring
    · rw [hkk, show offN (FJ I KEB σ0) u + 1 + (p + 1) = offN (FJ I KEB σ0) u + 1 + p + 1 by ring]
      exact FG_upd_low (FG_write hG) _ _ (by omega)
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h91
  · rintro σ ⟨⟨⟨hF, h84, h87, h86, h92, h88, hG⟩, h91⟩, e⟩
    have hK : ¬ Kf (flOf KEB σ0) I u (colN I u i) := fun hK => e ((flag_eval hP hF u i hu hi h87 h91).2.mpr hK)
    have ek : kl I (Kf (flOf KEB σ0) I) u (i + 1) = kl I (Kf (flOf KEB σ0) I) u i := by
      rw [kl_succ _ _ _ _ hi, if_neg hK]
    exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨hF, h84, h87, h86, h92, by rw [ek]; exact h88,
      by rw [ek]; exact hG⟩, h91⟩, hr⟩)

theorem kl_zero (K : ℕ → ℕ → Prop) (u : ℕ) : kl I K u 0 = [] := by simp [kl]

def CFVB (L : ℕ) : ℕ := 5 + (2 + forCost L 1 FCB.cost) + 7 + 4 + forCost L 1 FEB.cost + 6

theorem fvb_ht (hP : FPre I src KEB dst W σ0) (u : ℕ) (hu : u < I.n) :
    SHT W FVB (fun σ => FI2 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u σ ∧ σ 86 = u)
      (fun σ => FI2 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) (u + 1) σ ∧ σ 86 = u)
      (CFVB (encList I).length) := by
  have hW := hP.hW; have hsd := hP.hsd; have hs := hP.hs100
  have hd : 100 ≤ dst := by omega
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hl1 := xoffN_succ_le_len I u hu
  have hl2 := xoffN_succ_le_len (FJ I KEB σ0) u hu
  have hly : (encList (FJ I KEB σ0)).length ≤ (encList I).length := length_fInst_le I _
  have hszJ : szN (FJ I KEB σ0) u = (kl I (Kf (flOf KEB σ0) I) u (szN I u)).length := by
    rw [FJ, szN_fInst]
  have a1 : SHT W (.asg 92 (.rd (.add (.v 81) (.v 87))))
      (fun σ => FI2 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u σ ∧ σ 86 = u)
      (fun σ => FI2 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u σ ∧ σ 86 = u ∧ σ 92 = szN I u) 5 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h84, h87, h88, hG⟩, h86⟩
    obtain ⟨c81, c82, c83⟩ := FF_const hP hF
    have ev : σ (src + offN I u) = szN I u := by
      rw [FF_src hP hF _ (by omega)]; exact encList_size I u hu
    simp only [Ex.ok, Ex.eval, c81, h87, xtn]
    refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num, by omega⟩, by omega⟩,
      ⟨FF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, ?_, FG_upd_low hG _ _ (by omega)⟩, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h84
    · rw [Function.update_of_ne (by omega)]; exact h87
    · rw [Function.update_of_ne (by omega)]; exact h88
    · rw [Function.update_of_ne (by omega)]; exact h86
    · rw [Function.update_self, ev]
  have a2 : SHT W (.asg 90 (.c 0))
      (fun σ => FI2 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u σ ∧ σ 86 = u ∧ σ 92 = szN I u)
      (FIC (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u 0) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h84, h87, h88, hG⟩, h86, h92⟩
    simp only [Ex.ok, Ex.eval]
    refine ⟨by norm_num, by norm_num,
      ⟨FF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, ?_, FG_upd_low hG _ _ (by omega)⟩, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h84
    · rw [Function.update_of_ne (by omega)]; exact h87
    · rw [Function.update_of_ne (by omega)]; exact h88
    · rw [Function.update_of_ne (by omega)]; exact h86
    · rw [Function.update_of_ne (by omega)]; exact h92
    · rw [Function.update_self, kl_zero]; rfl
  have FIC_upd : ∀ i σ (z : ℤ), FIC (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u i σ →
      FIC (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u i (Function.update σ 91 z) := by
    rintro i σ z ⟨⟨hF, h84, h87, h88, hG⟩, h86, h92, h90⟩
    refine ⟨⟨FF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, ?_, FG_upd_low hG _ _ (by omega)⟩, ?_, ?_, ?_⟩
    all_goals (rw [Function.update_of_ne (by omega)]; assumption)
  have a3 := SHT.forL (W := W) (i := 91) (hi := .v 92) (body := FCB)
    (P := FIC (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u 0) (szN I u)
    (fun i σ => FIC (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u i σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ h => FIC_upd 0 σ 0 h)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, h.2.2.1]⟩)
    (fun j σ z h => FIC_upd j σ z h)
    (fun j hj => fcb_ht hP u j hu hj)
  have a4 : SHT W (.wr (.add (.add (.v 83) (.c 1)) (.v 88)) (.v 90))
      (fun σ => FIC (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u (szN I u) σ ∧ σ 91 = (szN I u : ℕ))
      (fun σ => FF dst σ0 σ ∧ σ 84 = I.n ∧ σ 87 = offN I u ∧ σ 86 = u ∧ σ 92 = szN I u ∧
        σ 88 = offN (FJ I KEB σ0) u ∧ FG I KEB dst σ0 (offN (FJ I KEB σ0) u + 1) σ) 7 := by
    apply SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth])
    rintro σ ⟨⟨⟨hF, h84, h87, h88, hG⟩, h86, h92, h90⟩, _⟩
    obtain ⟨c81, c82, c83⟩ := FF_const hP hF
    have ev : ((kl I (Kf (flOf KEB σ0) I) u (szN I u)).length : ℤ) =
        (yOf I KEB σ0).getD (offN (FJ I KEB σ0) u) 0 := by
      rw [yOf_eq, FJ, enc_fInst_count I _ u hu]
    simp only [Ex.ok, Ex.eval, c83, h88, h90, xtn1]
    rw [ev]
    refine ⟨by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)),
      by norm_num, by omega, FF_upd_hi hF _ _ (by omega), ?_, ?_, ?_, ?_, ?_, FG_write hG⟩
    all_goals (rw [Function.update_of_ne (by omega)]; assumption)
  have a5 : SHT W (.asg 88 (.add (.v 88) (.c 1)))
      (fun σ => FF dst σ0 σ ∧ σ 84 = I.n ∧ σ 87 = offN I u ∧ σ 86 = u ∧ σ 92 = szN I u ∧
        σ 88 = offN (FJ I KEB σ0) u ∧ FG I KEB dst σ0 (offN (FJ I KEB σ0) u + 1) σ)
      (FIE (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u 0) 4 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h84, h87, h86, h92, h88, hG⟩
    simp only [Ex.ok, Ex.eval, h88]
    refine ⟨by norm_num, ⟨by norm_num, by simp only [Int.natAbs_one]; omega, by omega⟩,
      FF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h84
    · rw [Function.update_of_ne (by omega)]; exact h87
    · rw [Function.update_of_ne (by omega)]; exact h86
    · rw [Function.update_of_ne (by omega)]; exact h92
    · rw [Function.update_self, kl_zero, List.length_nil]; push_cast; ring
    · rw [kl_zero, List.length_nil, Nat.add_zero]; exact FG_upd_low hG _ _ (by omega)
  have FIE_upd : ∀ i σ (z : ℤ), FIE (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u i σ →
      FIE (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u i (Function.update σ 91 z) := by
    rintro i σ z ⟨hF, h84, h87, h86, h92, h88, hG⟩
    refine ⟨FF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_, FG_upd_low hG _ _ (by omega)⟩
    all_goals (rw [Function.update_of_ne (by omega)]; assumption)
  have a6 := SHT.forL (W := W) (i := 91) (hi := .v 92) (body := FEB)
    (P := FIE (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u 0) (szN I u)
    (fun i σ => FIE (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u i σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ h => FIE_upd 0 σ 0 h)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, h.2.2.2.2.1]⟩)
    (fun j σ z h => FIE_upd j σ z h)
    (fun j hj => feb_ht hP u j hu hj)
  have a7 : SHT W (.asg 87 (.add (.add (.v 87) (.c 1)) (.v 92)))
      (fun σ => FIE (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u (szN I u) σ ∧ σ 91 = (szN I u : ℕ))
      (fun σ => FI2 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) (u + 1) σ ∧ σ 86 = u) 6 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h84, h87, h86, h92, h88, hG⟩, _⟩
    have eJ : offN (FJ I KEB σ0) (u + 1) =
        offN (FJ I KEB σ0) u + 1 + (kl I (Kf (flOf KEB σ0) I) u (szN I u)).length := by
      rw [offN_succ, hszJ]
    simp only [Ex.ok, Ex.eval, h87, h92]
    refine ⟨by norm_num, ⟨⟨by norm_num, by simp only [Int.natAbs_one]; omega, by omega⟩, by norm_num, by omega⟩,
      ⟨FF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h84
    · rw [Function.update_self, offN_succ]; push_cast; ring
    · rw [Function.update_of_ne (by omega), eJ]; exact h88
    · rw [eJ]; exact FG_upd_low hG _ _ (by omega)
    · rw [Function.update_of_ne (by omega)]; exact h86
  refine (SHT.seq a1 (SHT.seq (SHT.seq a2 a3) (SHT.seq a4 (SHT.seq a5 (SHT.seq a6 a7))))).cost_le ?_
  unfold CFVB
  have m1 := xforCost_mono_N (S := 1) (T := FCB.cost) (show szN I u ≤ (encList I).length by omega)
  have m2 := xforCost_mono_N (S := 1) (T := FEB.cost) (show szN I u ≤ (encList I).length by omega)
  simp only [Ex.size] at m1 m2 ⊢
  omega

def CFILTER (n L : ℕ) : ℕ := 3 + forCost (n * n + 1) 5 10 + 12 + forCost n 1 (CFVB L) + 3

theorem filter_ht (hP : FPre I src KEB dst W σ0) :
    SHT W FILTER (· = σ0)
      (fun σ => FF dst σ0 σ ∧ σ dst = (yOf I KEB σ0).length ∧
        ∀ j, σ (dst + 1 + j) = if j < (yOf I KEB σ0).length then (yOf I KEB σ0).getD j 0 else 0)
      (CFILTER I.n (encList I).length) := by
  have hW := hP.hW; have hsd := hP.hsd; have hs := hP.hs100
  have hd : 100 ≤ dst := by omega
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hnn := xnn_le_len I
  have hn2 : I.n ≤ I.n * I.n := Nat.le_mul_self _
  have hly : (encList (FJ I KEB σ0)).length ≤ (encList I).length := length_fInst_le I _
  have s0 : SHT W (.asg 84 (.rd (.v 81))) (· = σ0)
      (FB0 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) 0) 3 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    have hF : FF dst σ (σ) := fun _ _ _ => rfl
    obtain ⟨c81, _, _⟩ := FF_const hP hF
    have ev : σ src = I.n := by
      have := FF_src hP hF 0 (by omega); rw [Nat.add_zero] at this
      rw [this, encList_getD_zero]
    simp only [Ex.ok, Ex.eval, c81, xtn0]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, FF_upd_scr hF _ _ (by norm_num) (by norm_num), ?_, ?_, fun j => ?_⟩
    · rw [Function.update_self, ev]
    · rw [Function.update_of_ne (by omega)]; exact hP.hfresh _ le_rfl
    · rw [Function.update_of_ne (by omega), if_neg (by omega)]; exact hP.hfresh _ (by omega)
  have s1 := SHT.forL (W := W) (i := 85) (hi := .add (.mul (.v 84) (.v 84)) (.c 1))
    (body := .wr (.add (.add (.v 83) (.c 1)) (.v 85)) (.rd (.add (.v 81) (.v 85))))
    (P := FB0 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) 0) (I.n * I.n + 1)
    (fun j σ => FB0 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) j σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨hF, h84, hG⟩ => ⟨FF_upd_scr hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h84, FG_upd_low hG _ _ (by omega)⟩)
    (fun j σ _ ⟨hF, h84, _⟩ => by
      have hm : ((I.n : ℤ) * I.n) = ((I.n * I.n : ℕ) : ℤ) := by push_cast; ring
      simp only [Ex.ok, Ex.eval, h84, hm]
      refine ⟨⟨⟨by norm_num, by norm_num, by simp only [Int.natAbs_natCast]; omega⟩,
        by simp only [Int.natAbs_one]; omega, by omega⟩, by push_cast; ring⟩)
    (fun j σ z ⟨hF, h84, hG⟩ => ⟨FF_upd_scr hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h84, FG_upd_low hG _ _ (by omega)⟩)
    (fun j hj => fa_body hP j hj)
  have s2 : SHT W (.seq (.asg 87 (.add (.mul (.v 84) (.v 84)) (.c 1)))
      (.asg 88 (.add (.mul (.v 84) (.v 84)) (.c 1))))
      (fun σ => FB0 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) (I.n * I.n + 1) σ ∧
        σ 85 = (I.n * I.n + 1 : ℕ))
      (FI2 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) 0) 12 := by
    apply SHT.of_wp (by simp [St.dok, Ex.depth]) _ (by simp [St.cost, Ex.size])
    rintro σ ⟨⟨hF, h84, hG⟩, _⟩
    have e0 : offN I 0 = I.n * I.n + 1 := by simp [offN]; ring
    have e0' : offN (FJ I KEB σ0) 0 = I.n * I.n + 1 := by simp [offN, FJ, fInst_n]; ring
    have hm : ((I.n : ℤ) * I.n) = ((I.n * I.n : ℕ) : ℤ) := by push_cast; ring
    simp only [wp, Ex.ok, Ex.eval, h84, hm]
    rw [Function.update_of_ne (by norm_num)]
    simp only [h84, hm]
    refine ⟨by norm_num, ⟨⟨by norm_num, by norm_num, by simp only [Int.natAbs_natCast]; omega⟩,
        by simp only [Int.natAbs_one]; omega, by omega⟩, by norm_num,
      ⟨⟨by norm_num, by norm_num, by simp only [Int.natAbs_natCast]; omega⟩,
        by simp only [Int.natAbs_one]; omega, by omega⟩,
      FF_upd_scr (FF_upd_scr hF _ _ (by norm_num) (by norm_num)) _ _ (by norm_num) (by norm_num),
      ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]; exact h84
    · rw [Function.update_of_ne (by norm_num), Function.update_self, e0]; push_cast; ring
    · rw [Function.update_self, e0']; push_cast; ring
    · rw [e0']; exact FG_upd_low (FG_upd_low hG _ _ (by omega)) _ _ (by omega)
  have s3 := SHT.forL (W := W) (i := 86) (hi := .v 84) (body := FVB)
    (P := FI2 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) 0) I.n
    (fun u σ => FI2 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) u σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨hF, h84, h87, h88, hG⟩ => ⟨FF_upd_scr hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h84,
      by rw [Function.update_of_ne (by norm_num)]; exact h87,
      by rw [Function.update_of_ne (by norm_num)]; exact h88, FG_upd_low hG _ _ (by omega)⟩)
    (fun j σ _ ⟨hF, h84, _⟩ => ⟨by simp [Ex.ok], by simp [Ex.eval, h84]⟩)
    (fun j σ z ⟨hF, h84, h87, h88, hG⟩ => ⟨FF_upd_scr hF _ _ (by norm_num) (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h84,
      by rw [Function.update_of_ne (by norm_num)]; exact h87,
      by rw [Function.update_of_ne (by norm_num)]; exact h88, FG_upd_low hG _ _ (by omega)⟩)
    (fun u hu => fvb_ht hP u hu)
  have s4 : SHT W (.wr (.v 83) (.v 88))
      (fun σ => FI2 (I := I) (KEB := KEB) (dst := dst) (σ0 := σ0) I.n σ ∧ σ 86 = I.n)
      (fun σ => FF dst σ0 σ ∧ σ dst = (yOf I KEB σ0).length ∧
        ∀ j, σ (dst + 1 + j) = if j < (yOf I KEB σ0).length then (yOf I KEB σ0).getD j 0 else 0) 3 := by
    apply SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h84, h87, h88, hG⟩, _⟩
    obtain ⟨_, _, c83⟩ := FF_const hP hF
    have el : offN (FJ I KEB σ0) I.n = (yOf I KEB σ0).length := by
      rw [yOf_eq, encList_length]; rfl
    simp only [Ex.ok, Ex.eval, c83, h88]
    refine ⟨by norm_num, by norm_num, by omega, ?_⟩
    rw [Int.toNat_natCast, el]
    rw [el] at hG
    obtain ⟨_, hG1⟩ := hG
    refine ⟨FF_upd_hi hF _ _ le_rfl, by rw [Function.update_self], fun j => ?_⟩
    rw [Function.update_of_ne (by omega), hG1 j]
  exact (SHT.seq s0 (SHT.seq s1 (SHT.seq s2 (SHT.seq s3 s4)))).cost_le (by simp [CFILTER, Ex.size]; omega)

end

end KColoringFaster.ListBootstrap.XL
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.XL
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

def MemOK (I : ListInstance) (y : List ℤ) (v : ℕ) : Prop :=
  ∃ i, i < szN I v ∧ (colN I v i : ℤ) = y.getD v 0

def EdgeOK (I : ListInstance) (y : List ℤ) (u w : ℕ) : Prop :=
  adjN I u w → y.getD u 0 ≠ y.getD w 0

def VOK (I : ListInstance) (y : List ℤ) : Prop :=
  y.length = I.n ∧ (∀ v, v < I.n → MemOK I y v) ∧ ∀ u, u < I.n → ∀ w, w < I.n → EdgeOK I y u w

theorem mem_LN_iff (I : ListInstance) (v c : ℕ) :
    c ∈ LN I v ↔ ∃ i, i < szN I v ∧ colN I v i = c := by
  rw [← Finset.mem_sort (· ≤ ·), List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, e⟩
    refine ⟨i, by rwa [Finset.length_sort] at hi, ?_⟩
    rw [colN, List.getD_eq_getElem _ _ hi, e]
  · rintro ⟨i, hi, e⟩
    have hi' : i < ((LN I v).sort (· ≤ ·)).length := by rwa [Finset.length_sort]
    refine ⟨i, hi', ?_⟩
    rw [← e, colN, List.getD_eq_getElem _ _ hi']

theorem LN_of_lt (I : ListInstance) (v : ℕ) (hv : v < I.n) : LN I v = I.L ⟨v, hv⟩ := by
  simp [LN, hv]

theorem encColoring_getD {n : ℕ} (c : Fin n → ℕ) (v : ℕ) (hv : v < n) :
    (encColoring c).getD v 0 = c ⟨v, hv⟩ := by
  rw [encColoring, List.getD_eq_getElem _ _ (by simp; exact hv)]
  simp

theorem VOK_iff (I : ListInstance) (y : List ℤ) : VOK I y ↔ IsColoringOutput I y := by
  constructor
  · rintro ⟨hl, hm, he⟩
    have hnn : ∀ v, v < I.n → 0 ≤ y.getD v 0 := by
      intro v hv; obtain ⟨i, _, e⟩ := hm v hv; rw [← e]; positivity
    refine ⟨fun v => (y.getD v.val 0).toNat, ⟨fun v => ?_, fun u w huw => ?_⟩, ?_⟩
    · obtain ⟨i, hi, e⟩ := hm v.val v.isLt
      rw [← LN_of_lt I v.val v.isLt, mem_LN_iff]
      refine ⟨i, hi, ?_⟩
      show colN I v.val i = (y.getD v.val 0).toNat
      rw [← e]; simp
    · intro h
      have := he u.val u.isLt w.val w.isLt ⟨u.isLt, w.isLt, huw⟩
      apply this
      have h1 := hnn u.val u.isLt; have h2 := hnn w.val w.isLt
      have : ((y.getD u.val 0).toNat : ℤ) = ((y.getD w.val 0).toNat : ℤ) := by
        exact_mod_cast h
      rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    · apply List.ext_getElem (by simp [encColoring, hl])
      intro v h1 h2
      rw [hl] at h1
      have := encColoring_getD (fun v : Fin I.n => (y.getD v.val 0).toNat) v h1
      rw [List.getD_eq_getElem _ _ h2] at this
      rw [this, ← List.getD_eq_getElem _ 0 (by omega)]
      simp only
      rw [Int.toNat_of_nonneg (hnn v h1)]
  · rintro ⟨c, ⟨hmem, hadj⟩, rfl⟩
    refine ⟨by simp [encColoring], fun v hv => ?_, fun u hu w hw h => ?_⟩
    · have := hmem ⟨v, hv⟩
      rw [← LN_of_lt I v hv, mem_LN_iff] at this
      obtain ⟨i, hi, e⟩ := this
      exact ⟨i, hi, by rw [encColoring_getD c v hv, e]⟩
    · obtain ⟨hu', hw', ha⟩ := h
      rw [encColoring_getD c u hu, encColoring_getD c w hw]
      exact_mod_cast hadj _ _ ha

def MB : St := St.ifEq (.rd (.add (.add (.v 105) (.c 1)) (.v 107)))
  (.rd (.add (.add (.v 102) (.c 1)) (.v 106))) (.asg 109 (.c 1)) .skip
def MCHK : St := St.ifEq (.v 109) (.c 0) (.asg 100 (.c 0)) .skip
def MEMB : St := .seq (.asg 108 (.rd (.v 105))) (.seq (.asg 109 (.c 0))
  (.seq (St.forL 107 (.v 108) MB) (.seq MCHK (.asg 105 (.add (.add (.v 105) (.c 1)) (.v 108))))))
def ADJE : Ex := .rd (.add (.add (.add (.v 101) (.c 1)) (.mul (.v 106) (.v 104))) (.v 107))
def EDGEB : St := St.ifEq ADJE (.c 1)
  (St.ifEq (.rd (.add (.add (.v 102) (.c 1)) (.v 106))) (.rd (.add (.add (.v 102) (.c 1)) (.v 107)))
    (.asg 100 (.c 0)) .skip) .skip
def VBODY : St := .seq (.asg 105 (.add (.add (.v 101) (.c 1)) (.mul (.v 104) (.v 104))))
  (.seq (St.forL 106 (.v 104) MEMB) (St.forL 106 (.v 104) (St.forL 107 (.v 104) EDGEB)))
def VERIFY : St := .seq (.asg 100 (.c 1)) (.seq (.asg 103 (.rd (.v 102))) (.seq (.asg 104 (.rd (.v 101)))
  (St.ifEq (.v 103) (.v 104) VBODY (.asg 100 (.c 0)))))

noncomputable def bit (p : Prop) : ℤ := if p then 1 else 0

structure VPre (I : ListInstance) (y : List ℤ) (src yb W : ℕ) (σ0 : ℕ → ℤ) : Prop where
  h101 : σ0 101 = src
  h102 : σ0 102 = yb
  hsrc : ∀ j, j < (encList I).length → σ0 (src + j) = (encList I).getD j 0
  hyl : y.length = (σ0 yb).toNat
  hy : ∀ j, j < y.length → σ0 (yb + 1 + j) = y.getD j 0
  hs : 110 ≤ src
  hyb : 110 ≤ yb
  hW : src + (encList I).length + yb + y.length + 100 < 2 ^ W

def VF (σ0 σ : ℕ → ℤ) : Prop := ∀ a, a ≠ 100 → (a < 103 ∨ 109 < a) → σ a = σ0 a

theorem VF_upd {σ0 σ : ℕ → ℤ} (h : VF σ0 σ) (a : ℕ) (z : ℤ) (h1 : a = 100 ∨ (103 ≤ a ∧ a ≤ 109)) :
    VF σ0 (Function.update σ a z) := fun b hb hb' => by
  rw [Function.update_of_ne (by omega)]; exact h b hb hb'

section
variable {I : ListInstance} {y : List ℤ} {src yb W : ℕ} {σ0 : ℕ → ℤ}

theorem VF_src (hP : VPre I y src yb W σ0) {σ : ℕ → ℤ} (h : VF σ0 σ) (j : ℕ)
    (hj : j < (encList I).length) : σ (src + j) = (encList I).getD j 0 := by
  have := hP.hs; rw [h _ (by omega) (by omega)]; exact hP.hsrc j hj

theorem VF_y (hP : VPre I y src yb W σ0) {σ : ℕ → ℤ} (h : VF σ0 σ) (j : ℕ)
    (hj : j < y.length) : σ (yb + 1 + j) = y.getD j 0 := by
  have := hP.hyb; rw [h _ (by omega) (by omega)]; exact hP.hy j hj

theorem VF_regs (hP : VPre I y src yb W σ0) {σ : ℕ → ℤ} (h : VF σ0 σ) :
    σ 101 = src ∧ σ 102 = yb :=
  ⟨(h 101 (by norm_num) (by norm_num)).trans hP.h101, (h 102 (by norm_num) (by norm_num)).trans hP.h102⟩

theorem bit_and_false {p q : Prop} (hq : ¬ q) : (0 : ℤ) = bit (p ∧ q) := by simp [bit, hq]
theorem bit_and_true {p q : Prop} (hq : q) : bit p = bit (p ∧ q) := by simp [bit, hq]

def MI (I : ListInstance) (y : List ℤ) (src : ℕ) (σ0 : ℕ → ℤ) (u : ℕ) (σ : ℕ → ℤ) : Prop :=
  VF σ0 σ ∧ σ 103 = y.length ∧ σ 104 = I.n ∧ σ 105 = src + offN I u ∧
    σ 100 = bit (∀ v, v < u → MemOK I y v)

def MJ (I : ListInstance) (y : List ℤ) (src : ℕ) (σ0 : ℕ → ℤ) (u i : ℕ) (σ : ℕ → ℤ) : Prop :=
  MI I y src σ0 u σ ∧ σ 106 = u ∧ σ 108 = szN I u ∧
    σ 109 = bit (∃ i', i' < i ∧ (colN I u i' : ℤ) = y.getD u 0)

theorem mb_ht (hP : VPre I y src yb W σ0) (hl : y.length = I.n) (u i : ℕ) (hu : u < I.n)
    (hi : i < szN I u) :
    SHT W MB (fun σ => MJ I y src σ0 u i σ ∧ σ 107 = i)
      (fun σ => MJ I y src σ0 u (i + 1) σ ∧ σ 107 = i) MB.cost := by
  have hW := hP.hW; have hs := hP.hs; have hyb := hP.hyb
  have hl1 := xoffN_succ_le_len I u hu
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have key : ∀ σ, MJ I y src σ0 u i σ → σ 107 = i →
      (Ex.eval σ (.rd (.add (.add (.v 105) (.c 1)) (.v 107))) = (colN I u i : ℤ)) ∧
      (Ex.eval σ (.rd (.add (.add (.v 102) (.c 1)) (.v 106))) = y.getD u 0) ∧
      Ex.ok W σ (.rd (.add (.add (.v 105) (.c 1)) (.v 107))) ∧
      Ex.ok W σ (.rd (.add (.add (.v 102) (.c 1)) (.v 106))) := by
    rintro σ ⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩ h107
    obtain ⟨c101, c102⟩ := VF_regs hP hF
    simp only [Ex.ok, Ex.eval, h105, h107, c102, h106]
    have e1 : ((src : ℤ) + (offN I u : ℕ) + 1 + (i : ℤ)).toNat = src + (offN I u + 1 + i) := by omega
    have e2 : ((yb : ℤ) + 1 + (u : ℤ)).toNat = yb + 1 + u := by omega
    push_cast
    rw [e1, e2, VF_src hP hF _ (by omega), encList_col I u i hu hi, VF_y hP hF _ (by omega)]
    refine ⟨?_, ?_, by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)),
      by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega))⟩
    all_goals rfl
  apply SHT.ifEq (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ ⟨h, h107⟩ => ⟨(key σ h h107).2.2.1, (key σ h h107).2.2.2⟩)
  · apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩, h107⟩, e⟩
    obtain ⟨k1, k2, _, _⟩ := key σ ⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩ h107
    rw [k1, k2] at e
    refine ⟨by norm_num, by simp only [Ex.ok, Int.natAbs_one]; omega,
      ⟨⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h103
    · rw [Function.update_of_ne (by norm_num)]; exact h104
    · rw [Function.update_of_ne (by norm_num)]; exact h105
    · rw [Function.update_of_ne (by norm_num)]; exact h100
    · rw [Function.update_of_ne (by norm_num)]; exact h106
    · rw [Function.update_of_ne (by norm_num)]; exact h108
    · rw [Function.update_self]; simp only [Ex.eval, bit]
      rw [if_pos ⟨i, by omega, e⟩]
    · rw [Function.update_of_ne (by norm_num)]; exact h107
  · rintro σ ⟨⟨⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩, h107⟩, e⟩
    obtain ⟨k1, k2, _, _⟩ := key σ ⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩ h107
    rw [k1, k2] at e
    have eq : (∃ i', i' < i + 1 ∧ (colN I u i' : ℤ) = y.getD u 0) ↔
        (∃ i', i' < i ∧ (colN I u i' : ℤ) = y.getD u 0) := by
      constructor
      · rintro ⟨i', h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
        · exact ⟨i', h, h2⟩
        · subst h; exact absurd h2 e
      · rintro ⟨i', h1, h2⟩; exact ⟨i', by omega, h2⟩
    exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨⟨hF, h103, h104, h105, h100⟩, h106, h108,
      by rw [h109, bit, bit, eq]⟩, h107⟩, hr⟩)

def CMEMB (L : ℕ) : ℕ := 3 + 2 + forCost L 1 MB.cost + MCHK.cost + 6

theorem memb_ht (hP : VPre I y src yb W σ0) (hl : y.length = I.n) (u : ℕ) (hu : u < I.n) :
    SHT W MEMB (fun σ => MI I y src σ0 u σ ∧ σ 106 = u)
      (fun σ => MI I y src σ0 (u + 1) σ ∧ σ 106 = u) (CMEMB (encList I).length) := by
  have hW := hP.hW; have hs := hP.hs; have hyb := hP.hyb
  have hl1 := xoffN_succ_le_len I u hu
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have m1 : SHT W (.asg 108 (.rd (.v 105))) (fun σ => MI I y src σ0 u σ ∧ σ 106 = u)
      (fun σ => MI I y src σ0 u σ ∧ σ 106 = u ∧ σ 108 = szN I u) 3 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h103, h104, h105, h100⟩, h106⟩
    have ev : σ (src + offN I u) = szN I u := by
      rw [VF_src hP hF _ (by omega)]; exact encList_size I u hu
    simp only [Ex.ok, Ex.eval, h105]
    push_cast
    rw [xtn, ev]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, ⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals first
      | (rw [Function.update_self])
      | (rw [Function.update_of_ne (by norm_num)]; assumption)
  have m2 : SHT W (.asg 109 (.c 0)) (fun σ => MI I y src σ0 u σ ∧ σ 106 = u ∧ σ 108 = szN I u)
      (MJ I y src σ0 u 0) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h103, h104, h105, h100⟩, h106, h108⟩
    refine ⟨by norm_num, by simp [Ex.ok], ⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals first
      | (rw [Function.update_self]; simp [Ex.eval, bit])
      | (rw [Function.update_of_ne (by norm_num)]; assumption)
  have MJ_upd : ∀ i σ (z : ℤ), MJ I y src σ0 u i σ → MJ I y src σ0 u i (Function.update σ 107 z) := by
    rintro i σ z ⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩
    refine ⟨⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals (rw [Function.update_of_ne (by norm_num)]; assumption)
  have m3 := SHT.forL (W := W) (i := 107) (hi := .v 108) (body := MB)
    (P := MJ I y src σ0 u 0) (szN I u) (fun i σ => MJ I y src σ0 u i σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ h => MJ_upd 0 σ 0 h)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, h.2.2.1]⟩)
    (fun j σ z h => MJ_upd j σ z h)
    (fun j hj => mb_ht hP hl u j hu hj)
  have m4 : SHT W MCHK (fun σ => MJ I y src σ0 u (szN I u) σ ∧ σ 107 = (szN I u : ℕ))
      (fun σ => VF σ0 σ ∧ σ 103 = y.length ∧ σ 104 = I.n ∧ σ 105 = src + offN I u ∧
        σ 100 = bit (∀ v, v < u + 1 → MemOK I y v) ∧ σ 106 = u ∧ σ 108 = szN I u) MCHK.cost := by
    have eqv : (∀ v, v < u + 1 → MemOK I y v) ↔ (∀ v, v < u → MemOK I y v) ∧ MemOK I y u := by
      constructor
      · intro h; exact ⟨fun v hv => h v (by omega), h u (by omega)⟩
      · rintro ⟨h1, h2⟩ v hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | h
        · exact h1 v h
        · subst h; exact h2
    apply SHT.ifEq (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok]⟩)
    · apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩, h107⟩, e⟩
      have hn : ¬ MemOK I y u := by
        rintro ⟨i, hi, he⟩
        simp only [Ex.eval, h109, bit] at e
        rw [if_pos ⟨i, hi, he⟩] at e; norm_num at e
      refine ⟨by norm_num, by simp [Ex.ok], VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals first
        | (rw [Function.update_self]; simp only [Ex.eval]; rw [eqv]; exact bit_and_false hn)
        | (rw [Function.update_of_ne (by norm_num)]; assumption)
    · rintro σ ⟨⟨⟨⟨hF, h103, h104, h105, h100⟩, h106, h108, h109⟩, h107⟩, e⟩
      have hm : MemOK I y u := by
        by_contra hn
        simp only [Ex.eval, h109, bit] at e
        rw [if_neg (fun ⟨i, hi, he⟩ => hn ⟨i, hi, he⟩)] at e; exact e rfl
      exact (HT.skip _).post (fun r hr => ⟨σ, ⟨hF, h103, h104, h105,
        by rw [h100, eqv]; exact bit_and_true hm, h106, h108⟩, hr⟩)
  have m5 : SHT W (.asg 105 (.add (.add (.v 105) (.c 1)) (.v 108)))
      (fun σ => VF σ0 σ ∧ σ 103 = y.length ∧ σ 104 = I.n ∧ σ 105 = src + offN I u ∧
        σ 100 = bit (∀ v, v < u + 1 → MemOK I y v) ∧ σ 106 = u ∧ σ 108 = szN I u)
      (fun σ => MI I y src σ0 (u + 1) σ ∧ σ 106 = u) 6 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h103, h104, h105, h100, h106, h108⟩
    simp only [Ex.ok, Ex.eval, h105, h108]
    refine ⟨by norm_num, ⟨⟨by norm_num, by simp only [Int.natAbs_one]; omega, by omega⟩, by norm_num, by omega⟩,
      ⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h103
    · rw [Function.update_of_ne (by norm_num)]; exact h104
    · rw [Function.update_self, offN_succ]; push_cast; ring
    · rw [Function.update_of_ne (by norm_num)]; exact h100
    · rw [Function.update_of_ne (by norm_num)]; exact h106
  refine (SHT.seq m1 (SHT.seq m2 (SHT.seq m3 (SHT.seq m4 m5)))).cost_le ?_
  unfold CMEMB
  have := xforCost_mono_N (S := 1) (T := MB.cost) (show szN I u ≤ (encList I).length by omega)
  simp only [Ex.size] at this ⊢
  omega

def EP (I : ListInstance) (y : List ℤ) (u w : ℕ) : Prop :=
  ∀ u' w', u' < I.n → w' < I.n → (u' < u ∨ (u' = u ∧ w' < w)) → EdgeOK I y u' w'

theorem EP_succ (u w : ℕ) (hu : u < I.n) (hw : w < I.n) :
    EP I y u (w + 1) ↔ EP I y u w ∧ EdgeOK I y u w := by
  constructor
  · intro h; exact ⟨fun u' w' h1 h2 h3 => h u' w' h1 h2 (by omega), h u w hu hw (by omega)⟩
  · rintro ⟨h, he⟩ u' w' h1 h2 h3
    by_cases e : u' = u ∧ w' = w
    · obtain ⟨rfl, rfl⟩ := e; exact he
    · exact h u' w' h1 h2 (by omega)

theorem EP_row (u : ℕ) : EP I y u I.n ↔ EP I y (u + 1) 0 := by
  constructor
  · intro h u' w' h1 h2 h3; exact h u' w' h1 h2 (by omega)
  · intro h u' w' h1 h2 h3; exact h u' w' h1 h2 (by omega)

def EI (I : ListInstance) (σ0 : ℕ → ℤ) (y : List ℤ) (u w : ℕ) (σ : ℕ → ℤ) : Prop :=
  VF σ0 σ ∧ σ 104 = I.n ∧ σ 106 = u ∧
    σ 100 = bit ((∀ v, v < I.n → MemOK I y v) ∧ EP I y u w)

theorem adjN_iff (u w : ℕ) (hu : u < I.n) (hw : w < I.n) :
    adjN I u w ↔ I.G.Adj ⟨u, hu⟩ ⟨w, hw⟩ :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hu, hw, h⟩⟩

theorem edgeb_ht (hP : VPre I y src yb W σ0) (hl : y.length = I.n) (u w : ℕ) (hu : u < I.n)
    (hw : w < I.n) :
    SHT W EDGEB (fun σ => EI I σ0 y u w σ ∧ σ 107 = w)
      (fun σ => EI I σ0 y u (w + 1) σ ∧ σ 107 = w) EDGEB.cost := by
  have hW := hP.hW; have hs := hP.hs; have hyb := hP.hyb
  have hnn := xnn_le_len I
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hun : u * I.n + w < I.n * I.n := by nlinarith
  have hun' : u * I.n ≤ I.n * I.n := by nlinarith
  have kA : ∀ σ, EI I σ0 y u w σ → σ 107 = w →
      Ex.ok W σ ADJE ∧ (Ex.eval σ ADJE = Ex.eval σ (.c 1) ↔ adjN I u w) := by
    rintro σ ⟨hF, h104, h106, _⟩ h107
    obtain ⟨c101, _⟩ := VF_regs hP hF
    simp only [ADJE, Ex.ok, Ex.eval, c101, h104, h106, h107]
    have e1 : ((src : ℤ) + 1 + (u : ℤ) * (I.n : ℤ) + (w : ℤ)).toNat = src + (1 + u * I.n + w) := by
      have : ((u : ℤ) * (I.n : ℤ)) = ((u * I.n : ℕ) : ℤ) := by push_cast; ring
      rw [this]; omega
    rw [e1, VF_src hP hF _ (by omega), encList_adj I u w hu hw, adjN_iff u w hu hw]
    have hm : ((u : ℤ) * (I.n : ℤ)) = ((u * I.n : ℕ) : ℤ) := by push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [hm]; and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega))
    · split_ifs with h <;> simp [h]
  have kY : ∀ σ, EI I σ0 y u w σ → σ 107 = w →
      Ex.ok W σ (.rd (.add (.add (.v 102) (.c 1)) (.v 106))) ∧
      Ex.ok W σ (.rd (.add (.add (.v 102) (.c 1)) (.v 107))) ∧
      Ex.eval σ (.rd (.add (.add (.v 102) (.c 1)) (.v 106))) = y.getD u 0 ∧
      Ex.eval σ (.rd (.add (.add (.v 102) (.c 1)) (.v 107))) = y.getD w 0 := by
    rintro σ ⟨hF, h104, h106, _⟩ h107
    obtain ⟨_, c102⟩ := VF_regs hP hF
    simp only [Ex.ok, Ex.eval, c102, h106, h107, xtn1]
    rw [VF_y hP hF _ (by omega), VF_y hP hF _ (by omega)]
    refine ⟨by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)),
      by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega)), rfl, rfl⟩
  apply SHT.ifEq (by simp [ADJE, Ex.depth]) (by simp [Ex.depth])
    (fun σ ⟨h, h107⟩ => ⟨(kA σ h h107).1, by simp only [Ex.ok, Int.natAbs_one]; omega⟩)
  · apply SHT.ifEq (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ ⟨⟨h, h107⟩, _⟩ => ⟨(kY σ h h107).1, (kY σ h h107).2.1⟩)
    · apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨⟨⟨hF, h104, h106, h100⟩, h107⟩, ea⟩, ey⟩
      have hadj := (kA σ ⟨hF, h104, h106, h100⟩ h107).2.mp ea
      obtain ⟨_, _, k1, k2⟩ := kY σ ⟨hF, h104, h106, h100⟩ h107
      rw [k1, k2] at ey
      have hn : ¬ EdgeOK I y u w := fun h => h hadj ey
      refine ⟨by norm_num, by simp [Ex.ok], ⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_⟩, ?_⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h104
      · rw [Function.update_of_ne (by norm_num)]; exact h106
      · rw [Function.update_self, EP_succ u w hu hw]; simp only [Ex.eval]
        simp [bit, hn]
      · rw [Function.update_of_ne (by norm_num)]; exact h107
    · rintro σ ⟨⟨⟨⟨hF, h104, h106, h100⟩, h107⟩, ea⟩, ey⟩
      obtain ⟨_, _, k1, k2⟩ := kY σ ⟨hF, h104, h106, h100⟩ h107
      rw [k1, k2] at ey
      have hok : EdgeOK I y u w := fun _ => ey
      exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨hF, h104, h106,
        by rw [h100, EP_succ u w hu hw]; simp [bit, hok]⟩, h107⟩, hr⟩)
  · rintro σ ⟨⟨⟨hF, h104, h106, h100⟩, h107⟩, ea⟩
    have hna : ¬ adjN I u w := fun h => ea ((kA σ ⟨hF, h104, h106, h100⟩ h107).2.mpr h)
    have hok : EdgeOK I y u w := fun h => absurd h hna
    exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨hF, h104, h106,
      by rw [h100, EP_succ u w hu hw]; simp [bit, hok]⟩, h107⟩, hr⟩)

def EO (I : ListInstance) (σ0 : ℕ → ℤ) (y : List ℤ) (u : ℕ) (σ : ℕ → ℤ) : Prop :=
  VF σ0 σ ∧ σ 104 = I.n ∧ σ 100 = bit ((∀ v, v < I.n → MemOK I y v) ∧ EP I y u 0)

def CVB (n L : ℕ) : ℕ := 8 + forCost n 1 (CMEMB L) + forCost n 1 (forCost n 1 EDGEB.cost)

theorem vbody_ht (hP : VPre I y src yb W σ0) (hl : y.length = I.n) :
    SHT W VBODY (fun σ => VF σ0 σ ∧ σ 100 = 1 ∧ σ 103 = y.length ∧ σ 104 = I.n)
      (fun σ => VF σ0 σ ∧ σ 100 = bit (VOK I y)) (CVB I.n (encList I).length) := by
  have hW := hP.hW; have hs := hP.hs; have hyb := hP.hyb
  have hnn := xnn_le_len I
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hn2 : I.n ≤ I.n * I.n := Nat.le_mul_self _
  have v1 : SHT W (.asg 105 (.add (.add (.v 101) (.c 1)) (.mul (.v 104) (.v 104))))
      (fun σ => VF σ0 σ ∧ σ 100 = 1 ∧ σ 103 = y.length ∧ σ 104 = I.n) (MI I y src σ0 0) 8 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h100, h103, h104⟩
    obtain ⟨c101, _⟩ := VF_regs hP hF
    have hm : ((I.n : ℤ) * I.n) = ((I.n * I.n : ℕ) : ℤ) := by push_cast; ring
    simp only [Ex.ok, Ex.eval, c101, h104, hm]
    refine ⟨by norm_num, ⟨⟨by norm_num, by simp only [Int.natAbs_one]; omega, by omega⟩,
      ⟨by norm_num, by norm_num, by simp only [Int.natAbs_natCast]; omega⟩, by omega⟩,
      VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h103
    · rw [Function.update_of_ne (by norm_num)]; exact h104
    · rw [Function.update_self]; simp [offN]; ring
    · rw [Function.update_of_ne (by norm_num), h100]; simp [bit]
  have MI_upd : ∀ u σ (z : ℤ), MI I y src σ0 u σ → MI I y src σ0 u (Function.update σ 106 z) := by
    rintro u σ z ⟨hF, h103, h104, h105, h100⟩
    refine ⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_, ?_⟩
    all_goals (rw [Function.update_of_ne (by norm_num)]; assumption)
  have v2 := SHT.forL (W := W) (i := 106) (hi := .v 104) (body := MEMB)
    (P := MI I y src σ0 0) I.n (fun u σ => MI I y src σ0 u σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ h => MI_upd 0 σ 0 h)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, h.2.2.1]⟩)
    (fun j σ z h => MI_upd j σ z h)
    (fun u hu => memb_ht hP hl u hu)
  have EO_upd : ∀ u σ (z : ℤ), EO I σ0 y u σ → EO I σ0 y u (Function.update σ 106 z) := by
    rintro u σ z ⟨hF, h104, h100⟩
    refine ⟨VF_upd hF _ _ (by norm_num), ?_, ?_⟩
    all_goals (rw [Function.update_of_ne (by norm_num)]; assumption)
  have EI_upd : ∀ u w σ (z : ℤ), EI I σ0 y u w σ → EI I σ0 y u w (Function.update σ 107 z) := by
    rintro u w σ z ⟨hF, h104, h106, h100⟩
    refine ⟨VF_upd hF _ _ (by norm_num), ?_, ?_, ?_⟩
    all_goals (rw [Function.update_of_ne (by norm_num)]; assumption)
  have v3 := SHT.forL (W := W) (i := 106) (hi := .v 104) (body := St.forL 107 (.v 104) EDGEB)
    (P := fun σ => MI I y src σ0 I.n σ ∧ σ 106 = (I.n : ℕ)) I.n (fun u σ => EO I σ0 y u σ)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨⟨hF, h103, h104, h105, h100⟩, _⟩ => EO_upd 0 σ 0 ⟨hF, h104, by
      rw [h100]; congr 1; apply propext
      exact ⟨fun h => ⟨h, fun u' w' _ _ h3 => by omega⟩, fun h => h.1⟩⟩)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, h.2.1]⟩)
    (fun j σ z h => EO_upd j σ z h)
    (fun u hu => by
      have := SHT.forL (W := W) (i := 107) (hi := .v 104) (body := EDGEB)
        (P := fun σ => EO I σ0 y u σ ∧ σ 106 = u) I.n (fun w σ => EI I σ0 y u w σ)
        (by norm_num) (by simp [Ex.depth]) (by omega)
        (fun σ ⟨⟨hF, h104, h100⟩, h106⟩ => EI_upd u 0 σ 0 ⟨hF, h104, h106, h100⟩)
        (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, h.2.1]⟩)
        (fun j σ z h => EI_upd u j σ z h)
        (fun w hw => edgeb_ht hP hl u w hu hw)
      refine this.mono (fun _ h => h) ?_ le_rfl
      rintro σ ⟨⟨hF, h104, h106, h100⟩, _⟩
      exact ⟨⟨hF, h104, by rw [h100, EP_row]⟩, h106⟩)
  refine (SHT.seq v1 (SHT.seq v2 v3)).mono (fun _ h => h) ?_ (by simp only [CVB, Ex.size]; omega)
  rintro σ ⟨⟨hF, h104, h100⟩, _⟩
  refine ⟨hF, by rw [h100]; congr 1; apply propext; exact ⟨fun ⟨h1, h2⟩ => ⟨hl, h1,
    fun u hu w hw => h2 u w hu hw (Or.inl hu)⟩, fun ⟨_, h1, h2⟩ => ⟨h1, fun u w hu hw _ => h2 u hu w hw⟩⟩⟩

def CVER (n L : ℕ) : ℕ := 2 + 3 + 3 + (1 + 1 + ((1 + 1 + (CVB n L + 2 + 2)) + 2 + 2))

theorem verify_ht (hP : VPre I y src yb W σ0) :
    SHT W VERIFY (· = σ0) (fun σ => VF σ0 σ ∧ σ 100 = bit (VOK I y ∧ σ0 yb = y.length)) (CVER I.n (encList I).length) := by
  have hW := hP.hW; have hs := hP.hs; have hyb := hP.hyb
  have hnn := xnn_le_len I
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hF0 : VF σ0 σ0 := fun _ _ _ => rfl
  obtain ⟨c101, c102⟩ := VF_regs hP hF0
  have ex : σ0 src = I.n := by
    have := VF_src hP hF0 0 (by omega); rw [Nat.add_zero] at this
    rw [this, encList_getD_zero]
  have t1 : SHT W (.asg 100 (.c 1)) (· = σ0) (fun σ => VF σ0 σ ∧ σ 100 = 1) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    refine ⟨by norm_num, by simp only [Ex.ok, Int.natAbs_one]; omega, VF_upd hF0 _ _ (by norm_num), ?_⟩
    rw [Function.update_self]; rfl
  have t2 : SHT W (.asg 103 (.rd (.v 102))) (fun σ => VF σ0 σ ∧ σ 100 = 1)
      (fun σ => VF σ0 σ ∧ σ 100 = 1 ∧ σ 103 = σ0 yb) 3 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h100⟩
    obtain ⟨_, d102⟩ := VF_regs hP hF
    have ey : σ yb = σ0 yb := hF _ (by omega) (by omega)
    simp only [Ex.ok, Ex.eval, d102, xtn0, ey]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, VF_upd hF _ _ (by norm_num), ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h100
    · rw [Function.update_self]
  have t3 : SHT W (.asg 104 (.rd (.v 101))) (fun σ => VF σ0 σ ∧ σ 100 = 1 ∧ σ 103 = σ0 yb)
      (fun σ => VF σ0 σ ∧ σ 100 = 1 ∧ σ 103 = σ0 yb ∧ σ 104 = I.n) 3 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h100, h103⟩
    obtain ⟨d101, _⟩ := VF_regs hP hF
    have ey : σ src = I.n := by rw [hF _ (by omega) (by omega)]; exact ex
    simp only [Ex.ok, Ex.eval, d101, xtn0, ey]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, VF_upd hF _ _ (by norm_num), ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h100
    · rw [Function.update_of_ne (by norm_num)]; exact h103
    · rw [Function.update_self]
  have s2 : SHT W (St.ifEq (.v 103) (.v 104) VBODY (.asg 100 (.c 0)))
      (fun σ => VF σ0 σ ∧ σ 100 = 1 ∧ σ 103 = σ0 yb ∧ σ 104 = I.n)
      (fun σ => VF σ0 σ ∧ σ 100 = bit (VOK I y ∧ σ0 yb = y.length)) (1 + 1 + ((1 + 1 + (CVB I.n (encList I).length + 2 + 2)) + 2 + 2)) := by
    apply SHT.ifEq (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok]⟩)
    · by_cases hl : σ0 yb = I.n
      · have hl' : y.length = I.n := by rw [hP.hyl, hl]; simp
        refine (vbody_ht hP hl').mono (fun σ ⟨⟨h1, h2, h3, h4⟩, _⟩ => ⟨h1, h2, by rw [h3, hl, hl'], h4⟩)
          (fun σ ⟨h1, h2⟩ => ⟨h1, by rw [h2]; exact bit_and_true (by rw [hl, hl'])⟩) le_rfl
      · rintro σ ⟨⟨_, _, h103, h104⟩, e⟩
        simp only [Ex.eval, h103, h104] at e
        exact absurd e hl
    · apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨hF, _, h103, h104⟩, e⟩
      simp only [Ex.eval, h103, h104] at e
      have hn : ¬ (VOK I y ∧ σ0 yb = y.length) := fun h => e (by rw [h.2, h.1.1])
      refine ⟨by norm_num, by simp [Ex.ok], VF_upd hF _ _ (by norm_num), ?_⟩
      rw [Function.update_self]; simp [Ex.eval, bit, hn]
  refine (SHT.seq t1 (SHT.seq t2 (SHT.seq t3 s2))).cost_le ?_
  simp only [CVER]; omega

end

end KColoringFaster.ListBootstrap.XL
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

section
variable (w : ℕ → ℕ)

def Corr (co : ℕ → ℤ) (v : ℕ) : Prop := ∀ u, u < v → -1 ≤ co u → co u = w u

def Zc (co : ℕ → ℤ) (v : ℕ) : ℕ := ((Finset.range v).filter (fun u => -1 ≤ co u)).card

theorem Zc_upd (co : ℕ → ℤ) (v : ℕ) (x : ℤ) :
    Zc (Function.update co v x) (v + 1) = Zc co v + if -1 ≤ x then 1 else 0 := by
  unfold Zc
  rw [Finset.range_add_one, Finset.filter_insert]
  have e : (Finset.range v).filter (fun u => -1 ≤ Function.update co v x u) =
      (Finset.range v).filter (fun u => -1 ≤ co u) := by
    apply Finset.filter_congr; intro u hu
    rw [Function.update_of_ne (by simp at hu; omega)]
  rw [Function.update_self, e]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem Corr_upd (co : ℕ → ℤ) (v : ℕ) (x : ℤ) :
    Corr w (Function.update co v x) (v + 1) ↔ Corr w co v ∧ (-1 ≤ x → x = w v) := by
  constructor
  · intro h
    refine ⟨fun u hu hc => ?_, fun hx => ?_⟩
    · have := h u (by omega); rw [Function.update_of_ne (by omega)] at this; exact this hc
    · have := h v (by omega); rw [Function.update_self] at this; exact this hx
  · rintro ⟨h1, h2⟩ u hu hc
    by_cases e : u = v
    · subst e; rw [Function.update_self] at hc ⊢; exact h2 hc
    · rw [Function.update_of_ne e] at hc ⊢; exact h1 u (by omega) hc

end

section
variable (n m k : ℕ) (θ : ℝ) (G : Finset ℕ) (T : ℕ → Finset ℕ) (nb : ℕ)

def Free (co : ℕ → ℤ) (v : ℕ) (u : ℕ) : Prop := ∀ z ∈ T u, z < v → co z < -1

noncomputable def Xz (co : ℕ → ℤ) (v : ℕ) : ℝ :=
  (Zc co v : ℝ) + θ * ((n - v : ℕ) : ℝ) + nb +
    ∑ u ∈ G, if Free T co v u then (1 - θ) ^ ((T u).filter (fun z => v ≤ z)).card else 0

theorem Free_upd_neg (co : ℕ → ℤ) (v u : ℕ) :
    Free T (Function.update co v (-2)) (v + 1) u ↔ Free T co v u := by
  constructor
  · intro h z hz hzv; have := h z hz (by omega); rwa [Function.update_of_ne (by omega)] at this
  · intro h z hz hzv
    by_cases e : z = v
    · subst e; rw [Function.update_self]; norm_num
    · rw [Function.update_of_ne e]; exact h z hz (by omega)

theorem Free_upd_pos (co : ℕ → ℤ) (v u : ℕ) (x : ℤ) (hx : -1 ≤ x) :
    Free T (Function.update co v x) (v + 1) u ↔ Free T co v u ∧ v ∉ T u := by
  constructor
  · intro h
    refine ⟨fun z hz hzv => ?_, fun hv => ?_⟩
    · have := h z hz (by omega); rwa [Function.update_of_ne (by omega)] at this
    · have := h v hv (by omega); rw [Function.update_self] at this; omega
  · rintro ⟨h, hv⟩ z hz hzv
    by_cases e : z = v
    · subst e; exact absurd hz hv
    · rw [Function.update_of_ne e]; exact h z hz (by omega)

theorem card_filter_le_succ (s : Finset ℕ) (v : ℕ) :
    (s.filter (fun z => v ≤ z)).card = (s.filter (fun z => v + 1 ≤ z)).card + if v ∈ s then 1 else 0 := by
  have e : s.filter (fun z => v ≤ z) = (s.filter (fun z => v + 1 ≤ z)) ∪ (s.filter (fun z => z = v)) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hz, h⟩
      rcases Nat.eq_or_lt_of_le h with e | e
      · exact Or.inr ⟨hz, e.symm⟩
      · exact Or.inl ⟨hz, e⟩
    · rintro (⟨hz, h⟩ | ⟨hz, h⟩)
      · exact ⟨hz, by omega⟩
      · exact ⟨hz, by omega⟩
  rw [e, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · rw [Finset.card_eq_one]; refine ⟨v, ?_⟩
      ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, e⟩; exact e
      · rintro e; subst e; exact ⟨h, rfl⟩
    · rw [Finset.card_eq_zero]; ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hz, e⟩; subst e; exact h hz
  · rw [Finset.disjoint_filter]; intro z _ h1 h2; omega

theorem term_avg (co : ℕ → ℤ) (v u : ℕ) (x : ℤ) (hx : -1 ≤ x) :
    θ * (if Free T (Function.update co v x) (v + 1) u then
        (1 - θ) ^ ((T u).filter (fun z => v + 1 ≤ z)).card else 0) +
      (1 - θ) * (if Free T (Function.update co v (-2)) (v + 1) u then
        (1 - θ) ^ ((T u).filter (fun z => v + 1 ≤ z)).card else 0) =
      if Free T co v u then (1 - θ) ^ ((T u).filter (fun z => v ≤ z)).card else 0 := by
  rw [Free_upd_pos T co v u x hx, Free_upd_neg T co v u, card_filter_le_succ (T u) v]
  by_cases hF : Free T co v u
  · by_cases hv : v ∈ T u
    · simp [hF, hv, pow_succ]; ring
    · simp [hF, hv]; ring
  · simp [hF]

end

section
variable (w : ℕ → ℕ) (n m k : ℕ) (θ : ℝ) (G : Finset ℕ) (T : ℕ → Finset ℕ) (nb : ℕ) (A Bc : ℝ)

theorem Xz_avg (co : ℕ → ℤ) (v : ℕ) (hv : v < n) (x : ℤ) (hx : -1 ≤ x) :
    θ * Xz n θ G T nb (Function.update co v x) (v + 1) +
      (1 - θ) * Xz n θ G T nb (Function.update co v (-2)) (v + 1) = Xz n θ G T nb co v := by
  unfold Xz
  rw [Zc_upd, Zc_upd, if_pos hx, if_neg (by norm_num)]
  have e1 : ((n - v : ℕ) : ℝ) = ((n - (v + 1) : ℕ) : ℝ) + 1 := by
    rw [show n - v = n - (v + 1) + 1 by omega]; push_cast; ring
  have e2 := Finset.sum_congr rfl (fun u (_ : u ∈ G) => term_avg θ T co v u x hx)
  rw [← e2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1]
  push_cast; ring

noncomputable def Φz (co : ℕ → ℤ) (v : ℕ) : ℝ :=
  A + Bc * (if Corr w co v then 1 else 0) * 2 ^ (k * Zc co v) * (1 - Xz n θ G T nb co v / m)

theorem zstep (t : ℕ) (hθ : θ = 1 / 2 ^ t) (co : ℕ → ℤ) (v : ℕ) (hv : v < n)
    (vals : ℕ → ℤ) (hvals : ∀ i, -1 ≤ vals i) (i0 : ℕ) (hi0 : i0 < 2 ^ k) (h0 : vals i0 = w v)
    (hne : ∀ i, i < 2 ^ k → i ≠ i0 → vals i ≠ w v) :
    (1 / 2 ^ t) * ((∑ i ∈ Finset.range (2 ^ k),
        Φz w n m k θ G T nb A Bc (Function.update co v (vals i)) (v + 1)) / 2 ^ k) +
      (1 - 1 / 2 ^ t) * Φz w n m k θ G T nb A Bc (Function.update co v (-2)) (v + 1) =
      Φz w n m k θ G T nb A Bc co v := by
  have hs : ∑ i ∈ Finset.range (2 ^ k), Φz w n m k θ G T nb A Bc (Function.update co v (vals i)) (v + 1) =
      Φz w n m k θ G T nb A Bc (Function.update co v (w v)) (v + 1) + ((2 ^ k - 1 : ℕ) : ℝ) * A := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi0), h0]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => A), Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_range.mpr hi0), Finset.card_range, nsmul_eq_mul]
    intro i hi
    have hi' := Finset.mem_erase.mp hi
    unfold Φz
    rw [if_neg]
    · ring
    · rw [Corr_upd]; rintro ⟨_, h⟩
      exact hne i (Finset.mem_range.mp hi'.2) hi'.1 (h (hvals i))
  rw [hs]
  have hwv : (-1 : ℤ) ≤ (w v : ℤ) := by have := Nat.cast_nonneg (α := ℤ) (w v); omega
  have key := Xz_avg n θ G T nb co v hv (w v) hwv
  rw [← hθ] at *
  have hn2 : ¬ ((-1 : ℤ) ≤ -2) := by norm_num
  have hc1 : (if Corr w (Function.update co v (w v)) (v + 1) then (1 : ℝ) else 0) =
      if Corr w co v then 1 else 0 := by
    congr 1; exact propext ⟨fun h => ((Corr_upd w co v _).mp h).1,
      fun h => (Corr_upd w co v _).mpr ⟨h, fun _ => rfl⟩⟩
  have hc2 : (if Corr w (Function.update co v (-2)) (v + 1) then (1 : ℝ) else 0) =
      if Corr w co v then 1 else 0 := by
    congr 1; exact propext ⟨fun h => ((Corr_upd w co v _).mp h).1,
      fun h => (Corr_upd w co v _).mpr ⟨h, fun h' => absurd h' hn2⟩⟩
  have hz1 : Zc (Function.update co v (w v)) (v + 1) = Zc co v + 1 := by rw [Zc_upd, if_pos hwv]
  have hz2 : Zc (Function.update co v (-2)) (v + 1) = Zc co v := by rw [Zc_upd, if_neg hn2]; rfl
  unfold Φz
  rw [hc1, hc2, hz1, hz2]
  have h2k : ((2 ^ k - 1 : ℕ) : ℝ) = 2 ^ k - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [h2k, mul_add, pow_add, mul_one]
  have hk0 : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [← key]
  field_simp
  ring

end

theorem one_sub_le_pow (X m k : ℕ) (hm : 1 ≤ m) :
    1 - (X : ℝ) / m ≤ 2 ^ (k * m) * (1 / 2) ^ (k * X) := by
  rcases le_or_gt X m with h | h
  · have h1 : 1 - (X : ℝ) / m ≤ 1 := by
      have : (0 : ℝ) ≤ X / m := by positivity
      linarith
    have h2 : (1 : ℝ) ≤ 2 ^ (k * m) * (1 / 2) ^ (k * X) := by
      rw [show k * m = k * X + k * (m - X) by rw [← mul_add]; congr 1; omega, pow_add,
        mul_comm, ← mul_assoc, ← mul_pow]
      norm_num
      exact one_le_pow₀ (by norm_num)
    linarith
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : 1 - (X : ℝ) / m < 0 := by
      rw [sub_neg, one_lt_div hm0]; exact_mod_cast h
    have : (0 : ℝ) ≤ 2 ^ (k * m) * (1 / 2) ^ (k * X) := by positivity
    linarith

section
variable (w : ℕ → ℕ) (n m k : ℕ) (θ : ℝ) (G : Finset ℕ) (T : ℕ → Finset ℕ) (nb : ℕ) (A Bc : ℝ)

theorem Xz_end (co : ℕ → ℤ) (hT : ∀ u ∈ G, ∀ z ∈ T u, z < n) :
    Xz n θ G T nb co n = ((Zc co n + nb + (G.filter (fun u => Free T co n u)).card : ℕ) : ℝ) := by
  unfold Xz
  rw [Nat.sub_self, Finset.sum_congr rfl (g := fun u => if Free T co n u then (1 : ℝ) else 0)]
  · rw [Finset.sum_boole]; push_cast; ring
  · intro u hu
    have : (T u).filter (fun z => n ≤ z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro z hz; have := hT u hu z hz; omega
    rw [this]; simp

theorem zend (co : ℕ → ℤ) (hT : ∀ u ∈ G, ∀ z ∈ T u, z < n) (hm : 1 ≤ m) (hBc : 0 ≤ Bc) (wc : ℕ)
    (hwc : Corr w co n → wc + Zc co n ≤ Zc co n + nb + (G.filter (fun u => Free T co n u)).card) :
    Φz w n m k θ G T nb A Bc co n ≤ A + Bc * 2 ^ (k * m) * (if Corr w co n then 1 else 0) * (1 / 2) ^ (k * wc) := by
  unfold Φz
  rw [Xz_end n θ G T nb co hT]
  by_cases hC : Corr w co n
  · simp only [if_pos hC, mul_one]
    have h1 := one_sub_le_pow (Zc co n + nb + (G.filter (fun u => Free T co n u)).card) m k hm
    have h2 : (2 : ℝ) ^ (k * Zc co n) * (1 / 2) ^ (k * (Zc co n + nb + (G.filter (fun u => Free T co n u)).card))
        ≤ (1 / 2) ^ (k * wc) := by
      have hR : wc ≤ nb + (G.filter (fun u => Free T co n u)).card := by have := hwc hC; omega
      rw [show Zc co n + nb + (G.filter (fun u => Free T co n u)).card =
        Zc co n + (nb + (G.filter (fun u => Free T co n u)).card) by ring, mul_add, pow_add, ← mul_assoc,
        ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left k hR)
    have hp : (0 : ℝ) ≤ 2 ^ (k * Zc co n) := by positivity
    calc A + Bc * 2 ^ (k * Zc co n) * (1 - ((Zc co n + nb + (G.filter (fun u => Free T co n u)).card : ℕ) : ℝ) / m)
        ≤ A + Bc * 2 ^ (k * Zc co n) * (2 ^ (k * m) * (1 / 2) ^ (k * (Zc co n + nb +
            (G.filter (fun u => Free T co n u)).card))) := by
          gcongr
      _ = A + Bc * 2 ^ (k * m) * ((2 : ℝ) ^ (k * Zc co n) * (1 / 2) ^ (k * (Zc co n + nb +
            (G.filter (fun u => Free T co n u)).card))) := by ring
      _ ≤ A + Bc * 2 ^ (k * m) * (1 / 2) ^ (k * wc) := by gcongr
  · simp [hC]

theorem Xz_start (co : ℕ → ℤ) :
    Xz n θ G T nb co 0 = θ * n + nb + ∑ u ∈ G, (1 - θ) ^ (T u).card := by
  unfold Xz Zc
  simp [Free]

theorem zstart (co : ℕ → ℤ) (hm : 1 ≤ m) (hBc : 0 ≤ Bc)
    (hX : θ * n + nb + ∑ u ∈ G, (1 - θ) ^ (T u).card ≤ m / 2) :
    A + Bc / 2 ≤ Φz w n m k θ G T nb A Bc co 0 := by
  unfold Φz
  rw [Xz_start]
  have hC : Corr w co 0 := fun u hu => absurd hu (by omega)
  have hZ : Zc co 0 = 0 := by simp [Zc]
  rw [if_pos hC, hZ]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have : 1 / 2 ≤ 1 - (θ * n + nb + ∑ u ∈ G, (1 - θ) ^ (T u).card) / m := by
    have : (θ * n + nb + ∑ u ∈ G, (1 - θ) ^ (T u).card) / m ≤ 1 / 2 := by
      rw [div_le_iff₀ hm0]; linarith
    linarith
  simp only [mul_zero, pow_zero, mul_one]
  nlinarith

end

section
variable (I : ListInstance) (k : ℕ)

def Short (co : ℕ → ℤ) (u : ℕ) : Prop :=
  ∃ z, z < I.n ∧ adjN I u z ∧ 0 ≤ co z ∧ (co z).toNat ∈ LN I u

def InW (co : ℕ → ℤ) (u : ℕ) : Prop := co u = -2 ∧ szN I u = k ∧ ¬ Short I co u

noncomputable def Wc (co : ℕ → ℤ) (v : ℕ) : ℕ := ((Finset.Ico v I.n).filter (fun u => InW I k co u)).card

theorem Wc_succ (co : ℕ → ℤ) (v : ℕ) (hv : v < I.n) :
    Wc I k co v = Wc I k co (v + 1) + if InW I k co v then 1 else 0 := by
  unfold Wc
  have e : Finset.Ico v I.n = insert v (Finset.Ico (v + 1) I.n) := by
    ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [e, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem Short_upd (co : ℕ → ℤ) (v u : ℕ) (x : ℤ) (hcv : co v = -2) (h : Short I co u) :
    Short I (Function.update co v x) u := by
  obtain ⟨z, hz, ha, h0, hm⟩ := h
  have hzv : z ≠ v := by rintro rfl; rw [hcv] at h0; norm_num at h0
  exact ⟨z, hz, ha, by rw [Function.update_of_ne hzv]; exact h0, by rw [Function.update_of_ne hzv]; exact hm⟩

theorem Wc_upd_le (co : ℕ → ℤ) (v : ℕ) (x : ℤ) (hcv : co v = -2) :
    Wc I k (Function.update co v x) (v + 1) ≤ Wc I k co (v + 1) := by
  unfold Wc
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_Ico] at hu ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hu
  rw [Function.update_of_ne (by omega)] at h3
  exact ⟨⟨h1, h2⟩, h3, h4, fun hs => h5 (Short_upd I co v u x hcv hs)⟩

end

theorem Corr_upd_mid (w : ℕ → ℕ) (co : ℕ → ℤ) (n v : ℕ) (hv : v < n) (hcv : co v = -2) (x : ℤ) :
    Corr w (Function.update co v x) n ↔ Corr w co n ∧ (-1 ≤ x → x = w v) := by
  constructor
  · intro h
    refine ⟨fun u hu hc => ?_, fun hx => ?_⟩
    · by_cases e : u = v
      · subst e; rw [hcv] at hc; norm_num at hc
      · have := h u hu; rw [Function.update_of_ne e] at this; exact this hc
    · have := h v hv; rw [Function.update_self] at this; exact this hx
  · rintro ⟨h1, h2⟩ u hu hc
    by_cases e : u = v
    · subst e; rw [Function.update_self] at hc ⊢; exact h2 hc
    · rw [Function.update_of_ne e] at hc ⊢; exact h1 u hu hc

section
variable (w : ℕ → ℕ) (I : ListInstance) (k : ℕ) (A Bw : ℝ)

noncomputable def ΦW (co : ℕ → ℤ) (v : ℕ) : ℝ :=
  A + Bw * (if Corr w co I.n then 1 else 0) * (1 / 2) ^ (k * Wc I k co v)

theorem wstep_skip (co : ℕ → ℤ) (v : ℕ) (hv : v < I.n) (h : ¬ InW I k co v) :
    ΦW w I k A Bw co v = ΦW w I k A Bw co (v + 1) := by
  unfold ΦW; rw [Wc_succ I k co v hv, if_neg h, Nat.add_zero]

theorem wstep (hBw : 0 ≤ Bw) (co : ℕ → ℤ) (v : ℕ) (hv : v < I.n) (h : InW I k co v)
    (vals : ℕ → ℤ) (hvals : ∀ i, -1 ≤ vals i) (i0 : ℕ) (hi0 : i0 < 2 ^ k) (h0 : vals i0 = w v)
    (hne : ∀ i, i < 2 ^ k → i ≠ i0 → vals i ≠ w v) :
    ΦW w I k A Bw co v ≤
      (∑ i ∈ Finset.range (2 ^ k), ΦW w I k A Bw (Function.update co v (vals i)) (v + 1)) / 2 ^ k := by
  have hcv := h.1
  have hs : ∑ i ∈ Finset.range (2 ^ k), ΦW w I k A Bw (Function.update co v (vals i)) (v + 1) =
      ΦW w I k A Bw (Function.update co v (w v)) (v + 1) + ((2 ^ k - 1 : ℕ) : ℝ) * A := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi0), h0]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => A), Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_range.mpr hi0), Finset.card_range, nsmul_eq_mul]
    intro i hi
    have hi' := Finset.mem_erase.mp hi
    unfold ΦW
    rw [if_neg]
    · ring
    · rw [Corr_upd_mid w co I.n v hv hcv]; rintro ⟨_, h'⟩
      exact hne i (Finset.mem_range.mp hi'.2) hi'.1 (h' (hvals i))
  rw [hs]
  have hwv : (-1 : ℤ) ≤ (w v : ℤ) := by have := Nat.cast_nonneg (α := ℤ) (w v); omega
  have hc1 : (if Corr w (Function.update co v (w v)) I.n then (1 : ℝ) else 0) =
      if Corr w co I.n then 1 else 0 := by
    congr 1; exact propext ⟨fun h => ((Corr_upd_mid w co I.n v hv hcv _).mp h).1,
      fun h => (Corr_upd_mid w co I.n v hv hcv _).mpr ⟨h, fun _ => rfl⟩⟩
  have hle := Wc_upd_le I k co v (w v) hcv
  have hW := Wc_succ I k co v hv
  rw [if_pos h] at hW
  unfold ΦW
  rw [hc1, hW]
  have h2k : ((2 ^ k - 1 : ℕ) : ℝ) = 2 ^ k - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  rw [h2k]
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  rw [le_div_iff₀ hk0]
  have hp : (1 / 2 : ℝ) ^ (k * Wc I k co (v + 1)) ≤ (1 / 2) ^ (k * Wc I k (Function.update co v (w v)) (v + 1)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left k hle)
  have hC : (0 : ℝ) ≤ if Corr w co I.n then 1 else 0 := by split_ifs <;> norm_num
  have e : (1 / 2 : ℝ) ^ (k * (Wc I k co (v + 1) + 1)) * 2 ^ k = (1 / 2) ^ (k * Wc I k co (v + 1)) := by
    rw [mul_add, mul_one, pow_add, mul_assoc, ← mul_pow]; norm_num
  have := mul_le_mul_of_nonneg_left hp (mul_nonneg hBw hC)
  have e2 : (A + Bw * (if Corr w co I.n then 1 else 0) * (1 / 2 : ℝ) ^ (k * (Wc I k co (v + 1) + 1))) * 2 ^ k =
      A * 2 ^ k + Bw * (if Corr w co I.n then 1 else 0) *
        ((1 / 2 : ℝ) ^ (k * (Wc I k co (v + 1) + 1)) * 2 ^ k) := by ring
  rw [e2, e]
  linarith

end

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

section
variable (I : ListInstance)

def keep (co : ℕ → ℤ) (u i : ℕ) : Prop :=
  if -1 ≤ co u then co u = colN I u i else ∀ z, z < I.n → adjN I u z → co z ≠ colN I u i

noncomputable def cntP (co : ℕ → ℤ) (u j : ℕ) : ℕ := ((Finset.range j).filter (fun i => keep I co u i)).card

theorem cntP_succ (co : ℕ → ℤ) (u j : ℕ) :
    cntP I co u (j + 1) = cntP I co u j + if keep I co u j then 1 else 0 := by
  unfold cntP
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem cntP_le (co : ℕ → ℤ) (u j : ℕ) : cntP I co u j ≤ j := by
  unfold cntP; exact (Finset.card_filter_le _ _).trans (by simp)

end

def ADJK : Ex := .rd (.add (.add (.add (.v 17) (.c 1)) (.mul (.v 47) (.v 40))) (.v 57))
def KEZ : St := St.ifEq ADJK (.c 1) (St.ifEq (.rd (.add (.v 64) (.v 57))) (.v 59) (.asg 58 (.c 0)) .skip) .skip
def KEC : St := .seq (.asg 58 (.c 0)) (St.ifEq (.v 65) (.v 59) (.asg 58 (.c 1)) .skip)
def KEN : St := .seq (.asg 58 (.c 1)) (St.forL 57 (.v 40) KEZ)
def KEI : St := .seq (.asg 59 (.rd (.add (.add (.v 48) (.c 1)) (.v 56))))
  (.seq (.ite (.c (-1)) (.v 65) KEC KEN)
    (.seq (.wr (.add (.add (.add (.v 48) (.v 63)) (.c 1)) (.v 56)) (.v 58)) (.asg 55 (.add (.v 55) (.v 58)))))
def KEU : St := .seq (.asg 55 (.c 0)) (.seq (.asg 65 (.rd (.add (.v 64) (.v 47)))) (St.forL 56 (.v 49) KEI))

section
variable (I : ListInstance) (inB COB KB W u : ℕ) (σ0 : ℕ → ℤ)

structure KPre : Prop where
  h17 : σ0 17 = inB
  h40 : σ0 40 = I.n
  h47 : σ0 47 = u
  h48 : σ0 48 = inB + offN I u
  h49 : σ0 49 = szN I u
  h63 : σ0 63 = KB - inB
  h64 : σ0 64 = COB
  hx : ∀ j, j < (encList I).length → σ0 (inB + j) = (encList I).getD j 0
  hu : u < I.n
  hin : 100 ≤ inB
  hic : inB + (encList I).length ≤ COB
  hck : COB + I.n ≤ KB
  hW : KB + (encList I).length + 100 < 2 ^ W

def coOf (COB : ℕ) (σ : ℕ → ℤ) : ℕ → ℤ := fun z => σ (COB + z)

def KFr (σ : ℕ → ℤ) : Prop :=
  ∀ a, ¬ ((55 ≤ a ∧ a ≤ 59) ∨ a = 65) → (a < KB + offN I u + 1 ∨ KB + offN I u + 1 + szN I u ≤ a) →
    σ a = σ0 a

variable {I inB COB KB W u σ0}

theorem KFr_upd_scr {σ : ℕ → ℤ} (h : KFr I KB u σ0 σ) (a : ℕ) (z : ℤ) (h1 : (55 ≤ a ∧ a ≤ 59) ∨ a = 65) :
    KFr I KB u σ0 (Function.update σ a z) := fun b hb hb' => by
  rw [Function.update_of_ne (by omega)]; exact h b hb hb'

theorem KFr_upd_flag {σ : ℕ → ℤ} (h : KFr I KB u σ0 σ) (i : ℕ) (hi : i < szN I u) (z : ℤ) :
    KFr I KB u σ0 (Function.update σ (KB + offN I u + 1 + i) z) := fun b hb hb' => by
  rw [Function.update_of_ne (by omega)]; exact h b hb hb'

theorem KFr_const (hP : KPre I inB COB KB W u σ0) {σ : ℕ → ℤ} (h : KFr I KB u σ0 σ) :
    σ 17 = inB ∧ σ 40 = I.n ∧ σ 47 = u ∧ σ 48 = inB + offN I u ∧ σ 49 = szN I u ∧
      σ 63 = KB - inB ∧ σ 64 = COB := by
  have := hP.hin; have := hP.hic; have := hP.hck
  have hk : 100 ≤ KB := by omega
  exact ⟨(h 17 (by omega) (by omega)).trans hP.h17, (h 40 (by omega) (by omega)).trans hP.h40,
    (h 47 (by omega) (by omega)).trans hP.h47, (h 48 (by omega) (by omega)).trans hP.h48,
    (h 49 (by omega) (by omega)).trans hP.h49, (h 63 (by omega) (by omega)).trans hP.h63,
    (h 64 (by omega) (by omega)).trans hP.h64⟩

theorem KFr_x (hP : KPre I inB COB KB W u σ0) {σ : ℕ → ℤ} (h : KFr I KB u σ0 σ) (j : ℕ)
    (hj : j < (encList I).length) : σ (inB + j) = (encList I).getD j 0 := by
  have := hP.hin; have := hP.hic; have := hP.hck
  rw [h (inB + j) (by omega) (by omega)]; exact hP.hx j hj

theorem KFr_co (hP : KPre I inB COB KB W u σ0) {σ : ℕ → ℤ} (h : KFr I KB u σ0 σ) (z : ℕ)
    (hz : z < I.n) : σ (COB + z) = coOf COB σ0 z := by
  have := hP.hin; have := hP.hic; have := hP.hck
  exact h (COB + z) (by omega) (by omega)

def KZ (I : ListInstance) (COB KB u : ℕ) (σ0 : ℕ → ℤ) (i z : ℕ) (σ : ℕ → ℤ) : Prop :=
  KFr I KB u σ0 σ ∧ σ 65 = coOf COB σ0 u ∧ σ 56 = i ∧ σ 59 = colN I u i ∧
    σ 55 = cntP I (coOf COB σ0) u i ∧
    (∀ i', i' < i → σ (KB + offN I u + 1 + i') = bit (keep I (coOf COB σ0) u i')) ∧
    σ 58 = bit (∀ z', z' < z → adjN I u z' → coOf COB σ0 z' ≠ colN I u i)

theorem kez_ht (hP : KPre I inB COB KB W u σ0) (i z : ℕ) (hi : i < szN I u) (hz : z < I.n) :
    SHT W KEZ (fun σ => KZ I COB KB u σ0 i z σ ∧ σ 57 = z)
      (fun σ => KZ I COB KB u σ0 i (z + 1) σ ∧ σ 57 = z) KEZ.cost := by
  have hW := hP.hW; have hin := hP.hin; have hic := hP.hic; have hck := hP.hck; have hu := hP.hu
  have hnn := xnn_le_len I
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hun : u * I.n + z < I.n * I.n := by nlinarith
  have hun' : u * I.n ≤ I.n * I.n := by nlinarith
  have kA : ∀ σ, KZ I COB KB u σ0 i z σ → σ 57 = z →
      Ex.ok W σ ADJK ∧ (Ex.eval σ ADJK = Ex.eval σ (.c 1) ↔ adjN I u z) := by
    rintro σ ⟨hF, _⟩ h57
    obtain ⟨c17, c40, c47, _⟩ := KFr_const hP hF
    simp only [ADJK, Ex.ok, Ex.eval, c17, c40, c47, h57]
    have hm : ((u : ℤ) * (I.n : ℤ)) = ((u * I.n : ℕ) : ℤ) := by push_cast; ring
    have e1 : ((inB : ℤ) + 1 + (u : ℤ) * (I.n : ℤ) + (z : ℤ)).toNat = inB + (1 + u * I.n + z) := by
      rw [hm]; omega
    rw [e1, KFr_x hP hF _ (by omega), encList_adj I u z hu hz, adjN_iff u z hu hz]
    refine ⟨?_, ?_⟩
    · rw [hm]; and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega))
    · split_ifs with h <;> simp [h]
  have kC : ∀ σ, KZ I COB KB u σ0 i z σ → σ 57 = z →
      Ex.ok W σ (.rd (.add (.v 64) (.v 57))) ∧ Ex.ok W σ (.v 59) ∧
      Ex.eval σ (.rd (.add (.v 64) (.v 57))) = coOf COB σ0 z ∧ Ex.eval σ (.v 59) = colN I u i := by
    rintro σ ⟨hF, _, _, h59, _⟩ h57
    obtain ⟨_, _, _, _, _, _, c64⟩ := KFr_const hP hF
    simp only [Ex.ok, Ex.eval, c64, h57, h59, xtn]
    rw [KFr_co hP hF z hz]
    exact ⟨⟨⟨by norm_num, by norm_num, by omega⟩, by omega⟩, by norm_num, rfl, trivial⟩
  have eqv : ∀ (P : Prop), (∀ z', z' < z + 1 → adjN I u z' → coOf COB σ0 z' ≠ colN I u i) ↔
      ((∀ z', z' < z → adjN I u z' → coOf COB σ0 z' ≠ colN I u i) ∧
        (adjN I u z → coOf COB σ0 z ≠ colN I u i)) := by
    intro _
    constructor
    · intro h; exact ⟨fun z' hz' => h z' (by omega), h z (by omega)⟩
    · rintro ⟨h1, h2⟩ z' hz'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz' with h | h
      · exact h1 z' h
      · subst h; exact h2
  apply SHT.ifEq (by simp [ADJK, Ex.depth]) (by simp [Ex.depth])
    (fun σ ⟨h, h57⟩ => ⟨(kA σ h h57).1, by simp only [Ex.ok, Int.natAbs_one]; omega⟩)
  · apply SHT.ifEq (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ ⟨⟨h, h57⟩, _⟩ => ⟨(kC σ h h57).1, (kC σ h h57).2.1⟩)
    · apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨⟨⟨hF, h65, h56, h59, h55, hfl, h58⟩, h57⟩, ea⟩, ey⟩
      have hadj := (kA σ ⟨hF, h65, h56, h59, h55, hfl, h58⟩ h57).2.mp ea
      obtain ⟨_, _, k1, k2⟩ := kC σ ⟨hF, h65, h56, h59, h55, hfl, h58⟩ h57
      rw [k1, k2] at ey
      refine ⟨by norm_num, by simp [Ex.ok], ⟨KFr_upd_scr hF _ _ (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h65
      · rw [Function.update_of_ne (by norm_num)]; exact h56
      · rw [Function.update_of_ne (by norm_num)]; exact h59
      · rw [Function.update_of_ne (by norm_num)]; exact h55
      · intro i' hi'; rw [Function.update_of_ne (by omega)]; exact hfl i' hi'
      · rw [Function.update_self, eqv True]; simp only [Ex.eval, bit]
        rw [if_neg (fun h => h.2 hadj ey)]
      · rw [Function.update_of_ne (by norm_num)]; exact h57
    · rintro σ ⟨⟨⟨⟨hF, h65, h56, h59, h55, hfl, h58⟩, h57⟩, ea⟩, ey⟩
      obtain ⟨_, _, k1, k2⟩ := kC σ ⟨hF, h65, h56, h59, h55, hfl, h58⟩ h57
      rw [k1, k2] at ey
      exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨hF, h65, h56, h59, h55, hfl,
        by rw [h58, eqv True]; simp only [bit]; congr 1; apply propext
           exact ⟨fun h => ⟨h, fun _ => ey⟩, fun h => h.1⟩⟩, h57⟩, hr⟩)
  · rintro σ ⟨⟨⟨hF, h65, h56, h59, h55, hfl, h58⟩, h57⟩, ea⟩
    have hna : ¬ adjN I u z := fun h => ea ((kA σ ⟨hF, h65, h56, h59, h55, hfl, h58⟩ h57).2.mpr h)
    exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨hF, h65, h56, h59, h55, hfl,
      by rw [h58, eqv True]; simp only [bit]; congr 1; apply propext
         exact ⟨fun h => ⟨h, fun h' => absurd h' hna⟩, fun h => h.1⟩⟩, h57⟩, hr⟩)

def KI (I : ListInstance) (COB KB u : ℕ) (σ0 : ℕ → ℤ) (i : ℕ) (σ : ℕ → ℤ) : Prop :=
  KFr I KB u σ0 σ ∧ σ 65 = coOf COB σ0 u ∧ σ 55 = cntP I (coOf COB σ0) u i ∧
    (∀ i', i' < i → σ (KB + offN I u + 1 + i') = bit (keep I (coOf COB σ0) u i'))

def CKEI (n : ℕ) : ℕ := 7 + (1 + 1 + (KEC.cost + (2 + forCost n 1 KEZ.cost) + 2)) + 9 + 4

theorem kei_ht (hP : KPre I inB COB KB W u σ0) (i : ℕ) (hi : i < szN I u) :
    SHT W KEI (fun σ => KI I COB KB u σ0 i σ ∧ σ 56 = i)
      (fun σ => KI I COB KB u σ0 (i + 1) σ ∧ σ 56 = i) (CKEI I.n) := by
  have hW := hP.hW; have hin := hP.hin; have hic := hP.hic; have hck := hP.hck; have hu := hP.hu
  have hl1 := xoffN_succ_le_len I u hu
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have k1 : SHT W (.asg 59 (.rd (.add (.add (.v 48) (.c 1)) (.v 56))))
      (fun σ => KI I COB KB u σ0 i σ ∧ σ 56 = i)
      (fun σ => KI I COB KB u σ0 i σ ∧ σ 56 = i ∧ σ 59 = colN I u i) 7 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h65, h55, hfl⟩, h56⟩
    obtain ⟨c17, c40, c47, c48, c49, c63, c64⟩ := KFr_const hP hF
    have ev : σ (inB + (offN I u + 1 + i)) = colN I u i := by
      rw [KFr_x hP hF _ (by omega), encList_col I u i hu hi]
    simp only [Ex.ok, Ex.eval, c48, h56]
    have e1 : ((inB : ℤ) + (offN I u : ℤ) + 1 + (i : ℤ)).toNat = inB + (offN I u + 1 + i) := by omega
    rw [e1, ev]
    refine ⟨by norm_num, by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega) | simp [hW0]),
      ⟨KFr_upd_scr hF _ _ (by norm_num), ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h65
    · rw [Function.update_of_ne (by norm_num)]; exact h55
    · intro i' hi'; rw [Function.update_of_ne (by omega)]; exact hfl i' hi'
    · rw [Function.update_of_ne (by norm_num)]; exact h56
    · rw [Function.update_self]
  have kc : SHT W KEC
      (fun σ => (KI I COB KB u σ0 i σ ∧ σ 56 = i ∧ σ 59 = colN I u i) ∧
        Ex.eval σ (.c (-1)) ≤ Ex.eval σ (.v 65))
      (fun σ => KI I COB KB u σ0 i σ ∧ σ 56 = i ∧ σ 59 = colN I u i ∧ σ 58 = bit (keep I (coOf COB σ0) u i))
      KEC.cost := by
    apply SHT.seq (R := fun σ => (KI I COB KB u σ0 i σ ∧ σ 56 = i ∧ σ 59 = colN I u i) ∧
      -1 ≤ coOf COB σ0 u ∧ σ 58 = 0)
    · apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨⟨hF, h65, h55, hfl⟩, h56, h59⟩, hle⟩
      simp only [Ex.eval, h65] at hle
      refine ⟨by norm_num, by simp [Ex.ok], ⟨⟨KFr_upd_scr hF _ _ (by norm_num), ?_, ?_, ?_⟩, ?_, ?_⟩, hle, ?_⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h65
      · rw [Function.update_of_ne (by norm_num)]; exact h55
      · intro i' hi'; rw [Function.update_of_ne (by omega)]; exact hfl i' hi'
      · rw [Function.update_of_ne (by norm_num)]; exact h56
      · rw [Function.update_of_ne (by norm_num)]; exact h59
      · rw [Function.update_self]; rfl
    · apply SHT.ifEq (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok]⟩)
      · apply SHT.asg (by simp [Ex.depth])
        rintro σ ⟨⟨⟨⟨hF, h65, h55, hfl⟩, h56, h59⟩, hle, _⟩, e⟩
        simp only [Ex.eval, h65, h59] at e
        refine ⟨by norm_num, by first | omega | (simp only [Ex.ok, Int.natAbs_one]; omega) | (simp; omega) | (norm_num; omega) | simp [hW0] | norm_num [hW0],
          ⟨KFr_upd_scr hF _ _ (by norm_num), ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by norm_num)]; exact h65
        · rw [Function.update_of_ne (by norm_num)]; exact h55
        · intro i' hi'; rw [Function.update_of_ne (by omega)]; exact hfl i' hi'
        · rw [Function.update_of_ne (by norm_num)]; exact h56
        · rw [Function.update_of_ne (by norm_num)]; exact h59
        · rw [Function.update_self]; simp only [Ex.eval, bit, keep, if_pos hle, if_pos e]
      · rintro σ ⟨⟨⟨⟨hF, h65, h55, hfl⟩, h56, h59⟩, hle, h58⟩, e⟩
        simp only [Ex.eval, h65, h59] at e
        exact (HT.skip _).post (fun r hr => ⟨σ, ⟨⟨hF, h65, h55, hfl⟩, h56, h59,
          by rw [h58]; simp only [bit, keep, if_pos hle, if_neg e]⟩, hr⟩)
  have kn : SHT W KEN
      (fun σ => (KI I COB KB u σ0 i σ ∧ σ 56 = i ∧ σ 59 = colN I u i) ∧
        ¬ Ex.eval σ (.c (-1)) ≤ Ex.eval σ (.v 65))
      (fun σ => KI I COB KB u σ0 i σ ∧ σ 56 = i ∧ σ 59 = colN I u i ∧ σ 58 = bit (keep I (coOf COB σ0) u i))
      (2 + forCost I.n 1 KEZ.cost) := by
    by_cases hn : -1 ≤ coOf COB σ0 u
    · rintro σ ⟨⟨⟨_, h65, _⟩, _⟩, hle⟩
      exfalso; simp only [Ex.eval, h65] at hle; exact hle hn
    apply SHT.seq (R := KZ I COB KB u σ0 i 0)
    · apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨⟨hF, h65, h55, hfl⟩, h56, h59⟩, _⟩
      refine ⟨by norm_num, by first | omega | (simp only [Ex.ok, Int.natAbs_one]; omega) | (simp; omega) | (norm_num; omega) | simp [hW0] | norm_num [hW0],
        KFr_upd_scr hF _ _ (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h65
      · rw [Function.update_of_ne (by norm_num)]; exact h56
      · rw [Function.update_of_ne (by norm_num)]; exact h59
      · rw [Function.update_of_ne (by norm_num)]; exact h55
      · intro i' hi'; rw [Function.update_of_ne (by omega)]; exact hfl i' hi'
      · rw [Function.update_self]; simp [bit, Ex.eval]
    · have KZ_upd : ∀ z σ (y : ℤ), KZ I COB KB u σ0 i z σ → KZ I COB KB u σ0 i z (Function.update σ 57 y) := by
        rintro z σ y ⟨hF, h65, h56, h59, h55, hfl, h58⟩
        refine ⟨KFr_upd_scr hF _ _ (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by norm_num)]; exact h65
        · rw [Function.update_of_ne (by norm_num)]; exact h56
        · rw [Function.update_of_ne (by norm_num)]; exact h59
        · rw [Function.update_of_ne (by norm_num)]; exact h55
        · intro i' hi'; rw [Function.update_of_ne (by omega)]; exact hfl i' hi'
        · rw [Function.update_of_ne (by norm_num)]; exact h58
      have hl := SHT.forL (W := W) (i := 57) (hi := .v 40) (body := KEZ)
        (P := KZ I COB KB u σ0 i 0) I.n (fun z σ => KZ I COB KB u σ0 i z σ)
        (by norm_num) (by simp [Ex.depth]) (by omega)
        (fun σ h => KZ_upd 0 σ 0 h)
        (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, (KFr_const hP h.1).2.1]⟩)
        (fun j σ y h => KZ_upd j σ y h)
        (fun z hz => kez_ht hP i z hi hz)
      refine hl.mono (fun _ h => h) ?_ (by simp [Ex.size])
      rintro σ ⟨⟨hF, h65, h56, h59, h55, hfl, h58⟩, _⟩
      refine ⟨⟨hF, h65, h55, hfl⟩, h56, h59, ?_⟩
      rw [h58]; simp only [bit, keep, if_neg hn]
      first | rfl | (split_ifs <;> rfl)
  have k2 := SHT.ite (W := W) (a := .c (-1)) (b := .v 65) (s1 := KEC) (s2 := KEN)
    (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ _ => ⟨by simp [Ex.ok, hW0], by simp [Ex.ok, hW0]⟩) kc kn
  have k3 : SHT W (.wr (.add (.add (.add (.v 48) (.v 63)) (.c 1)) (.v 56)) (.v 58))
      (fun σ => KI I COB KB u σ0 i σ ∧ σ 56 = i ∧ σ 59 = colN I u i ∧
        σ 58 = bit (keep I (coOf COB σ0) u i))
      (fun σ => KFr I KB u σ0 σ ∧ σ 65 = coOf COB σ0 u ∧ σ 55 = cntP I (coOf COB σ0) u i ∧
        (∀ i', i' < i + 1 → σ (KB + offN I u + 1 + i') = bit (keep I (coOf COB σ0) u i')) ∧
        σ 56 = i ∧ σ 58 = bit (keep I (coOf COB σ0) u i)) 9 := by
    refine (SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth]) ?_).cost_le (by simp [Ex.size])
    rintro σ ⟨⟨hF, h65, h55, hfl⟩, h56, h59, h58⟩
    obtain ⟨c17, c40, c47, c48, c49, c63, c64⟩ := KFr_const hP hF
    simp only [Ex.ok, Ex.eval, c48, c63, h56, h58]
    have e1 : ((inB : ℤ) + (offN I u : ℤ) + ((KB : ℤ) - (inB : ℤ)) + 1 + (i : ℤ)).toNat =
        KB + offN I u + 1 + i := by omega
    rw [e1]
    have hbit : ∀ p : Prop, (bit p).natAbs ≤ 1 := by intro p; unfold bit; split_ifs <;> simp
    refine ⟨by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega) | simp [hW0]),
      by norm_num, by omega, KFr_upd_flag hF i hi _, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact h65
    · rw [Function.update_of_ne (by omega)]; exact h55
    · intro i' hi'
      by_cases e : i' = i
      · subst e; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega)]; exact hfl i' (by omega)
    · rw [Function.update_of_ne (by omega)]; exact h56
    · rw [Function.update_of_ne (by omega)]; exact h58
  have k4 : SHT W (.asg 55 (.add (.v 55) (.v 58)))
      (fun σ => KFr I KB u σ0 σ ∧ σ 65 = coOf COB σ0 u ∧ σ 55 = cntP I (coOf COB σ0) u i ∧
        (∀ i', i' < i + 1 → σ (KB + offN I u + 1 + i') = bit (keep I (coOf COB σ0) u i')) ∧
        σ 56 = i ∧ σ 58 = bit (keep I (coOf COB σ0) u i))
      (fun σ => KI I COB KB u σ0 (i + 1) σ ∧ σ 56 = i) 4 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h65, h55, hfl, h56, h58⟩
    have hc := cntP_le I (coOf COB σ0) u i
    simp only [Ex.ok, Ex.eval, h55, h58]
    have hb : bit (keep I (coOf COB σ0) u i) = ((if keep I (coOf COB σ0) u i then 1 else 0 : ℕ) : ℤ) := by
      unfold bit; split_ifs <;> simp
    rw [hb]
    have hb1 : (if keep I (coOf COB σ0) u i then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> simp
    refine ⟨by norm_num, ⟨by norm_num, by norm_num, by push_cast; omega⟩,
      ⟨KFr_upd_scr hF _ _ (by norm_num), ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h65
    · rw [Function.update_self, cntP_succ]; push_cast; ring
    · intro i' hi'; rw [Function.update_of_ne (by omega)]; exact hfl i' hi'
    · rw [Function.update_of_ne (by norm_num)]; exact h56
  refine (SHT.seq k1 (SHT.seq k2 (SHT.seq k3 k4))).cost_le ?_
  simp only [CKEI, Ex.size]; omega

def CKEU (n s : ℕ) : ℕ := 2 + 5 + forCost s 1 (CKEI n)

theorem keu_ht (hP : KPre I inB COB KB W u σ0) :
    SHT W KEU (· = σ0) (fun σ => KI I COB KB u σ0 (szN I u) σ) (CKEU I.n (szN I u)) := by
  have hW := hP.hW; have hin := hP.hin; have hic := hP.hic; have hck := hP.hck; have hu := hP.hu
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hKF0 : KFr I KB u σ0 σ0 := fun _ _ _ => rfl
  have k1 : SHT W (.asg 55 (.c 0)) (· = σ0) (fun σ => KFr I KB u σ0 σ ∧ σ 55 = 0) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    refine ⟨by norm_num, by simp [Ex.ok, hW0], KFr_upd_scr hKF0 _ _ (by norm_num), ?_⟩
    rw [Function.update_self]; rfl
  have k2 : SHT W (.asg 65 (.rd (.add (.v 64) (.v 47))))
      (fun σ => KFr I KB u σ0 σ ∧ σ 55 = 0) (fun σ => KI I COB KB u σ0 0 σ) 5 := by
    refine (SHT.asg (by simp [Ex.depth]) ?_).cost_le (by simp [Ex.size])
    rintro σ ⟨hF, h55⟩
    obtain ⟨c17, c40, c47, c48, c49, c63, c64⟩ := KFr_const hP hF
    simp only [Ex.ok, Ex.eval, c64, c47, xtn]
    refine ⟨by norm_num, by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega) | simp [hW0]),
      KFr_upd_scr hF _ _ (by norm_num), ?_, ?_, ?_⟩
    · rw [Function.update_self, KFr_co hP hF u hu]
    · rw [Function.update_of_ne (by norm_num), h55]; simp [cntP]
    · intro i' hi'; omega
  have hl := SHT.forL (W := W) (i := 56) (hi := .v 49) (body := KEI)
    (P := KI I COB KB u σ0 0) (szN I u) (fun j σ => KI I COB KB u σ0 j σ)
    (by norm_num) (by simp [Ex.depth]) (by have := xoffN_succ_le_len I u hu; omega)
    (fun σ ⟨hF, h65, h55, hfl⟩ => ⟨KFr_upd_scr hF _ _ (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h65,
      by rw [Function.update_of_ne (by norm_num)]; exact h55,
      fun i' hi' => by omega⟩)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, (KFr_const hP h.1).2.2.2.2.1]⟩)
    (fun j σ y ⟨hF, h65, h55, hfl⟩ => ⟨KFr_upd_scr hF _ _ (by norm_num),
      by rw [Function.update_of_ne (by norm_num)]; exact h65,
      by rw [Function.update_of_ne (by norm_num)]; exact h55,
      fun i' hi' => by rw [Function.update_of_ne (by omega)]; exact hfl i' hi'⟩)
    (fun j hj => kei_ht hP j hj)
  refine (SHT.seq k1 (SHT.seq k2 (hl.mono (fun _ h => h) (fun _ h => h.1) le_rfl))).cost_le ?_
  simp only [CKEU, Ex.size]; omega

end

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

section
variable (I : ListInstance)

theorem cntP_full (co : ℕ → ℤ) (u : ℕ) :
    cntP I co u (szN I u) = szN I u ↔ ∀ i, i < szN I u → keep I co u i := by
  unfold cntP
  constructor
  · intro h i hi
    have e : (Finset.range (szN I u)).filter (fun i => keep I co u i) = Finset.range (szN I u) := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _); simp [h]
    have hm : i ∈ (Finset.range (szN I u)).filter (fun i => keep I co u i) := by rw [e]; simpa using hi
    exact (Finset.mem_filter.mp hm).2
  · intro h
    rw [Finset.filter_true_of_mem (fun i hi => h i (by simpa using hi))]; simp

theorem inW_iff (k : ℕ) (co : ℕ → ℤ) (u : ℕ) (hk : szN I u ≤ k) (hco : co u = -2) :
    InW I k co u ↔ cntP I co u (szN I u) = k := by
  have hc := cntP_le I co u (szN I u)
  have hkeep : ∀ i, keep I co u i ↔ ∀ z, z < I.n → adjN I u z → co z ≠ colN I u i := by
    intro i; unfold keep; rw [if_neg (by rw [hco]; norm_num)]
  constructor
  · rintro ⟨-, hs, hns⟩
    have : cntP I co u (szN I u) = szN I u := by
      rw [cntP_full]; intro i hi; rw [hkeep]; intro z hz hadj he
      apply hns
      refine ⟨z, hz, hadj, by rw [he]; positivity, ?_⟩
      rw [he, Int.toNat_natCast]; exact L31.colN_mem I u i hi
    omega
  · intro h
    have hs : szN I u = k := by omega
    refine ⟨hco, hs, ?_⟩
    rintro ⟨z, hz, hadj, h0, hmem⟩
    obtain ⟨i, hi, hci⟩ := L31.colN_surj I u _ hmem
    have hall := (cntP_full I co u).mp (by omega) i hi
    rw [hkeep] at hall
    exact hall z hz hadj (by rw [hci]; omega)

theorem keep_mono {co co' : ℕ → ℤ} {u i : ℕ} (hu : co' u = co u) (hz : ∀ z, co' z ≠ co z → co z < 0)
    (h : keep I co' u i) : keep I co u i := by
  unfold keep at h ⊢
  rw [hu] at h
  split_ifs at h ⊢ with h1
  · exact h
  · intro z hz' hadj he
    by_cases e : co' z = co z
    · exact h z hz' hadj (e.trans he)
    · have := hz z e; rw [he] at this; omega

theorem cntP_mono {co co' : ℕ → ℤ} {u : ℕ} (hu : co' u = co u) (hz : ∀ z, co' z ≠ co z → co z < 0)
    (j : ℕ) : cntP I co' u j ≤ cntP I co u j := by
  unfold cntP
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, keep_mono I hu hz hi.2⟩

theorem cntP_le_one (co : ℕ → ℤ) (u : ℕ) (h : -1 ≤ co u) : cntP I co u (szN I u) ≤ 1 := by
  unfold cntP
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb
  have ka := ha.2; have kb := hb.2
  unfold keep at ka kb; rw [if_pos h] at ka kb
  exact colN_inj I u a b ha.1 hb.1 (by exact_mod_cast ka.symm.trans kb)

theorem bit_eq_one (p : Prop) : bit p = 1 ↔ p := by
  unfold bit; split_ifs with h <;> simp [h]

theorem filter_Kf_eq (fl : ℕ → ℤ) (co : ℕ → ℤ) (u : ℕ)
    (hfl : ∀ i, i < szN I u → fl (offN I u + 1 + i) = bit (keep I co u i)) :
    (LN I u).filter (Kf fl I u) = ((Finset.range (szN I u)).filter (fun i => keep I co u i)).image (colN I u) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hc, i, hi, rfl, hf⟩
    rw [hfl i hi, bit_eq_one] at hf
    exact ⟨i, ⟨hi, hf⟩, rfl⟩
  · rintro ⟨i, ⟨hi, hk⟩, rfl⟩
    exact ⟨L31.colN_mem I u i hi, i, hi, rfl, by rw [hfl i hi, bit_eq_one]; exact hk⟩

theorem filter_Kf_card (fl : ℕ → ℤ) (co : ℕ → ℤ) (u : ℕ)
    (hfl : ∀ i, i < szN I u → fl (offN I u + 1 + i) = bit (keep I co u i)) :
    ((LN I u).filter (Kf fl I u)).card = cntP I co u (szN I u) := by
  rw [filter_Kf_eq I fl co u hfl, Finset.card_image_of_injOn]
  · rfl
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
    exact colN_inj I u a b ha.1 hb.1 hab

theorem fInst_L (K : ℕ → ℕ → Prop) (v : Fin (fInst I K).n) :
    (fInst I K).L v = (LN I v).filter (K v) := by
  rcases v with ⟨vv, hvv⟩
  change vv < I.n at hvv
  unfold LN; rw [dif_pos hvv]; rfl

theorem maxList_J (k : ℕ) (hk : 2 ≤ k) (fl co : ℕ → ℤ)
    (hfl : ∀ u, u < I.n → ∀ i, i < szN I u → fl (offN I u + 1 + i) = bit (keep I co u i))
    (hc : ∀ u, u < I.n → -1 ≤ co u ∨ cntP I co u (szN I u) < k) :
    MaxListLE (k - 1) (fInst I (Kf fl I)) := by
  intro v
  rw [fInst_L, filter_Kf_card I fl co v (hfl v v.2)]
  rcases hc v v.2 with h | h
  · have := cntP_le_one I co v h; omega
  · omega

def wN (w : Fin I.n → ℕ) (u : ℕ) : ℕ := if h : u < I.n then w ⟨u, h⟩ else 0

theorem col_J (w : Fin I.n → ℕ) (hw : IsListColoring I w) (fl co : ℕ → ℤ)
    (hfl : ∀ u, u < I.n → ∀ i, i < szN I u → fl (offN I u + 1 + i) = bit (keep I co u i))
    (hC : Corr (wN I w) co I.n) : IsListColoring (fInst I (Kf fl I)) w := by
  refine ⟨fun v => ?_, fun u v h => hw.2 u v h⟩
  rcases v with ⟨vv, hvv⟩
  change vv < I.n at hvv
  rw [fInst_L, filter_Kf_eq I fl co vv (hfl vv hvv)]
  have hmem : w ⟨vv, hvv⟩ ∈ LN I vv := by unfold LN; rw [dif_pos hvv]; exact hw.1 _
  obtain ⟨i, hi, hci⟩ := L31.colN_surj I vv _ hmem
  have hwv : wN I w vv = w ⟨vv, hvv⟩ := by unfold wN; rw [dif_pos hvv]
  refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, hci⟩
  unfold keep
  split_ifs with h1
  · rw [hC vv hvv h1, hwv, hci]
  · intro z hz hadj he
    rw [hci] at he
    have h0 : -1 ≤ co z := by rw [he]; omega
    have := hC z hz h0
    rw [he] at this
    have hwz : wN I w z = w ⟨z, hz⟩ := by unfold wN; rw [dif_pos hz]
    rw [hwz] at this
    obtain ⟨hv', hz', hadj'⟩ := hadj
    exact hw.2 ⟨vv, hvv⟩ ⟨z, hz⟩ hadj' (by exact_mod_cast this)

theorem out_J_I (K : ℕ → ℕ → Prop) (y : List ℤ) (h : IsColoringOutput (fInst I K) y) :
    IsColoringOutput I y := by
  obtain ⟨c, ⟨hm, ha⟩, rfl⟩ := h
  exact ⟨c, ⟨fun v => (Finset.mem_filter.mp (hm v)).1, ha⟩, rfl⟩

theorem bitSize_fInst_le (K : ℕ → ℕ → Prop) :
    bitSize (encList (fInst I K)) ≤ bitSize (encList I) := by
  rw [L31.bitSize_encList, L31.bitSize_encList]
  apply Nat.add_le_add (le_of_eq rfl)
  apply Finset.sum_le_sum
  intro u _
  rw [LN_fInst, L31.bitSize_encFinset, L31.bitSize_encFinset]
  have h1 := Finset.card_filter_le (LN I u) (K u)
  have h2 : Nat.size ((LN I u).filter (K u)).card ≤ Nat.size (LN I u).card := Nat.size_le_size h1
  have h3 : ∑ c ∈ (LN I u).filter (K u), (1 + Nat.size c) ≤ ∑ c ∈ LN I u, (1 + Nat.size c) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega

end

theorem card_fin_filter (n : ℕ) (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = ((Finset.range n).filter (fun u => ∃ h : u < n, p ⟨u, h⟩)).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext u
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v.2, v.2, hv⟩
  · rintro ⟨hu, h, hp⟩; exact ⟨⟨u, h⟩, hp, rfl⟩

section
variable (I : ListInstance) (k Δ₁ : ℕ) (w : Fin I.n → ℕ)

noncomputable def NbC (u col : ℕ) : Finset ℕ :=
  (Finset.range I.n).filter (fun z => adjN I u z ∧ wN I w z = col)

def GoodN (u : ℕ) : Prop := szN I u = k ∧ ∃ col ∈ LN I u, Δ₁ < (NbC I w u col).card

noncomputable def colG (u : ℕ) : ℕ :=
  if h : GoodN I k Δ₁ w u then Classical.choose h.2 else 0

noncomputable def TG (u : ℕ) : Finset ℕ := NbC I w u (colG I k Δ₁ w u)

noncomputable def GG : Finset ℕ := (Finset.range I.n).filter (fun u => GoodN I k Δ₁ w u)

theorem TG_spec (u : ℕ) (h : GoodN I k Δ₁ w u) :
    colG I k Δ₁ w u ∈ LN I u ∧ Δ₁ < (TG I k Δ₁ w u).card := by
  unfold TG colG; rw [dif_pos h]; exact Classical.choose_spec h.2

theorem TG_lt (u z : ℕ) (hz : z ∈ TG I k Δ₁ w u) : z < I.n := by
  unfold TG NbC at hz; exact Finset.mem_range.mp (Finset.mem_filter.mp hz).1

theorem bad_card :
    ((Finset.range I.n).filter (fun u => szN I u = k ∧ ¬ GoodN I k Δ₁ w u)).card ≤ badCount k Δ₁ I w := by
  unfold badCount
  rw [card_fin_filter]
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
  obtain ⟨hun, hs, hg⟩ := hu
  refine ⟨hun, hun, ?_, ?_⟩
  · unfold IsActive; unfold szN LN at hs; rwa [dif_pos hun] at hs
  · intro col hcol
    rw [card_fin_filter]
    by_contra hlt
    push Not at hlt
    apply hg
    refine ⟨hs, col, by unfold LN; rw [dif_pos hun]; exact hcol, lt_of_lt_of_le hlt ?_⟩
    apply Finset.card_le_card
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_range] at hz
    obtain ⟨hzn, hz', hadj, hwz⟩ := hz
    unfold NbC
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hzn, ⟨hun, hzn, hadj⟩, ?_⟩
    unfold wN; rw [dif_pos hzn]; exact hwz

theorem wc_bridge (co : ℕ → ℤ) (hC : Corr (wN I w) co I.n) :
    Wc I k co 0 ≤ badCount k Δ₁ I w +
      ((GG I k Δ₁ w).filter (fun u => Free (TG I k Δ₁ w) co I.n u)).card := by
  unfold Wc
  refine le_trans (Finset.card_le_card (t := ((Finset.range I.n).filter
    (fun u => szN I u = k ∧ ¬ GoodN I k Δ₁ w u)) ∪
      (GG I k Δ₁ w).filter (fun u => Free (TG I k Δ₁ w) co I.n u)) ?_)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (bad_card I k Δ₁ w) _))
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_Ico] at hu
  obtain ⟨⟨-, hun⟩, hco, hs, hns⟩ := hu
  rw [Finset.mem_union]
  by_cases hg : GoodN I k Δ₁ w u
  · right
    unfold GG
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨hun, hg⟩, fun z hz hzn => ?_⟩
    by_contra hz2
    push Not at hz2
    apply hns
    have hcz := hC z hzn hz2
    have hT := hz
    unfold TG NbC at hT
    simp only [Finset.mem_filter, Finset.mem_range] at hT
    obtain ⟨-, hadj, hwz⟩ := hT
    refine ⟨z, hzn, hadj, by rw [hcz]; positivity, ?_⟩
    rw [hcz, Int.toNat_natCast, hwz]
    exact (TG_spec I k Δ₁ w u hg).1
  · left
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hun, hs, hg⟩

end

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

noncomputable def gv (I : ListInstance) (v i : ℕ) : ℤ := if i < szN I v then (colN I v i : ℤ) else -1

def SETC : St := .ite (.add (.v 50) (.c 1)) (.v 49)
  (.wr (.add (.v 64) (.v 47)) (.rd (.add (.add (.v 48) (.c 1)) (.v 50))))
  (.wr (.add (.v 64) (.v 47)) (.c (-1)))

structure PhS (I : ListInstance) (inB COB KB W : ℕ) (σ : ℕ → ℤ) : Prop where
  h17 : σ 17 = inB
  h40 : σ 40 = I.n
  h63 : σ 63 = (KB : ℤ) - inB
  h64 : σ 64 = COB
  hx : ∀ j, j < (encList I).length → σ (inB + j) = (encList I).getD j 0
  hin : 100 ≤ inB
  hic : inB + (encList I).length ≤ COB
  hck : COB + I.n ≤ KB
  hW : KB + (encList I).length + 100 < 2 ^ W

def SP (COB KB L : ℕ) (a : ℕ) : Prop := (47 ≤ a ∧ a ≤ 59) ∨ a = 65 ∨ (COB ≤ a ∧ a < KB + L)

def Fr (S : ℕ → Prop) (σT σ : ℕ → ℤ) : Prop := ∀ a, ¬ S a → σ a = σT a

theorem Fr.upd {S : ℕ → Prop} {σT σ : ℕ → ℤ} (h : Fr S σT σ) (a : ℕ) (z : ℤ) (ha : S a) :
    Fr S σT (Function.update σ a z) := fun b hb => by
  rw [Function.update_of_ne (by rintro rfl; exact hb ha)]; exact h b hb

theorem Fr.trans {S : ℕ → Prop} {σ1 σ2 σ3 : ℕ → ℤ} (h1 : Fr S σ1 σ2) (h2 : Fr S σ2 σ3) :
    Fr S σ1 σ3 := fun a ha => (h2 a ha).trans (h1 a ha)

theorem Fr.mono {S S' : ℕ → Prop} {σT σ : ℕ → ℤ} (h : Fr S σT σ) (hS : ∀ a, S a → S' a) :
    Fr S' σT σ := fun a ha => h a (fun h' => ha (hS a h'))

theorem PhS.of_fr {I : ListInstance} {inB COB KB W : ℕ} {σT σ : ℕ → ℤ} (h : PhS I inB COB KB W σT)
    (hf : Fr (SP COB KB (encList I).length) σT σ) : PhS I inB COB KB W σ := by
  have := h.hin; have := h.hic; have := h.hck
  refine ⟨?_, ?_, ?_, ?_, ?_, h.hin, h.hic, h.hck, h.hW⟩
  · rw [hf 17 (by unfold SP; omega)]; exact h.h17
  · rw [hf 40 (by unfold SP; omega)]; exact h.h40
  · rw [hf 63 (by unfold SP; omega)]; exact h.h63
  · rw [hf 64 (by unfold SP; omega)]; exact h.h64
  · intro j hj; rw [hf (inB + j) (by unfold SP; omega)]; exact h.hx j hj

theorem setc_ht {I : ListInstance} {inB COB KB W : ℕ} (k : ℕ) (σ0 : ℕ → ℤ) (hS : PhS I inB COB KB W σ0)
    (v : ℕ) (hv : v < I.n) (h47 : σ0 47 = v) (h48 : σ0 48 = inB + offN I v) (h49 : σ0 49 = szN I v)
    (h50 : 0 ≤ σ0 50) (h50' : σ0 50 < 2 ^ k) (hk : 2 ^ k + 2 < 2 ^ W) :
    SHT W SETC (· = σ0) (· = Function.update σ0 (COB + v) (gv I v (σ0 50).toNat)) 21 := by
  have hW := hS.hW; have hin := hS.hin; have hic := hS.hic; have hck := hS.hck
  have hl1 := xoffN_succ_le_len I v hv
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  obtain ⟨r, hr⟩ : ∃ r : ℕ, σ0 50 = r := ⟨(σ0 50).toNat, by omega⟩
  have hrk : r < 2 ^ k := by
    have : (r : ℤ) < 2 ^ k := hr ▸ h50'
    exact_mod_cast this
  have hkW : ((2 : ℤ) ^ k) + 2 < (2 : ℤ) ^ W := by exact_mod_cast hk
  have hWW : ((KB + (encList I).length + 100 : ℕ) : ℤ) < (2 : ℤ) ^ W := by exact_mod_cast hW
  push_cast at hWW
  have e64 : ((COB : ℤ) + (v : ℤ)).toNat = COB + v := by omega
  have k1 : SHT W (.wr (.add (.v 64) (.v 47)) (.rd (.add (.add (.v 48) (.c 1)) (.v 50))))
      (fun σ => σ = σ0 ∧ Ex.eval σ (.add (.v 50) (.c 1)) ≤ Ex.eval σ (.v 49))
      (· = Function.update σ0 (COB + v) (gv I v (σ0 50).toNat)) 10 := by
    apply SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth])
    rintro σ ⟨rfl, hle⟩
    simp only [Ex.eval, hr, h49] at hle
    have hrs : r < szN I v := by omega
    have ev : σ (inB + (offN I v + 1 + r)) = colN I v r := by
      rw [hS.hx _ (by omega), encList_col I v r hv hrs]
    simp only [Ex.ok, Ex.eval, hS.h64, h47, h48, hr]
    have e2 : ((inB : ℤ) + (offN I v : ℤ) + 1 + (r : ℤ)).toNat = inB + (offN I v + 1 + r) := by omega
    rw [e2, e64, ev]
    refine ⟨by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega) | simp [hW0]),
      by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega) | simp [hW0]),
      by omega, ?_⟩
    unfold gv; rw [if_pos (by simpa using hrs)]; simp
  have k2 : SHT W (.wr (.add (.v 64) (.v 47)) (.c (-1)))
      (fun σ => σ = σ0 ∧ ¬ Ex.eval σ (.add (.v 50) (.c 1)) ≤ Ex.eval σ (.v 49))
      (· = Function.update σ0 (COB + v) (gv I v (σ0 50).toNat)) 5 := by
    apply SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth])
    rintro σ ⟨rfl, hle⟩
    simp only [Ex.eval, hr, h49] at hle
    have hrs : ¬ r < szN I v := by omega
    simp only [Ex.ok, Ex.eval, hS.h64, h47, hr]
    rw [e64]
    refine ⟨⟨by norm_num, by norm_num, by omega⟩, by simp; omega, by omega, ?_⟩
    unfold gv; rw [if_neg (by simpa using hrs)]
  have k3 := SHT.ite (W := W) (a := .add (.v 50) (.c 1)) (b := .v 49) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ hσ => by
      subst hσ; simp only [Ex.ok, Ex.eval, hr]
      refine ⟨⟨by norm_num, by simp; omega, by omega⟩, by norm_num⟩) k1 k2
  exact k3.cost_le (by simp [Ex.size])

theorem inv16_avg (r t : ℕ) (hr : 16 ≤ r) (f : (ℕ → ℤ) → ℝ) (hf : Inv16 f) :
    Inv16 (fun σ0 => (∑ v ∈ Finset.range (2 ^ t), f (Function.update σ0 r v)) / 2 ^ t) := by
  intro σ σ' hA
  simp only
  congr 1; apply Finset.sum_congr rfl; intro v _
  apply hf; intro a ha
  by_cases har : a = r
  · subst har; simp
  · rw [Function.update_of_ne har, Function.update_of_ne har]; exact hA a ha

theorem rand_gen {W : ℕ} (r i c t : ℕ) (hr : 16 ≤ r) (hi : 16 ≤ i) (hc : 16 ≤ c)
    (hri : r ≠ i) (hrc : r ≠ c) (hic : i ≠ c) (hW : 2 ^ (t + 1) + 2 < 2 ^ W)
    (P : (ℕ → ℤ) → Prop) (f : (ℕ → ℤ) → ℝ) (hf : Inv16 f)
    (hfi : ∀ σ (z : ℤ), f (Function.update σ i z) = f σ)
    (hfc : ∀ σ (z : ℤ), f (Function.update σ c z) = f σ) :
    PSHT W (RAND r i c t) P
      (fun σ => ∃ σ0, P σ0 ∧ (∀ a, a ≠ r → a ≠ i → a ≠ c → σ a = σ0 a) ∧ 0 ≤ σ r ∧ σ r < 2 ^ t)
      f (fun σ0 => (∑ v ∈ Finset.range (2 ^ t), f (Function.update σ0 r v)) / 2 ^ t)
      t (CRAND t) := by
  have hg : Inv16 (fun σ0 => (∑ v ∈ Finset.range (2 ^ t), f (Function.update σ0 r v)) / 2 ^ t) := by
    intro σ σ' hA
    simp only
    congr 1; apply Finset.sum_congr rfl; intro v _
    apply hf; intro a ha
    by_cases har : a = r
    · subst har; simp
    · rw [Function.update_of_ne har, Function.update_of_ne har]; exact hA a ha
  apply PSHT.of_forall'
  intro σ0 hP
  exact (rand_psht r i c t hr hi hc hri hrc hic hW σ0 f hf hfi hfc).mono (fun _ h => h)
    (fun σ h => ⟨σ0, hP, h⟩) hf hf (Inv16.const _) hg (fun _ _ => le_rfl)
    (fun σ h => by rw [h]) le_rfl le_rfl

def PTR0 : St := .asg 48 (.add (.add (.v 17) (.c 1)) (.mul (.v 40) (.v 40)))

def ZBODY (t k : ℕ) : PS := .seq (.st (.asg 49 (.rd (.v 48))))
  (.seq (RAND 50 51 52 t) (.seq (.ite (.v 50) (.c 0) (.seq (RAND 50 51 52 k) (.st SETC))
      (.st (.wr (.add (.v 64) (.v 47)) (.c (-2)))))
    (.st (.asg 48 (.add (.add (.v 48) (.c 1)) (.v 49))))))

def ZPH (t k : ℕ) : PS := .seq (.st PTR0) (PS.forL 47 (.v 40) (ZBODY t k))

theorem coOf_upd_lt {COB a : ℕ} (σ : ℕ → ℤ) (z : ℤ) (h : a < COB) :
    coOf COB (Function.update σ a z) = coOf COB σ := by
  funext u; unfold coOf; rw [Function.update_of_ne (by omega)]

theorem coOf_upd_self (COB v : ℕ) (σ : ℕ → ℤ) (z : ℤ) :
    coOf COB (Function.update σ (COB + v) z) = Function.update (coOf COB σ) v z := by
  funext u; unfold coOf
  by_cases e : u = v
  · subst e; simp
  · rw [Function.update_of_ne (by omega), Function.update_of_ne e]

theorem inv16_co (COB : ℕ) (hC : 16 ≤ COB) (F : ℤ → (ℕ → ℤ) → ℝ) :
    Inv16 (fun σ => F (σ 50) (coOf COB σ)) :=
  L31.Inv16_of (fun a => a = 50 ∨ COB ≤ a) (fun a h => by omega) (fun σ σ' h => by
    have e1 : σ 50 = σ' 50 := h 50 (Or.inl rfl)
    have e2 : coOf COB σ = coOf COB σ' := by funext u; unfold coOf; exact h _ (Or.inr (by omega))
    simp only [e1, e2])

theorem inv16_co' (COB : ℕ) (hC : 16 ≤ COB) (F : (ℕ → ℤ) → ℝ) :
    Inv16 (fun σ => F (coOf COB σ)) := inv16_co COB hC (fun _ co => F co)

section
variable (I : ListInstance) (inB COB KB W : ℕ) (σT : ℕ → ℤ)

def ZI (v : ℕ) (σ : ℕ → ℤ) : Prop :=
  Fr (SP COB KB (encList I).length) σT σ ∧ σ 48 = inB + offN I v ∧ ∀ u, u < v → -2 ≤ σ (COB + u)

noncomputable def hAz (k : ℕ) (φ : ℕ → (ℕ → ℤ) → ℝ) (v : ℕ) (co : ℕ → ℤ) : ℝ :=
  (∑ i ∈ Finset.range (2 ^ k), φ (v + 1) (Function.update co v (gv I v i))) / 2 ^ k

noncomputable def CZB (t k : ℕ) : ℕ := 3 + (CRAND t + ((1 + 1 + ((CRAND k + 21) + 5 + 2)) + 6))

theorem zbody_psht (hS : PhS I inB COB KB W σT) (t k : ℕ) (ht : 2 ^ (t + 1) + 2 < 2 ^ W)
    (hk : 2 ^ (k + 1) + 2 < 2 ^ W) (φ : ℕ → (ℕ → ℤ) → ℝ) (v : ℕ) (hv : v < I.n)
    (hstep : ∀ co, φ v co ≤ (1 / 2 ^ t) * hAz I k φ v co +
      (1 - 1 / 2 ^ t) * φ (v + 1) (Function.update co v (-2))) :
    PSHT W (ZBODY t k) (fun σ => ZI I inB COB KB σT v σ ∧ σ 47 = v)
      (fun σ => ZI I inB COB KB σT (v + 1) σ ∧ σ 47 = v)
      (fun σ => φ (v + 1) (coOf COB σ)) (fun σ => φ v (coOf COB σ)) (0 + (t + (k + 0))) (CZB t k) := by
  have hW := hS.hW; have hin := hS.hin; have hic := hS.hic; have hck := hS.hck
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hl1 := xoffN_succ_le_len I v hv
  have hC16 : 16 ≤ COB := by omega
  have hkW : 2 ^ k + 2 < 2 ^ W := by
    have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega); omega

  let Z1 : (ℕ → ℤ) → Prop := fun σ => (ZI I inB COB KB σT v σ ∧ σ 47 = v) ∧ σ 49 = szN I v
  let Z4 : (ℕ → ℤ) → Prop := fun σ => Fr (SP COB KB (encList I).length) σT σ ∧ σ 48 = inB + offN I v ∧
    σ 47 = v ∧ σ 49 = szN I v ∧ ∀ u, u < v + 1 → -2 ≤ σ (COB + u)

  let gA : (ℕ → ℤ) → ℝ := fun σ => hAz I k φ v (coOf COB σ)
  let gB : (ℕ → ℤ) → ℝ := fun σ => φ (v + 1) (Function.update (coOf COB σ) v (-2))
  let h2 : (ℕ → ℤ) → ℝ := fun σ => if σ 50 ≤ 0 then gA σ else gB σ
  let h3 : (ℕ → ℤ) → ℝ := fun σ => φ (v + 1) (Function.update (coOf COB σ) v (gv I v (σ 50).toNat))
  have i2 : Inv16 h2 := inv16_co COB hC16 (fun z co => if z ≤ 0 then hAz I k φ v co else
    φ (v + 1) (Function.update co v (-2)))
  have i3 : Inv16 h3 := inv16_co COB hC16 (fun z co => φ (v + 1) (Function.update co v (gv I v z.toNat)))
  have iv : Inv16 (fun σ => φ v (coOf COB σ)) := inv16_co' COB hC16 (φ v)
  have iv1 : Inv16 (fun σ => φ (v + 1) (coOf COB σ)) := inv16_co' COB hC16 (φ (v + 1))

  have s1 : PSHT W (.st (.asg 49 (.rd (.v 48)))) (fun σ => ZI I inB COB KB σT v σ ∧ σ 47 = v) Z1
      (fun σ => φ v (coOf COB σ)) (fun σ => φ v (coOf COB σ)) 0 3 := by
    apply PSHT.st _ iv iv
    intro σ0 ⟨⟨hF, h48, hco⟩, h47⟩
    have hP := hS.of_fr hF
    apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    simp only [Ex.ok, Ex.eval, h48]
    have e1 : ((inB : ℤ) + (offN I v : ℤ)).toNat = inB + offN I v := by omega
    rw [e1, hP.hx _ (by omega), encList_size I v hv]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, ⟨⟨⟨hF.upd _ _ (by unfold SP; omega), ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h48
    · intro u hu; rw [Function.update_of_ne (by omega)]; exact hco u hu
    · rw [Function.update_of_ne (by norm_num)]; exact h47
    · rw [Function.update_self]
    · rw [coOf_upd_lt _ _ (by omega)]

  have s2 := rand_gen (W := W) 50 51 52 t (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ht Z1 h2 i2
    (fun σ z => by simp only [h2, gA, gB, Function.update_of_ne (show (50 : ℕ) ≠ 51 by norm_num),
      coOf_upd_lt σ z (show 51 < COB by omega)])
    (fun σ z => by simp only [h2, gA, gB, Function.update_of_ne (show (50 : ℕ) ≠ 52 by norm_num),
      coOf_upd_lt σ z (show 52 < COB by omega)])

  have sT1 := rand_gen (W := W) 50 51 52 k (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hk (fun σ => (∃ σ0, Z1 σ0 ∧ (∀ a, a ≠ 50 → a ≠ 51 → a ≠ 52 → σ a = σ0 a) ∧ 0 ≤ σ 50 ∧
      σ 50 < 2 ^ t) ∧ Ex.eval σ (.v 50) ≤ Ex.eval σ (.c 0)) h3 i3
    (fun σ z => by simp only [h3, Function.update_of_ne (show (50 : ℕ) ≠ 51 by norm_num),
      coOf_upd_lt σ z (show 51 < COB by omega)])
    (fun σ z => by simp only [h3, Function.update_of_ne (show (50 : ℕ) ≠ 52 by norm_num),
      coOf_upd_lt σ z (show 52 < COB by omega)])
  have z1fr : ∀ σ σ0, Z1 σ0 → (∀ a, a ≠ 50 → a ≠ 51 → a ≠ 52 → σ a = σ0 a) → Z1 σ := by
    rintro σ σ0 ⟨⟨⟨hF, h48, hco⟩, h47⟩, h49⟩ hfr
    refine ⟨⟨⟨fun a ha => ?_, by rw [hfr 48 (by norm_num) (by norm_num) (by norm_num)]; exact h48,
      fun u hu => by rw [hfr _ (by omega) (by omega) (by omega)]; exact hco u hu⟩,
      by rw [hfr 47 (by norm_num) (by norm_num) (by norm_num)]; exact h47⟩,
      by rw [hfr 49 (by norm_num) (by norm_num) (by norm_num)]; exact h49⟩
    by_cases e : a = 50 ∨ a = 51 ∨ a = 52
    · exfalso; apply ha; unfold SP; omega
    · push Not at e; rw [hfr a e.1 e.2.1 e.2.2]; exact hF a ha
  have sT2 : PSHT W (.st SETC)
      (fun σ => ∃ σ0, ((∃ σ1, Z1 σ1 ∧ (∀ a, a ≠ 50 → a ≠ 51 → a ≠ 52 → σ0 a = σ1 a) ∧ 0 ≤ σ0 50 ∧
        σ0 50 < 2 ^ t) ∧ Ex.eval σ0 (.v 50) ≤ Ex.eval σ0 (.c 0)) ∧
        (∀ a, a ≠ 50 → a ≠ 51 → a ≠ 52 → σ a = σ0 a) ∧ 0 ≤ σ 50 ∧ σ 50 < 2 ^ k)
      Z4 (fun σ => φ (v + 1) (coOf COB σ)) h3 0 21 := by
    apply PSHT.st _ iv1 i3
    rintro σ0 ⟨σ1, ⟨⟨σ2, hz2, hfr2, -⟩, -⟩, hfr1, h50, h50'⟩
    have hz := z1fr σ0 σ1 (z1fr σ1 σ2 hz2 hfr2) hfr1
    obtain ⟨⟨⟨hF, h48, hco⟩, h47⟩, h49⟩ := hz
    have hP := hS.of_fr hF
    refine (setc_ht k σ0 hP v hv h47 h48 h49 h50 h50' hkW).mono (fun _ h => h) ?_ le_rfl
    rintro σ rfl
    refine ⟨⟨hF.upd _ _ (by unfold SP; omega), by rw [Function.update_of_ne (by omega)]; exact h48,
      by rw [Function.update_of_ne (by omega)]; exact h47, by rw [Function.update_of_ne (by omega)]; exact h49,
      fun u hu => ?_⟩, ?_⟩
    · by_cases e : u = v
      · subst e; rw [Function.update_self]; unfold gv; split_ifs <;> simp
      · rw [Function.update_of_ne (by omega)]; exact hco u (by omega)
    · simp only [h3]; rw [coOf_upd_self]
  have sE : PSHT W (.st (.wr (.add (.v 64) (.v 47)) (.c (-2))))
      (fun σ => (∃ σ0, Z1 σ0 ∧ (∀ a, a ≠ 50 → a ≠ 51 → a ≠ 52 → σ a = σ0 a) ∧ 0 ≤ σ 50 ∧
      σ 50 < 2 ^ t) ∧ ¬ Ex.eval σ (.v 50) ≤ Ex.eval σ (.c 0))
      Z4 (fun σ => φ (v + 1) (coOf COB σ)) h2 0 5 := by
    apply PSHT.st _ iv1 i2
    rintro σ0 ⟨⟨σ1, hz1, hfr1, -⟩, hlt⟩
    have hz := z1fr σ0 σ1 hz1 hfr1
    obtain ⟨⟨⟨hF, h48, hco⟩, h47⟩, h49⟩ := hz
    have hP := hS.of_fr hF
    apply SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth])
    rintro σ rfl
    simp only [Ex.ok, Ex.eval, hP.h64, h47]
    have e64 : ((COB : ℤ) + (v : ℤ)).toNat = COB + v := by omega
    rw [e64]
    refine ⟨⟨by norm_num, by norm_num, by omega⟩, by simp; omega, by omega, ⟨hF.upd _ _ (by unfold SP; omega),
      by rw [Function.update_of_ne (by omega)]; exact h48,
      by rw [Function.update_of_ne (by omega)]; exact h47, by rw [Function.update_of_ne (by omega)]; exact h49,
      fun u hu => ?_⟩, ?_⟩
    · by_cases e : u = v
      · subst e; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega)]; exact hco u (by omega)
    · simp only [Ex.eval] at hlt
      simp only [h2, gB, if_neg hlt]; rw [coOf_upd_self]
  have sI := PSHT.ite (W := W) (a := .v 50) (b := .c 0) (s1 := .seq (RAND 50 51 52 k) (.st SETC))
    (s2 := .st (.wr (.add (.v 64) (.v 47)) (.c (-2))))
    (P := fun σ => ∃ σ0, Z1 σ0 ∧ (∀ a, a ≠ 50 → a ≠ 51 → a ≠ 52 → σ a = σ0 a) ∧ 0 ≤ σ 50 ∧ σ 50 < 2 ^ t)
    (Q := Z4) (f := fun σ => φ (v + 1) (coOf COB σ)) (g := h2) (K := k)
    i2 (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok, hW0]⟩)
    ((PSHT.seq sT1 sT2).mono (fun _ h => h) (fun _ h => h) iv1 iv1 (inv16_avg 50 k (by norm_num) h3 i3) i2
      (fun _ _ => le_rfl)
      (fun σ ⟨_, hle⟩ => by
        simp only [Ex.eval] at hle
        simp only [h2, gA, h3, if_pos hle, hAz]
        apply le_of_eq; congr 1; apply Finset.sum_congr rfl; intro i _
        rw [coOf_upd_lt _ _ (by omega), Function.update_self]; simp) (by omega) le_rfl)
    (sE.mono (fun _ h => h) (fun _ h => h) iv1 iv1 i2 i2 (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (by omega) le_rfl)

  have s4 : PSHT W (.st (.asg 48 (.add (.add (.v 48) (.c 1)) (.v 49)))) Z4
      (fun σ => ZI I inB COB KB σT (v + 1) σ ∧ σ 47 = v)
      (fun σ => φ (v + 1) (coOf COB σ)) (fun σ => φ (v + 1) (coOf COB σ)) 0 6 := by
    apply PSHT.st _ iv1 iv1
    rintro σ0 ⟨hF, h48, h47, h49, hco⟩
    apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    simp only [Ex.ok, Ex.eval, h48, h49]
    refine ⟨by norm_num, by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega) | simp [hW0]),
      ⟨⟨hF.upd _ _ (by unfold SP; omega), ?_, fun u hu => by rw [Function.update_of_ne (by omega)]; exact hco u hu⟩,
      by rw [Function.update_of_ne (by norm_num)]; exact h47⟩, by rw [coOf_upd_lt _ _ (by omega)]⟩
    rw [Function.update_self, offN_succ]; push_cast; ring

  have s2' : PSHT W (RAND 50 51 52 t) Z1
      (fun σ => ∃ σ0, Z1 σ0 ∧ (∀ a, a ≠ 50 → a ≠ 51 → a ≠ 52 → σ a = σ0 a) ∧ 0 ≤ σ 50 ∧ σ 50 < 2 ^ t)
      h2 (fun σ => φ v (coOf COB σ)) t (CRAND t) := by
    refine s2.mono (fun _ h => h) (fun _ h => h) i2 i2 (inv16_avg 50 t (by norm_num) h2 i2) iv
      (fun _ _ => le_rfl) ?_ le_rfl le_rfl
    intro σ0 _
    refine le_trans (hstep (coOf COB σ0)) (le_of_eq ?_)
    have e : ∀ i ∈ Finset.range (2 ^ t), h2 (Function.update σ0 50 (i : ℤ)) =
        if i = 0 then hAz I k φ v (coOf COB σ0) else φ (v + 1) (Function.update (coOf COB σ0) v (-2)) := by
      intro i _
      simp only [h2, gA, gB, Function.update_self, coOf_upd_lt _ _ (show 50 < COB by omega)]
      split_ifs with h1 h2' h2' <;> first | rfl | omega
    rw [Finset.sum_congr rfl e, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have c1 : ((Finset.range (2 ^ t)).filter (fun i => i = 0)).card = 1 := by
      rw [Finset.card_eq_one]; refine ⟨0, ?_⟩; ext i; simp only [Finset.mem_filter, Finset.mem_range,
        Finset.mem_singleton]; constructor
      · rintro ⟨-, h⟩; exact h
      · rintro rfl; exact ⟨Nat.two_pow_pos t, rfl⟩
    have c2 : ((Finset.range (2 ^ t)).filter (fun i => ¬ i = 0)).card = 2 ^ t - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (by simp), Finset.card_range]
    rw [c1, c2]
    have h2t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    have hc : (((2 ^ t - 1 : ℕ)) : ℝ) = 2 ^ t - 1 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring
    simp only [nsmul_eq_mul, hc]
    field_simp
    ring
  have hall := PSHT.seq s1 (PSHT.seq s2' (PSHT.seq sI s4))
  refine hall.mono (fun _ h => h) (fun _ h => h) iv1 iv1 iv iv (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (by omega) ?_
  · simp only [CZB, Ex.size]; omega

theorem ptr0_ht (σ0 : ℕ → ℤ) (hP : PhS I inB COB KB W σ0) :
    SHT W PTR0 (· = σ0) (· = Function.update σ0 48 (inB + offN I 0)) 8 := by
  have hW := hP.hW; have hin := hP.hin; have hic := hP.hic; have hck := hP.hck
  have hnn := xnn_le_len I
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hm : ((I.n : ℤ) * (I.n : ℤ)) = ((I.n * I.n : ℕ) : ℤ) := by push_cast; ring
  refine (SHT.asg (by simp [Ex.depth]) ?_).cost_le (by simp [Ex.size])
  rintro σ rfl
  simp only [Ex.ok, Ex.eval, hP.h17, hP.h40, hm]
  have e3 : ((inB : ℤ) + 1 + (I.n : ℤ) * (I.n : ℤ)).natAbs < 2 ^ W := by
    have : ((inB : ℤ) + 1 + (I.n : ℤ) * (I.n : ℤ)) = ((inB + 1 + I.n * I.n : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]; omega
  refine ⟨by norm_num, by and_intros <;> (first | (norm_num; done) | omega | exact e3 | (norm_num; omega) | (simp; omega) | simp [hW0]), ?_⟩
  congr 1; simp only [offN, Finset.range_zero, Finset.sum_empty]; push_cast; ring

theorem zph_psht (hS : PhS I inB COB KB W σT) (t k : ℕ) (ht : 2 ^ (t + 1) + 2 < 2 ^ W)
    (hk : 2 ^ (k + 1) + 2 < 2 ^ W) (φ : ℕ → (ℕ → ℤ) → ℝ)
    (hstep : ∀ v, v < I.n → ∀ co, φ v co ≤ (1 / 2 ^ t) * hAz I k φ v co +
      (1 - 1 / 2 ^ t) * φ (v + 1) (Function.update co v (-2))) :
    PSHT W (ZPH t k) (fun σ => Fr (SP COB KB (encList I).length) σT σ)
      (fun σ => ZI I inB COB KB σT I.n σ ∧ σ 47 = I.n)
      (fun σ => φ I.n (coOf COB σ)) (fun σ => φ 0 (coOf COB σ)) (0 + I.n * (0 + (t + (k + 0))))
      (8 + forCost I.n (Ex.size (.v 40)) (CZB t k)) := by
  have hW := hS.hW; have hin := hS.hin; have hic := hS.hic; have hck := hS.hck
  have hC16 : 16 ≤ COB := by omega
  have hnW : I.n + 2 < 2 ^ W := by have := xnn_le_len I; have := Nat.le_mul_self I.n; omega
  have s1 : PSHT W (.st PTR0) (fun σ => Fr (SP COB KB (encList I).length) σT σ)
      (fun σ => Fr (SP COB KB (encList I).length) σT σ ∧ σ 48 = inB + offN I 0)
      (fun σ => φ 0 (coOf COB σ)) (fun σ => φ 0 (coOf COB σ)) 0 8 := by
    apply PSHT.st _ (inv16_co' COB hC16 _) (inv16_co' COB hC16 _)
    intro σ0 hF
    refine (ptr0_ht I inB COB KB W σ0 (hS.of_fr hF)).mono (fun _ h => h) ?_ le_rfl
    rintro σ rfl
    refine ⟨⟨hF.upd _ _ (by unfold SP; omega), by rw [Function.update_self]⟩, ?_⟩
    rw [coOf_upd_lt _ _ (by omega)]
  have s2 := PSHT.forL (W := W) (i := 47) (hi := .v 40) (body := ZBODY t k)
    (P := fun σ => Fr (SP COB KB (encList I).length) σT σ ∧ σ 48 = inB + offN I 0) I.n
    (fun v σ => ZI I inB COB KB σT v σ) (fun v σ => φ v (coOf COB σ)) (by norm_num) (by simp [Ex.depth]) hnW
    (fun σ ⟨hF, h48⟩ => ⟨hF.upd _ _ (by unfold SP; omega), by rw [Function.update_of_ne (by norm_num)]; exact h48,
      fun u hu => absurd hu (by omega)⟩)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, (hS.of_fr h.1).h40]⟩)
    (fun j σ z ⟨hF, h48, hco⟩ => ⟨hF.upd _ _ (by unfold SP; omega),
      by rw [Function.update_of_ne (by norm_num)]; exact h48,
      fun u hu => by rw [Function.update_of_ne (by omega)]; exact hco u hu⟩)
    (fun j => inv16_co' COB hC16 _) (fun j σ z => by rw [coOf_upd_lt _ _ (by omega)])
    (fun v hv => zbody_psht I inB COB KB W σT hS t k ht hk φ v hv (hstep v hv))
  exact PSHT.seq s1 s2

end

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

def WIN (k : ℕ) : PS := .seq (.st KEU) (.ite (.c k) (.v 55) (.seq (RAND 50 51 52 k) (.st SETC)) (.st .skip))

def WBODY (k : ℕ) : PS := .seq (.st (.asg 49 (.rd (.v 48))))
  (.seq (.ite (.rd (.add (.v 64) (.v 47))) (.c (-2)) (WIN k) (.st .skip))
    (.st (.asg 48 (.add (.add (.v 48) (.c 1)) (.v 49)))))

def WPH (k : ℕ) : PS := .seq (.st PTR0) (PS.forL 47 (.v 40) (WBODY k))

theorem inv16_coR (COB a0 : ℕ) (hC : 16 ≤ COB) (ha : 16 ≤ a0) (F : ℤ → (ℕ → ℤ) → ℝ) :
    Inv16 (fun σ => F (σ a0) (coOf COB σ)) :=
  L31.Inv16_of (fun a => a = a0 ∨ COB ≤ a) (fun a h => by omega) (fun σ σ' h => by
    have e1 : σ a0 = σ' a0 := h a0 (Or.inl rfl)
    have e2 : coOf COB σ = coOf COB σ' := by funext u; unfold coOf; exact h _ (Or.inr (by omega))
    simp only [e1, e2])

section
variable (I : ListInstance) (inB COB KB W : ℕ) (σT : ℕ → ℤ) (k : ℕ)

def CA (σ : ℕ → ℤ) : Prop := ∀ u, u < I.n → -2 ≤ σ (COB + u)
def CB (v : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∀ u, u < v → σ (COB + u) = -2 → cntP I (coOf COB σ) u (szN I u) < k

def WI (v : ℕ) (σ : ℕ → ℤ) : Prop :=
  Fr (SP COB KB (encList I).length) σT σ ∧ σ 48 = inB + offN I v ∧ CA I COB σ ∧ CB I COB k v σ

def WM (v : ℕ) (σ : ℕ → ℤ) : Prop :=
  Fr (SP COB KB (encList I).length) σT σ ∧ σ 48 = inB + offN I v ∧ σ 47 = v ∧ σ 49 = szN I v ∧ CA I COB σ

noncomputable def CWB (n k : ℕ) : ℕ :=
  3 + (4 + 1 + ((CKEU n k + (1 + 1 + ((CRAND k + 21) + 0 + 2))) + 0 + 2) + 6)

theorem coOf_local {COB n : ℕ} {σ σ' : ℕ → ℤ} (h : ∀ u, u < n → σ' (COB + u) = σ (COB + u)) :
    ∀ u, u < n → coOf COB σ' u = coOf COB σ u := fun u hu => h u hu

theorem wbody_psht (hS : PhS I inB COB KB W σT) (hmax : ∀ u, u < I.n → szN I u ≤ k)
    (hk : 2 ^ (k + 1) + 2 < 2 ^ W) (φ : ℕ → (ℕ → ℤ) → ℝ)
    (hloc : ∀ v co co', (∀ u, u < I.n → co u = co' u) → φ v co = φ v co')
    (v : ℕ) (hv : v < I.n)
    (hskip : ∀ co, (∀ u, u < I.n → -2 ≤ co u) → ¬ (co v = -2 ∧ cntP I co v (szN I v) = k) →
      φ v co ≤ φ (v + 1) co)
    (hguess : ∀ co, co v = -2 → cntP I co v (szN I v) = k → φ v co ≤ hAz I k φ v co) :
    PSHT W (WBODY k) (fun σ => WI I inB COB KB σT k v σ ∧ σ 47 = v)
      (fun σ => WI I inB COB KB σT k (v + 1) σ ∧ σ 47 = v)
      (fun σ => φ (v + 1) (coOf COB σ)) (fun σ => φ v (coOf COB σ)) (0 + (k + 0)) (CWB I.n k) := by
  have hW := hS.hW; have hin := hS.hin; have hic := hS.hic; have hck := hS.hck
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hl1 := xoffN_succ_le_len I v hv
  have hC16 : 16 ≤ COB := by omega
  have hkW : 2 ^ k + 2 < 2 ^ W := by
    have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega); omega
  have hk2 : ((k : ℤ)).natAbs < 2 ^ W := by
    have : k < 2 ^ k := Nat.lt_two_pow_self; simp; omega
  have hsv := hmax v hv
  let W1 : (ℕ → ℤ) → Prop := fun σ => WM I inB COB KB σT v σ ∧ CB I COB k v σ
  let W2 : (ℕ → ℤ) → Prop := fun σ => W1 σ ∧ σ (COB + v) = -2 ∧
    σ 55 = cntP I (coOf COB σ) v (szN I v)
  let W4 : (ℕ → ℤ) → Prop := fun σ => WM I inB COB KB σT v σ ∧ CB I COB k (v + 1) σ
  let hA : (ℕ → ℤ) → ℝ := fun σ => hAz I k φ v (coOf COB σ)
  let h2 : (ℕ → ℤ) → ℝ := fun σ => if (k : ℤ) ≤ σ 55 then hA σ else φ (v + 1) (coOf COB σ)
  let h3 : (ℕ → ℤ) → ℝ := fun σ => φ (v + 1) (Function.update (coOf COB σ) v (gv I v (σ 50).toNat))
  have i2 : Inv16 h2 := inv16_coR COB 55 hC16 (by norm_num) (fun z co => if (k : ℤ) ≤ z then hAz I k φ v co
    else φ (v + 1) co)
  have i3 : Inv16 h3 := inv16_co COB hC16 (fun z co => φ (v + 1) (Function.update co v (gv I v z.toNat)))
  have iv : Inv16 (fun σ => φ v (coOf COB σ)) := inv16_co' COB hC16 (φ v)
  have iv1 : Inv16 (fun σ => φ (v + 1) (coOf COB σ)) := inv16_co' COB hC16 (φ (v + 1))

  have s1 : PSHT W (.st (.asg 49 (.rd (.v 48)))) (fun σ => WI I inB COB KB σT k v σ ∧ σ 47 = v) W1
      (fun σ => φ v (coOf COB σ)) (fun σ => φ v (coOf COB σ)) 0 3 := by
    apply PSHT.st _ iv iv
    intro σ0 ⟨⟨hF, h48, hca, hcb⟩, h47⟩
    have hP := hS.of_fr hF
    apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    simp only [Ex.ok, Ex.eval, h48]
    have e1 : ((inB : ℤ) + (offN I v : ℤ)).toNat = inB + offN I v := by omega
    rw [e1, hP.hx _ (by omega), encList_size I v hv]
    have ec : coOf COB (Function.update σ 49 (szN I v : ℤ)) = coOf COB σ := coOf_upd_lt _ _ (by omega)
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, ⟨⟨hF.upd _ _ (by unfold SP; omega), ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h48
    · rw [Function.update_of_ne (by norm_num)]; exact h47
    · rw [Function.update_self]
    · intro u hu; rw [Function.update_of_ne (by omega)]; exact hca u hu
    · intro u hu hc; rw [Function.update_of_ne (by omega)] at hc; rw [ec]; exact hcb u hu hc
    · rw [ec]

  have sK : PSHT W (.st KEU) (fun σ => W1 σ ∧ Ex.eval σ (.rd (.add (.v 64) (.v 47))) ≤ Ex.eval σ (.c (-2)))
      W2 h2 (fun σ => φ v (coOf COB σ)) 0 (CKEU I.n (szN I v)) := by
    apply PSHT.st _ i2 iv
    rintro σ0 ⟨⟨⟨hF, h48, h47, h49, hca⟩, hcb⟩, hle⟩
    have hP := hS.of_fr hF
    have e64 : ((COB : ℤ) + (v : ℤ)).toNat = COB + v := by omega
    simp only [Ex.eval, hP.h64, h47, e64] at hle
    have hcv : σ0 (COB + v) = -2 := le_antisymm hle (hca v hv)
    have hKP : KPre I inB COB KB W v σ0 := ⟨hP.h17, hP.h40, h47, h48, h49, hP.h63, hP.h64, hP.hx, hv,
      hP.hin, hP.hic, hP.hck, hP.hW⟩
    refine (keu_ht hKP).mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hKF, h65, h55, hfl⟩
    have hco : ∀ u, u < I.n → σ (COB + u) = σ0 (COB + u) := fun u hu => KFr_co hKP hKF u hu
    have hcoE : ∀ u, u < I.n → coOf COB σ u = coOf COB σ0 u := hco
    have hcnt : ∀ u, cntP I (coOf COB σ) u (szN I u) = cntP I (coOf COB σ0) u (szN I u) := by
      intro u
      by_cases hu : u < I.n
      · unfold cntP; congr 1; apply Finset.filter_congr; intro i _
        unfold keep
        rw [hcoE u hu]
        split_ifs with h
        · exact Iff.rfl
        · constructor
          · intro H z hz hadj; rw [← hcoE z hz]; exact H z hz hadj
          · intro H z hz hadj; rw [hcoE z hz]; exact H z hz hadj
      · have hsz : szN I u = 0 := by unfold szN LN; rw [dif_neg hu]; rfl
        simp [cntP, hsz]
    have hFr : Fr (SP COB KB (encList I).length) σT σ := by
      intro a ha
      rw [← hF a ha]
      apply hKF a
      · intro h; apply ha; unfold SP; omega
      · by_contra hh; push Not at hh; apply ha; unfold SP; have := xoffN_succ_le_len I v hv; omega
    refine ⟨⟨⟨⟨hFr, ?_, ?_, ?_, fun u hu => by rw [hco u hu]; exact hca u hu⟩, ?_⟩, by rw [hco v hv]; exact hcv,
      by rw [h55, hcnt]⟩, ?_⟩
    · have := (KFr_const hKP hKF).2.2.2.1; exact this
    · exact (KFr_const hKP hKF).2.2.1
    · exact (KFr_const hKP hKF).2.2.2.2.1
    · intro u hu hc; rw [hcnt]; rw [hco u (by omega)] at hc; exact hcb u hu hc
    · simp only [h2, hA]
      have hloc' : ∀ w, φ w (coOf COB σ) = φ w (coOf COB σ0) := fun w => hloc w _ _ hcoE
      have hA' : hAz I k φ v (coOf COB σ) = hAz I k φ v (coOf COB σ0) := by
        unfold hAz; congr 1; apply Finset.sum_congr rfl; intro i _
        apply hloc; intro u hu
        by_cases e : u = v
        · subst e; simp
        · rw [Function.update_of_ne e, Function.update_of_ne e]; exact hcoE u hu
      rw [hA', hloc' (v + 1), h55]
      have hcv' : coOf COB σ0 v = -2 := hcv
      split_ifs with hkk
      · exact hguess _ hcv' (by have := cntP_le I (coOf COB σ0) v (szN I v); omega)
      · apply hskip _ (fun u hu => hca u hu)
        rintro ⟨-, h⟩; change cntP I (coOf COB σ0) v (szN I v) = k at h; omega

  have w2fr : ∀ σ σ0, W2 σ0 → (∀ a, a ≠ 50 → a ≠ 51 → a ≠ 52 → σ a = σ0 a) → W2 σ := by
    rintro σ σ0 ⟨⟨⟨hF, h48, h47, h49, hca⟩, hcb⟩, hcv, h55⟩ hfr
    have hco : coOf COB σ = coOf COB σ0 := by
      funext u; unfold coOf; exact hfr _ (by omega) (by omega) (by omega)
    refine ⟨⟨⟨fun a ha => ?_, by rw [hfr 48 (by norm_num) (by norm_num) (by norm_num)]; exact h48,
      by rw [hfr 47 (by norm_num) (by norm_num) (by norm_num)]; exact h47,
      by rw [hfr 49 (by norm_num) (by norm_num) (by norm_num)]; exact h49,
      fun u hu => by rw [hfr _ (by omega) (by omega) (by omega)]; exact hca u hu⟩,
      fun u hu hc => by rw [hco]; rw [hfr _ (by omega) (by omega) (by omega)] at hc; exact hcb u hu hc⟩,
      by rw [hfr _ (by omega) (by omega) (by omega)]; exact hcv,
      by rw [hfr 55 (by norm_num) (by norm_num) (by norm_num), hco]; exact h55⟩
    by_cases e : a = 50 ∨ a = 51 ∨ a = 52
    · exfalso; apply ha; unfold SP; omega
    · push Not at e; rw [hfr a e.1 e.2.1 e.2.2]; exact hF a ha
  have sR := rand_gen (W := W) 50 51 52 k (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hk (fun σ => W2 σ ∧ Ex.eval σ (.c k) ≤ Ex.eval σ (.v 55)) h3 i3
    (fun σ z => by simp only [h3, Function.update_of_ne (show (50 : ℕ) ≠ 51 by norm_num),
      coOf_upd_lt σ z (show 51 < COB by omega)])
    (fun σ z => by simp only [h3, Function.update_of_ne (show (50 : ℕ) ≠ 52 by norm_num),
      coOf_upd_lt σ z (show 52 < COB by omega)])
  have sS : PSHT W (.st SETC)
      (fun σ => ∃ σ0, (W2 σ0 ∧ Ex.eval σ0 (.c k) ≤ Ex.eval σ0 (.v 55)) ∧
        (∀ a, a ≠ 50 → a ≠ 51 → a ≠ 52 → σ a = σ0 a) ∧ 0 ≤ σ 50 ∧ σ 50 < 2 ^ k)
      W4 (fun σ => φ (v + 1) (coOf COB σ)) h3 0 21 := by
    apply PSHT.st _ iv1 i3
    rintro σ0 ⟨σ1, ⟨hw2, -⟩, hfr1, h50, h50'⟩
    obtain ⟨⟨⟨hF, h48, h47, h49, hca⟩, hcb⟩, hcv, h55⟩ := w2fr σ0 σ1 hw2 hfr1
    have hP := hS.of_fr hF
    refine (setc_ht k σ0 hP v hv h47 h48 h49 h50 h50' hkW).mono (fun _ h => h) ?_ le_rfl
    rintro σ rfl
    have hgv : -1 ≤ gv I v (σ0 50).toNat := by unfold gv; split_ifs <;> simp
    refine ⟨⟨⟨hF.upd _ _ (by unfold SP; omega), by rw [Function.update_of_ne (by omega)]; exact h48,
      by rw [Function.update_of_ne (by omega)]; exact h47, by rw [Function.update_of_ne (by omega)]; exact h49,
      fun u hu => ?_⟩, fun u hu hc => ?_⟩, ?_⟩
    · by_cases e : u = v
      · subst e; rw [Function.update_self]; omega
      · rw [Function.update_of_ne (by omega)]; exact hca u hu
    · rw [coOf_upd_self]
      by_cases e : u = v
      · subst e; rw [Function.update_self] at hc; omega
      · rw [Function.update_of_ne (by omega)] at hc
        refine lt_of_le_of_lt (cntP_mono I (co := coOf COB σ0) (by rw [Function.update_of_ne e]) ?_ _)
          (hcb u (by omega) hc)
        intro z hz
        by_cases e2 : z = v
        · subst e2; show σ0 (COB + z) < 0; rw [hcv]; norm_num
        · rw [Function.update_of_ne e2] at hz; exact absurd rfl hz
    · simp only [h3]; rw [coOf_upd_self]
  have sE2 : PSHT W (.st .skip) (fun σ => W2 σ ∧ ¬ Ex.eval σ (.c k) ≤ Ex.eval σ (.v 55))
      W4 (fun σ => φ (v + 1) (coOf COB σ)) h2 0 0 := by
    apply PSHT.st _ iv1 i2
    rintro σ0 ⟨⟨⟨hM, hcb⟩, hcv, h55⟩, hlt⟩
    refine (SHT.skip _).mono (fun _ h => h) ?_ le_rfl
    rintro σ rfl
    simp only [Ex.eval] at hlt
    refine ⟨⟨hM, fun u hu hc => ?_⟩, ?_⟩
    · by_cases e : u = v
      · subst e; omega
      · exact hcb u (by omega) hc
    · simp only [h2, if_neg hlt]; exact le_rfl
  have sI := PSHT.ite (W := W) (a := .c k) (b := .v 55) (s1 := .seq (RAND 50 51 52 k) (.st SETC))
    (s2 := .st .skip) (P := W2) (Q := W4) (f := fun σ => φ (v + 1) (coOf COB σ)) (g := h2) (K := k)
    i2 (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ _ => ⟨by simpa [Ex.ok] using hk2, by simp [Ex.ok]⟩)
    ((PSHT.seq sR sS).mono (fun _ h => h) (fun _ h => h) iv1 iv1 (inv16_avg 50 k (by norm_num) h3 i3) i2
      (fun _ _ => le_rfl)
      (fun σ ⟨_, hle⟩ => by
        simp only [Ex.eval] at hle
        simp only [h2, hA, h3, if_pos hle, hAz]
        apply le_of_eq; congr 1; apply Finset.sum_congr rfl; intro i _
        rw [coOf_upd_lt _ _ (by omega), Function.update_self]; simp) (by omega) le_rfl)
    (sE2.mono (fun _ h => h) (fun _ h => h) iv1 iv1 i2 i2 (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (by omega) le_rfl)
  have sWIN := PSHT.seq sK sI

  have sO2 : PSHT W (.st .skip)
      (fun σ => W1 σ ∧ ¬ Ex.eval σ (.rd (.add (.v 64) (.v 47))) ≤ Ex.eval σ (.c (-2)))
      W4 (fun σ => φ (v + 1) (coOf COB σ)) (fun σ => φ v (coOf COB σ)) 0 0 := by
    apply PSHT.st _ iv1 iv
    rintro σ0 ⟨⟨⟨hF, h48, h47, h49, hca⟩, hcb⟩, hlt⟩
    have hP := hS.of_fr hF
    have e64 : ((COB : ℤ) + (v : ℤ)).toNat = COB + v := by omega
    simp only [Ex.eval, hP.h64, h47, e64] at hlt
    refine (SHT.skip _).mono (fun _ h => h) ?_ le_rfl
    rintro σ rfl
    refine ⟨⟨⟨hF, h48, h47, h49, hca⟩, fun u hu hc => ?_⟩, ?_⟩
    · by_cases e : u = v
      · subst e; omega
      · exact hcb u (by omega) hc
    · apply hskip _ (fun u hu => hca u hu)
      rintro ⟨h, -⟩; change σ (COB + v) = -2 at h; omega
  have sO := PSHT.ite (W := W) (a := .rd (.add (.v 64) (.v 47))) (b := .c (-2)) (s1 := WIN k)
    (s2 := .st .skip) (P := W1) (Q := W4) (f := fun σ => φ (v + 1) (coOf COB σ))
    (g := fun σ => φ v (coOf COB σ)) (K := 0 + k) iv (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ ⟨⟨hF, h48, h47, h49, hca⟩, _⟩ => by
      have hP := hS.of_fr hF
      have e64 : ((COB : ℤ) + (v : ℤ)).toNat = COB + v := by omega
      simp only [Ex.ok, Ex.eval, hP.h64, h47]
      refine ⟨⟨⟨by norm_num, by norm_num, by omega⟩, by omega⟩, by simp; omega⟩) sWIN
    (sO2.mono (fun _ h => h) (fun _ h => h) iv1 iv1 iv iv (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (by omega) le_rfl)

  have s4 : PSHT W (.st (.asg 48 (.add (.add (.v 48) (.c 1)) (.v 49)))) W4
      (fun σ => WI I inB COB KB σT k (v + 1) σ ∧ σ 47 = v)
      (fun σ => φ (v + 1) (coOf COB σ)) (fun σ => φ (v + 1) (coOf COB σ)) 0 6 := by
    apply PSHT.st _ iv1 iv1
    rintro σ0 ⟨⟨hF, h48, h47, h49, hca⟩, hcb⟩
    apply SHT.asg (by simp [Ex.depth])
    rintro σ rfl
    simp only [Ex.ok, Ex.eval, h48, h49]
    have ec : coOf COB (Function.update σ 48 ((inB : ℤ) + (offN I v : ℤ) + 1 + (szN I v : ℤ))) = coOf COB σ :=
      coOf_upd_lt _ _ (by omega)
    refine ⟨by norm_num, by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega) | simp [hW0]),
      ⟨⟨hF.upd _ _ (by unfold SP; omega), ?_, fun u hu => by rw [Function.update_of_ne (by omega)]; exact hca u hu,
        fun u hu hc => by rw [ec]; rw [Function.update_of_ne (by omega)] at hc; exact hcb u hu hc⟩,
      by rw [Function.update_of_ne (by norm_num)]; exact h47⟩, by rw [ec]⟩
    rw [Function.update_self, offN_succ]; push_cast; ring
  have hall := PSHT.seq s1 (PSHT.seq sO s4)
  refine hall.mono (fun _ h => h) (fun _ h => h) iv1 iv1 iv iv (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (by omega) ?_
  have hc : CKEU I.n (szN I v) ≤ CKEU I.n k := by
    unfold CKEU; have := xforCost_mono_N (S := 1) (T := CKEI I.n) hsv; omega
  simp only [CWB, Ex.size]; omega

theorem wph_psht (hS : PhS I inB COB KB W σT) (hmax : ∀ u, u < I.n → szN I u ≤ k)
    (hk : 2 ^ (k + 1) + 2 < 2 ^ W) (φ : ℕ → (ℕ → ℤ) → ℝ)
    (hloc : ∀ v co co', (∀ u, u < I.n → co u = co' u) → φ v co = φ v co')
    (hskip : ∀ v, v < I.n → ∀ co, (∀ u, u < I.n → -2 ≤ co u) → ¬ (co v = -2 ∧ cntP I co v (szN I v) = k) →
      φ v co ≤ φ (v + 1) co)
    (hguess : ∀ v, v < I.n → ∀ co, co v = -2 → cntP I co v (szN I v) = k → φ v co ≤ hAz I k φ v co) :
    PSHT W (WPH k) (fun σ => Fr (SP COB KB (encList I).length) σT σ ∧ CA I COB σ)
      (fun σ => WI I inB COB KB σT k I.n σ ∧ σ 47 = I.n)
      (fun σ => φ I.n (coOf COB σ)) (fun σ => φ 0 (coOf COB σ)) (0 + I.n * (0 + (k + 0)))
      (8 + forCost I.n (Ex.size (.v 40)) (CWB I.n k)) := by
  have hW := hS.hW; have hin := hS.hin; have hic := hS.hic; have hck := hS.hck
  have hC16 : 16 ≤ COB := by omega
  have hnW : I.n + 2 < 2 ^ W := by have := xnn_le_len I; have := Nat.le_mul_self I.n; omega
  have s1 : PSHT W (.st PTR0) (fun σ => Fr (SP COB KB (encList I).length) σT σ ∧ CA I COB σ)
      (fun σ => (Fr (SP COB KB (encList I).length) σT σ ∧ CA I COB σ) ∧ σ 48 = inB + offN I 0)
      (fun σ => φ 0 (coOf COB σ)) (fun σ => φ 0 (coOf COB σ)) 0 8 := by
    apply PSHT.st _ (inv16_co' COB hC16 _) (inv16_co' COB hC16 _)
    rintro σ0 ⟨hF, hca⟩
    refine (ptr0_ht I inB COB KB W σ0 (hS.of_fr hF)).mono (fun _ h => h) ?_ le_rfl
    rintro σ rfl
    refine ⟨⟨⟨hF.upd _ _ (by unfold SP; omega), fun u hu => by rw [Function.update_of_ne (by omega)]; exact hca u hu⟩,
      by rw [Function.update_self]⟩, ?_⟩
    rw [coOf_upd_lt _ _ (by omega)]
  have s2 := PSHT.forL (W := W) (i := 47) (hi := .v 40) (body := WBODY k)
    (P := fun σ => (Fr (SP COB KB (encList I).length) σT σ ∧ CA I COB σ) ∧ σ 48 = inB + offN I 0) I.n
    (fun v σ => WI I inB COB KB σT k v σ) (fun v σ => φ v (coOf COB σ)) (by norm_num) (by simp [Ex.depth]) hnW
    (fun σ ⟨⟨hF, hca⟩, h48⟩ => ⟨hF.upd _ _ (by unfold SP; omega), by rw [Function.update_of_ne (by norm_num)]; exact h48,
      fun u hu => by rw [Function.update_of_ne (by omega)]; exact hca u hu, fun u hu => absurd hu (by omega)⟩)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, (hS.of_fr h.1).h40]⟩)
    (fun j σ z ⟨hF, h48, hca, hcb⟩ => ⟨hF.upd _ _ (by unfold SP; omega),
      by rw [Function.update_of_ne (by norm_num)]; exact h48,
      fun u hu => by rw [Function.update_of_ne (by omega)]; exact hca u hu,
      fun u hu hc => by rw [coOf_upd_lt _ _ (by omega)]; rw [Function.update_of_ne (by omega)] at hc; exact hcb u hu hc⟩)
    (fun j => inv16_co' COB hC16 _) (fun j σ z => by rw [coOf_upd_lt _ _ (by omega)])
    (fun v hv => wbody_psht I inB COB KB W σT k hS hmax hk φ hloc v hv (hskip v hv) (hguess v hv))
  exact PSHT.seq s1 s2

def KBODY : St := .seq (.asg 49 (.rd (.v 48))) (.seq KEU (.asg 48 (.add (.add (.v 48) (.c 1)) (.v 49))))

def KPH : St := .seq PTR0 (St.forL 47 (.v 40) KBODY)

def SK (KB L : ℕ) (a : ℕ) : Prop := (47 ≤ a ∧ a ≤ 59) ∨ a = 65 ∨ (KB ≤ a ∧ a < KB + L)

theorem keep_congr {co co' : ℕ → ℤ} (h : ∀ z, z < I.n → co z = co' z) (u i : ℕ) (hu : u < I.n) :
    keep I co u i ↔ keep I co' u i := by
  unfold keep; rw [h u hu]
  split_ifs
  · exact Iff.rfl
  · constructor
    · intro H z hz hadj; rw [← h z hz]; exact H z hz hadj
    · intro H z hz hadj; rw [h z hz]; exact H z hz hadj

def KV (σK : ℕ → ℤ) (v : ℕ) (σ : ℕ → ℤ) : Prop :=
  Fr (SK KB (encList I).length) σK σ ∧ σ 48 = inB + offN I v ∧
    ∀ u, u < v → ∀ i, i < szN I u → σ (KB + offN I u + 1 + i) = bit (keep I (coOf COB σK) u i)

noncomputable def CKB (n k : ℕ) : ℕ := 3 + (CKEU n k + 6)

theorem kbody_ht (σK : ℕ → ℤ) (hS : PhS I inB COB KB W σK) (hmax : ∀ u, u < I.n → szN I u ≤ k)
    (v : ℕ) (hv : v < I.n) :
    SHT W KBODY (fun σ => KV I inB COB KB σK v σ ∧ σ 47 = v)
      (fun σ => KV I inB COB KB σK (v + 1) σ ∧ σ 47 = v) (CKB I.n k) := by
  have hW := hS.hW; have hin := hS.hin; have hic := hS.hic; have hck := hS.hck
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hl1 := xoffN_succ_le_len I v hv
  have hSKP : ∀ a, SK KB (encList I).length a → SP COB KB (encList I).length a := by
    intro a h; unfold SK at h; unfold SP; omega
  have s1 : SHT W (.asg 49 (.rd (.v 48))) (fun σ => KV I inB COB KB σK v σ ∧ σ 47 = v)
      (fun σ => (KV I inB COB KB σK v σ ∧ σ 47 = v) ∧ σ 49 = szN I v) 3 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨⟨hF, h48, hfl⟩, h47⟩
    have hP := hS.of_fr (hF.mono hSKP)
    simp only [Ex.ok, Ex.eval, h48]
    have e1 : ((inB : ℤ) + (offN I v : ℤ)).toNat = inB + offN I v := by omega
    rw [e1, hP.hx _ (by omega), encList_size I v hv]
    refine ⟨by norm_num, ⟨by norm_num, by omega⟩, ⟨⟨hF.upd _ _ (by unfold SK; omega), ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h48
    · intro u hu i hi; rw [Function.update_of_ne (by omega)]; exact hfl u hu i hi
    · rw [Function.update_of_ne (by norm_num)]; exact h47
    · rw [Function.update_self]
  have s2 : SHT W KEU (fun σ => (KV I inB COB KB σK v σ ∧ σ 47 = v) ∧ σ 49 = szN I v)
      (fun σ => Fr (SK KB (encList I).length) σK σ ∧ σ 48 = inB + offN I v ∧ σ 47 = v ∧ σ 49 = szN I v ∧
        ∀ u, u < v + 1 → ∀ i, i < szN I u → σ (KB + offN I u + 1 + i) = bit (keep I (coOf COB σK) u i))
      (CKEU I.n (szN I v)) := by
    apply L31.SHT.of_forall'
    rintro σ0 ⟨⟨⟨hF, h48, hfl⟩, h47⟩, h49⟩
    have hP := hS.of_fr (hF.mono hSKP)
    have hKP : KPre I inB COB KB W v σ0 := ⟨hP.h17, hP.h40, h47, h48, h49, hP.h63, hP.h64, hP.hx, hv,
      hP.hin, hP.hic, hP.hck, hP.hW⟩
    refine (keu_ht hKP).mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hKF, h65, h55, hflv⟩
    have hcoK : ∀ z, z < I.n → coOf COB σ0 z = coOf COB σK z := fun z hz => by
      show σ0 (COB + z) = σK (COB + z)
      exact hF _ (by unfold SK; omega)
    obtain ⟨c17, c40, c47, c48, c49, c63, c64⟩ := KFr_const hKP hKF
    refine ⟨fun a ha => ?_, c48, c47, c49, fun u hu i hi => ?_⟩
    · rw [← hF a ha]
      apply hKF a
      · intro h; apply ha; unfold SK; omega
      · by_contra hh; push Not at hh; apply ha; unfold SK; omega
    · by_cases e : u = v
      · subst e; rw [hflv i hi]; congr 1; exact propext (keep_congr I hcoK u i hv)
      · have hu' : u < v := by omega
        have hl2 := xoffN_succ_le_len I u (by omega)
        have ho : offN I u + 1 + szN I u ≤ offN I v := by
          rw [← offN_succ]; unfold offN
          have := Finset.sum_le_sum_of_subset (f := fun w => 1 + szN I w)
            (Finset.range_subset_range.mpr (show u + 1 ≤ v by omega))
          omega
        rw [hKF _ (by omega) (by omega)]; exact hfl u hu' i hi
  have s3 : SHT W (.asg 48 (.add (.add (.v 48) (.c 1)) (.v 49)))
      (fun σ => Fr (SK KB (encList I).length) σK σ ∧ σ 48 = inB + offN I v ∧ σ 47 = v ∧ σ 49 = szN I v ∧
        ∀ u, u < v + 1 → ∀ i, i < szN I u → σ (KB + offN I u + 1 + i) = bit (keep I (coOf COB σK) u i))
      (fun σ => KV I inB COB KB σK (v + 1) σ ∧ σ 47 = v) 6 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, h48, h47, h49, hfl⟩
    simp only [Ex.ok, Ex.eval, h48, h49]
    refine ⟨by norm_num, by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega) | simp [hW0]),
      ⟨hF.upd _ _ (by unfold SK; omega), ?_, fun u hu i hi => by rw [Function.update_of_ne (by omega)]; exact hfl u hu i hi⟩,
      by rw [Function.update_of_ne (by norm_num)]; exact h47⟩
    rw [Function.update_self, offN_succ]; push_cast; ring
  refine (SHT.seq s1 (SHT.seq s2 s3)).cost_le ?_
  have hc : CKEU I.n (szN I v) ≤ CKEU I.n k := by
    unfold CKEU; have := xforCost_mono_N (S := 1) (T := CKEI I.n) (hmax v hv); omega
  simp only [CKB]; omega

theorem kph_ht (σK : ℕ → ℤ) (hS : PhS I inB COB KB W σK) (hmax : ∀ u, u < I.n → szN I u ≤ k) :
    SHT W KPH (· = σK)
      (fun σ => KV I inB COB KB σK I.n σ ∧ σ 47 = I.n) (8 + forCost I.n (Ex.size (.v 40)) (CKB I.n k)) := by
  have hW := hS.hW; have hin := hS.hin; have hic := hS.hic; have hck := hS.hck
  have hnW : I.n + 2 < 2 ^ W := by have := xnn_le_len I; have := Nat.le_mul_self I.n; omega
  have hSKP : ∀ a, SK KB (encList I).length a → SP COB KB (encList I).length a := by
    intro a h; unfold SK at h; unfold SP; omega
  refine SHT.seq (R := fun σ => σ = Function.update σK 48 (inB + offN I 0)) (ptr0_ht I inB COB KB W σK hS) ?_
  refine (SHT.forL (W := W) (i := 47) (hi := .v 40) (body := KBODY)
    (P := fun σ => σ = Function.update σK 48 (inB + offN I 0)) I.n
    (fun v σ => KV I inB COB KB σK v σ) (by norm_num) (by simp [Ex.depth]) hnW
    (fun σ h => by
      subst h
      refine ⟨fun a ha => ?_, ?_, fun u hu => absurd hu (by omega)⟩
      · rw [Function.update_of_ne (by unfold SK at ha; omega), Function.update_of_ne (by unfold SK at ha; omega)]
      · rw [Function.update_of_ne (by norm_num), Function.update_self])
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp [Ex.eval, (hS.of_fr (h.1.mono hSKP)).h40]⟩)
    (fun j σ z ⟨hF, h48, hfl⟩ => ⟨hF.upd _ _ (by unfold SK; omega),
      by rw [Function.update_of_ne (by norm_num)]; exact h48,
      fun u hu i hi => by rw [Function.update_of_ne (by omega)]; exact hfl u hu i hi⟩)
    (fun v hv => kbody_ht I inB COB KB W k σK hS hmax v hv)).mono (fun _ h => h) (fun _ h => h) le_rfl

end

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

theorem asg_eq {W : ℕ} (σ0 : ℕ → ℤ) (i : ℕ) (e : Ex) (hd : e.depth ≤ 16) (h16 : 16 ≤ i) (hok : e.ok W σ0) :
    SHT W (.asg i e) (· = σ0) (· = Function.update σ0 i (e.eval σ0)) (e.size + 1) := by
  apply SHT.asg hd; rintro σ rfl; exact ⟨h16, hok, rfl⟩

def PRE : St := .seq (.asg 53 (.v 43)) (.seq (.asg 43 (.add (.v 43) (.v 42))) (.seq (.asg 81 (.v 17))
  (.seq (.asg 82 (.add (.v 17) (.v 63))) (.seq (.asg 83 (.v 53)) (.seq FILTER (.asg 20 (.v 53)))))))

def PX (a : ℕ) : Prop := a = 20 ∨ a = 43 ∨ a = 53 ∨ (81 ≤ a ∧ a ≤ 92)

def CPRE (n L : ℕ) : ℕ := 2 + (4 + (2 + (4 + (2 + (CFILTER n L + 2)))))

theorem pre_ht {I : ListInstance} {inB COB KB W : ℕ} (σ0 : ℕ → ℤ) (hS : PhS I inB COB KB W σ0)
    (NB ST : ℕ) (h42 : σ0 42 = ST) (h43 : σ0 43 = NB) (hz : ∀ a, NB ≤ a → σ0 a = 0)
    (hKN : KB + (encList I).length ≤ NB) (hroom : NB + ST + 2 * (encList I).length + 200 < 2 ^ W) :
    SHT W PRE (· = σ0)
      (fun σ => (∀ a, a < NB → ¬ PX a → σ a = σ0 a) ∧ σ 43 = NB + ST ∧ σ 53 = NB ∧
        BuildPost (yOf I KB σ0) NB σ)
      (CPRE I.n (encList I).length) := by
  have hW := hS.hW; have hin := hS.hin; have hic := hS.hic; have hck := hS.hck
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hWz : ((NB + ST + 2 * (encList I).length + 200 : ℕ) : ℤ) < (2 : ℤ) ^ W := by exact_mod_cast hroom
  push_cast at hWz
  set σ1 := Function.update σ0 53 (NB : ℤ) with hσ1
  set σ2 := Function.update σ1 43 ((NB : ℤ) + ST) with hσ2
  set σ3 := Function.update σ2 81 (inB : ℤ) with hσ3
  set σ4 := Function.update σ3 82 (KB : ℤ) with hσ4
  set σ5 := Function.update σ4 83 (NB : ℤ) with hσ5
  have e1 : SHT W (.asg 53 (.v 43)) (· = σ0) (· = σ1) 2 := by
    have := asg_eq (W := W) σ0 53 (.v 43) (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok])
    simpa [Ex.eval, Ex.size, h43] using this
  have e2 : SHT W (.asg 43 (.add (.v 43) (.v 42))) (· = σ1) (· = σ2) 4 := by
    have := asg_eq (W := W) σ1 43 (.add (.v 43) (.v 42)) (by simp [Ex.depth]) (by norm_num) (by
      simp only [Ex.ok, Ex.eval, hσ1, Function.update_of_ne (show (43 : ℕ) ≠ 53 by norm_num),
        Function.update_of_ne (show (42 : ℕ) ≠ 53 by norm_num), h43, h42]
      refine ⟨by norm_num, by norm_num, by omega⟩)
    simpa [Ex.eval, Ex.size, hσ1, h43, h42] using this
  have e3 : SHT W (.asg 81 (.v 17)) (· = σ2) (· = σ3) 2 := by
    have := asg_eq (W := W) σ2 81 (.v 17) (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok])
    simpa [Ex.eval, Ex.size, hσ2, hσ1, hS.h17] using this
  have e4 : SHT W (.asg 82 (.add (.v 17) (.v 63))) (· = σ3) (· = σ4) 4 := by
    have := asg_eq (W := W) σ3 82 (.add (.v 17) (.v 63)) (by simp [Ex.depth]) (by norm_num) (by
      simp only [Ex.ok, Ex.eval, hσ3, hσ2, hσ1, Function.update_of_ne (show (17 : ℕ) ≠ 81 by norm_num),
        Function.update_of_ne (show (17 : ℕ) ≠ 43 by norm_num), Function.update_of_ne (show (17 : ℕ) ≠ 53 by norm_num),
        Function.update_of_ne (show (63 : ℕ) ≠ 81 by norm_num), Function.update_of_ne (show (63 : ℕ) ≠ 43 by norm_num),
        Function.update_of_ne (show (63 : ℕ) ≠ 53 by norm_num), hS.h17, hS.h63]
      refine ⟨by norm_num, by norm_num, by omega⟩)
    simp only [Ex.eval, Ex.size, hσ3, hσ2, hσ1, Function.update_of_ne (show (17 : ℕ) ≠ 81 by norm_num),
        Function.update_of_ne (show (17 : ℕ) ≠ 43 by norm_num), Function.update_of_ne (show (17 : ℕ) ≠ 53 by norm_num),
        Function.update_of_ne (show (63 : ℕ) ≠ 81 by norm_num), Function.update_of_ne (show (63 : ℕ) ≠ 43 by norm_num),
        Function.update_of_ne (show (63 : ℕ) ≠ 53 by norm_num), hS.h17, hS.h63] at this
    refine this.mono (fun _ h => h) (fun σ h => by rw [h, hσ4]; congr 1; ring) le_rfl
  have e5 : SHT W (.asg 83 (.v 53)) (· = σ4) (· = σ5) 2 := by
    have := asg_eq (W := W) σ4 83 (.v 53) (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok])
    simpa [Ex.eval, Ex.size, hσ4, hσ3, hσ2, hσ1] using this
  have hagree : ∀ a, 84 ≤ a → σ5 a = σ0 a := by
    intro a ha
    simp only [hσ5, hσ4, hσ3, hσ2, hσ1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hFP : FPre I inB KB NB W σ5 := by
    refine ⟨by simp [hσ5, hσ4, hσ3], by simp [hσ5, hσ4], by simp [hσ5], fun j hj => ?_, hin, by omega,
      by omega, hKN, fun a ha => by rw [hagree a (by omega)]; exact hz a ha, by omega⟩
    rw [hagree _ (by omega)]; exact hS.hx j hj
  have hy : yOf I KB σ5 = yOf I KB σ0 := by
    unfold yOf; congr 3; funext p; unfold flOf; exact hagree _ (by omega)
  have e6 := filter_ht hFP
  rw [hy] at e6
  have e7 : SHT W (.asg 20 (.v 53))
      (fun σ => FF NB σ5 σ ∧ σ NB = (yOf I KB σ0).length ∧
        ∀ j, σ (NB + 1 + j) = if j < (yOf I KB σ0).length then (yOf I KB σ0).getD j 0 else 0)
      (fun σ => (∀ a, a < NB → ¬ PX a → σ a = σ0 a) ∧ σ 43 = NB + ST ∧ σ 53 = NB ∧
        BuildPost (yOf I KB σ0) NB σ) 2 := by
    apply SHT.asg (by simp [Ex.depth])
    rintro σ ⟨hF, hl, hw⟩
    have h53 : σ 53 = NB := by rw [hF 53 (by omega) (by omega)]; simp [hσ5, hσ4, hσ3, hσ2, hσ1]
    have h43' : σ 43 = NB + ST := by rw [hF 43 (by omega) (by omega)]; simp [hσ5, hσ4, hσ3, hσ2]
    refine ⟨by norm_num, by simp [Ex.ok], ⟨fun a ha hpx => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      simp only [Ex.eval, h53]
    · unfold PX at hpx
      rw [Function.update_of_ne (by omega), hF a ha (by omega)]
      simp only [hσ5, hσ4, hσ3, hσ2, hσ1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by norm_num)]; exact h43'
    · rw [Function.update_of_ne (by norm_num)]; exact h53
    · rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact hl
    · intro j hj; rw [Function.update_of_ne (by omega), hw j, if_pos hj]
    · intro j hj
      rw [Function.update_of_ne (by omega), show NB + j = NB + 1 + (j - 1) by omega, hw, if_neg (by omega)]
  refine (SHT.seq e1 (SHT.seq e2 (SHT.seq e3 (SHT.seq e4 (SHT.seq e5 (SHT.seq e6 e7)))))).cost_le ?_
  simp only [CPRE]; omega

def COPYB : St := .wr (.add (.add (.v 18) (.c 1)) (.v 60)) (.rd (.add (.add (.v 53) (.c 1)) (.v 60)))
def COPY : St := St.forL 60 (.v 40) COPYB
def POST : St := .seq (.asg 101 (.v 17)) (.seq (.asg 102 (.v 53)) (.seq VERIFY
  (St.ifEq (.v 100) (.c 1) (.seq COPY (.asg 44 (.c 1))) .skip)))

def OutOK' (I : ListInstance) (OB : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ c : ℕ → ℕ, (∀ u, u < I.n → σ (OB + 1 + u) = c u ∧ c u ∈ LN I u) ∧
    ∀ i, i < I.n → ∀ j, j < I.n → adjN I i j → c i ≠ c j

def QX (OB n : ℕ) (a : ℕ) : Prop := a = 44 ∨ a = 60 ∨ (100 ≤ a ∧ a ≤ 109) ∨ (OB < a ∧ a ≤ OB + n)

def CPOST (n L : ℕ) : ℕ := 2 + (2 + (CVER n L + (1 + 1 + ((1 + 1 + ((forCost n 1 12 + 2) + 0 + 2)) + 0 + 2))))

theorem post_ht (I : ListInstance) (inB OB base W : ℕ) (σ0 : ℕ → ℤ) (h17 : σ0 17 = inB)
    (hx : ∀ j, j < (encList I).length → σ0 (inB + j) = (encList I).getD j 0)
    (h18 : σ0 18 = OB) (h40 : σ0 40 = I.n) (h53 : σ0 53 = base)
    (hin : 110 ≤ inB) (hiO : inB + (encList I).length ≤ OB) (hOb : OB + I.n + 1 ≤ base)
    (hW : inB + (encList I).length + base + (σ0 base).toNat + 100 < 2 ^ W) :
    SHT W POST (· = σ0)
      (fun σ => (∀ a, ¬ QX OB I.n a → σ a = σ0 a) ∧
        (IsColoringOutput I (readBlock σ0 base (σ0 base).toNat) → 0 ≤ σ0 base →
          σ 44 = 1 ∧ OutOK' I OB σ) ∧ (σ 44 = σ0 44 ∨ (σ 44 = 1 ∧ OutOK' I OB σ)))
      (CPOST I.n (encList I).length) := by
  set y := readBlock σ0 base (σ0 base).toNat with hy
  have hyl : y.length = (σ0 base).toNat := by simp [hy, readBlock]
  have hW0 : W ≠ 0 := by rintro rfl; norm_num at hW
  have hnL : I.n ≤ (encList I).length := by have := xnn_le_len I; have := Nat.le_mul_self I.n; omega
  set σ1 := Function.update σ0 101 (inB : ℤ) with hσ1
  set σ2 := Function.update σ1 102 (base : ℤ) with hσ2
  have e1 : SHT W (.asg 101 (.v 17)) (· = σ0) (· = σ1) 2 := by
    have := asg_eq (W := W) σ0 101 (.v 17) (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok])
    simpa [Ex.eval, Ex.size, h17] using this
  have e2 : SHT W (.asg 102 (.v 53)) (· = σ1) (· = σ2) 2 := by
    have := asg_eq (W := W) σ1 102 (.v 53) (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok])
    simpa [Ex.eval, Ex.size, hσ1, h53] using this
  have hag : ∀ a, a ≠ 101 → a ≠ 102 → σ2 a = σ0 a := by
    intro a h1 h2; simp only [hσ2, hσ1]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have hVP : VPre I y inB base W σ2 := by
    refine ⟨by simp [hσ2, hσ1], by simp [hσ2], fun j hj => ?_, ?_, fun j hj => ?_, hin, by omega, ?_⟩
    · rw [hag _ (by omega) (by omega)]; exact hx j hj
    · rw [hag _ (by omega) (by omega)]; exact hyl
    · rw [hag _ (by omega) (by omega)]
      have : y.getD j 0 = σ0 (base + 1 + j) := by rw [List.getD_eq_getElem _ _ hj]; simp [hy, readBlock]
      rw [this]
    · omega
  have e3 := verify_ht hVP

  have hcopy : ∀ σv : ℕ → ℤ, VF σ2 σv → VOK I y → SHT W (.seq COPY (.asg 44 (.c 1))) (· = σv)
      (fun σ => (∀ a, ¬ QX OB I.n a → σ a = σ0 a) ∧ σ 44 = 1 ∧ OutOK' I OB σ) (forCost I.n 1 12 + 2) := by
    intro σv hvf hok
    have hylen : y.length = I.n := hok.1
    have hv : ∀ a, a ≠ 100 → (a < 103 ∨ 109 < a) → a ≠ 101 → a ≠ 102 → σv a = σ0 a := fun a h1 h2 h3 h4 =>
      (hvf a h1 h2).trans (hag a h3 h4)
    let CI : ℕ → (ℕ → ℤ) → Prop := fun j σ => (∀ a, a ≠ 60 → ¬ (OB < a ∧ a ≤ OB + I.n) → σ a = σv a) ∧
      ∀ u, u < j → σ (OB + 1 + u) = y.getD u 0
    have hnW : I.n + 2 < 2 ^ W := by omega
    have c1 := SHT.forL (W := W) (i := 60) (hi := .v 40) (body := COPYB) (P := (· = σv)) I.n CI
      (by norm_num) (by simp [Ex.depth]) hnW
      (fun σ h => by subst h; exact ⟨fun a h1 _ => Function.update_of_ne h1 _ _, fun u hu => absurd hu (by omega)⟩)
      (fun j σ _ h => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [h.1 40 (by norm_num) (by omega),
        hv 40 (by norm_num) (by omega) (by norm_num) (by norm_num), h40]⟩)
      (fun j σ z ⟨h1, h2⟩ => ⟨fun a ha ha' => by rw [Function.update_of_ne ha]; exact h1 a ha ha',
        fun u hu => by rw [Function.update_of_ne (by omega)]; exact h2 u hu⟩)
      (fun j hj => by
        apply SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth])
        rintro σ ⟨⟨h1, h2⟩, h60⟩
        have c18 : σ 18 = OB := by rw [h1 18 (by norm_num) (by omega), hv 18 (by norm_num) (by omega)
          (by norm_num) (by norm_num), h18]
        have c53 : σ 53 = base := by rw [h1 53 (by norm_num) (by omega), hv 53 (by norm_num) (by omega)
          (by norm_num) (by norm_num), h53]
        have cy : σ (base + 1 + j) = y.getD j 0 := by
          rw [h1 _ (by omega) (by omega), hv _ (by omega) (by omega) (by omega) (by omega)]
          have : y.getD j 0 = σ0 (base + 1 + j) := by
            rw [List.getD_eq_getElem _ _ (by omega)]; simp [hy, readBlock]
          rw [this]
        simp only [Ex.ok, Ex.eval, c18, c53, h60]
        have ea : ((OB : ℤ) + 1 + (j : ℤ)).toNat = OB + 1 + j := by omega
        have eb : ((base : ℤ) + 1 + (j : ℤ)).toNat = base + 1 + j := by omega
        rw [ea, eb, cy]
        refine ⟨by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega) | simp [hW0]),
          by and_intros <;> (first | (norm_num; done) | omega | (norm_num; omega) | (simp; omega) | simp [hW0]),
          by omega, ⟨fun a ha ha' => ?_, fun u hu => ?_⟩, ?_⟩
        · rw [Function.update_of_ne (by omega)]; exact h1 a ha ha'
        · by_cases e : u = j
          · subst e; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact h2 u (by omega)
        · rw [Function.update_of_ne (by omega)]; exact h60)
    have c2 : SHT W (.asg 44 (.c 1)) (fun σ => CI I.n σ ∧ σ 60 = I.n)
        (fun σ => (∀ a, ¬ QX OB I.n a → σ a = σ0 a) ∧ σ 44 = 1 ∧ OutOK' I OB σ) 2 := by
      apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨h1, h2⟩, -⟩
      refine ⟨by norm_num, by simp [Ex.ok]; omega, fun a ha => ?_, by simp [Ex.eval], ?_⟩
      · unfold QX at ha
        rw [Function.update_of_ne (by omega), h1 a (by omega) (by omega),
          hv a (by omega) (by omega) (by omega) (by omega)]
      · obtain ⟨_, hmem, hedge⟩ := hok
        refine ⟨fun u => (y.getD u 0).toNat, fun u hu => ?_, fun i hi j hj hadj => ?_⟩
        · obtain ⟨c, hc, hce⟩ := hmem u hu
          have hyu : y.getD u 0 = colN I u c := hce.symm
          refine ⟨by rw [Function.update_of_ne (by omega), h2 u hu]; simp only [hyu, Int.toNat_natCast], ?_⟩
          simp only [hyu, Int.toNat_natCast]; exact L31.colN_mem I u c hc
        · obtain ⟨c1, hc1, e1⟩ := hmem i hi
          obtain ⟨c2, hc2, e2⟩ := hmem j hj
          have hyi : y.getD i 0 = colN I i c1 := e1.symm
          have hyj : y.getD j 0 = colN I j c2 := e2.symm
          have := hedge i hi j hj hadj
          simp only [hyi, hyj, Int.toNat_natCast] at this ⊢
          intro h; exact this (by rw [h])
    exact (SHT.seq c1 c2).cost_le (by simp [Ex.size])
  have e4 : SHT W (St.ifEq (.v 100) (.c 1) (.seq COPY (.asg 44 (.c 1))) .skip)
      (fun σ => VF σ2 σ ∧ σ 100 = bit (VOK I y ∧ σ2 base = y.length))
      (fun σ => (∀ a, ¬ QX OB I.n a → σ a = σ0 a) ∧
        (IsColoringOutput I y → 0 ≤ σ0 base → σ 44 = 1 ∧ OutOK' I OB σ) ∧
        (σ 44 = σ0 44 ∨ (σ 44 = 1 ∧ OutOK' I OB σ)))
      (Ex.size (.v 100) + Ex.size (.c 1) + ((Ex.size (.c 1) + Ex.size (.v 100) +
        ((forCost I.n 1 12 + 2) + 0 + 2)) + 0 + 2)) := by
    refine SHT.ifEq (W := W) (a := .v 100) (b := .c 1) (s1 := .seq COPY (.asg 44 (.c 1))) (s2 := .skip)
      (T1 := forCost I.n 1 12 + 2) (T2 := 0)
      (P := fun σ => VF σ2 σ ∧ σ 100 = bit (VOK I y ∧ σ2 base = y.length)) (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok, hW0]⟩) ?_ ?_
    · apply L31.SHT.of_forall'
      rintro σv ⟨⟨hvf, h100⟩, heq⟩
      simp only [Ex.eval, h100] at heq
      have hok : VOK I y ∧ σ2 base = y.length := by
        by_contra hc; unfold bit at heq; rw [if_neg hc] at heq; norm_num at heq
      refine (hcopy σv hvf hok.1).mono (fun _ h => h) ?_ le_rfl
      rintro σ ⟨hfr, h44, hO⟩
      exact ⟨hfr, fun _ _ => ⟨h44, hO⟩, Or.inr ⟨h44, hO⟩⟩
    · apply (SHT.skip _).mono (fun _ h => h) _ le_rfl
      rintro σ ⟨⟨hvf, h100⟩, hne⟩
      have hv : ∀ a, a ≠ 100 → (a < 103 ∨ 109 < a) → a ≠ 101 → a ≠ 102 → σ a = σ0 a := fun a h1 h2 h3 h4 =>
        (hvf a h1 h2).trans (hag a h3 h4)
      refine ⟨fun a ha => ?_, fun hc h0 => ?_, Or.inl (hv 44 (by norm_num) (by omega) (by norm_num) (by norm_num))⟩
      · unfold QX at ha; exact hv a (by omega) (by omega) (by omega) (by omega)
      · exfalso; apply hne
        simp only [Ex.eval, h100]
        have hb : σ2 base = y.length := by rw [hag base (by omega) (by omega), hyl]; omega
        unfold bit; rw [if_pos ⟨(VOK_iff I y).mpr hc, hb⟩]
  refine (SHT.seq e1 (SHT.seq e2 (SHT.seq e3 e4))).cost_le ?_
  simp only [CPOST, Ex.size]; omega

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

section
variable (I : ListInstance) (k : ℕ)

theorem gv_wit (w : Fin I.n → ℕ) (hw : IsListColoring I w) (hmax : ∀ u, u < I.n → szN I u ≤ k)
    (v : ℕ) (hv : v < I.n) :
    ∃ i0, i0 < 2 ^ k ∧ gv I v i0 = (wN I w v : ℤ) ∧ ∀ i, i < 2 ^ k → i ≠ i0 → gv I v i ≠ (wN I w v : ℤ) := by
  have hmem : wN I w v ∈ LN I v := by
    unfold wN LN; rw [dif_pos hv, dif_pos hv]; exact hw.1 _
  obtain ⟨i0, hi0, hc⟩ := L31.colN_surj I v _ hmem
  have hk : szN I v < 2 ^ k := lt_of_le_of_lt (hmax v hv) Nat.lt_two_pow_self
  refine ⟨i0, by omega, by unfold gv; rw [if_pos hi0, hc], fun i hi hne => ?_⟩
  unfold gv
  split_ifs with h
  · intro e; apply hne; rw [← hc] at e; exact colN_inj I v i i0 h hi0 (by exact_mod_cast e)
  · intro e; omega

theorem hAz_const (A : ℝ) (φ : ℕ → (ℕ → ℤ) → ℝ) (hφ : ∀ v co, φ v co = A) (v : ℕ) (co : ℕ → ℤ) :
    hAz I k φ v co = A := by
  unfold hAz; simp only [hφ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; field_simp

variable (Δ₁ : ℕ) (w : Fin I.n → ℕ) (m t : ℕ) (θ A Bc : ℝ)

noncomputable def φZ (v : ℕ) (co : ℕ → ℤ) : ℝ :=
  Φz (wN I w) I.n m k θ (GG I k Δ₁ w) (TG I k Δ₁ w) (badCount k Δ₁ I w) A Bc co v

def ZOK : Prop := Bc = 0 ∨ (IsListColoring I w ∧ θ = 1 / 2 ^ t)

theorem zstep_inst (hmax : ∀ u, u < I.n → szN I u ≤ k) (hz : ZOK I w t θ Bc) (v : ℕ) (hv : v < I.n)
    (co : ℕ → ℤ) :
    φZ I k Δ₁ w m θ A Bc v co ≤ (1 / 2 ^ t) * hAz I k (φZ I k Δ₁ w m θ A Bc) v co +
      (1 - 1 / 2 ^ t) * φZ I k Δ₁ w m θ A Bc (v + 1) (Function.update co v (-2)) := by
  rcases hz with h0 | ⟨hw, hθ⟩
  · have hc : ∀ v co, φZ I k Δ₁ w m θ A Bc v co = A := by
      intro v co; unfold φZ Φz; rw [h0]; ring
    rw [hAz_const I k A _ hc, hc, hc]; ring_nf; rfl
  · obtain ⟨i0, hi0, h0, hne⟩ := gv_wit I k w hw hmax v hv
    have := zstep (wN I w) I.n m k θ (GG I k Δ₁ w) (TG I k Δ₁ w) (badCount k Δ₁ I w) A Bc t hθ co v hv
      (gv I v) (fun i => by unfold gv; split_ifs <;> simp) i0 hi0 h0 hne
    unfold hAz φZ
    rw [← this]

noncomputable def φW (Bw : ℝ) (v : ℕ) (co : ℕ → ℤ) : ℝ := ΦW (wN I w) I k A Bw co v

theorem Corr_local {co co' : ℕ → ℤ} {n : ℕ} (w' : ℕ → ℕ) (h : ∀ u, u < n → co u = co' u) :
    Corr w' co n ↔ Corr w' co' n := by
  unfold Corr
  constructor
  · intro H u hu hc; rw [← h u hu] at hc ⊢; exact H u hu hc
  · intro H u hu hc; rw [h u hu] at hc ⊢; exact H u hu hc

theorem Wc_local {co co' : ℕ → ℤ} (h : ∀ u, u < I.n → co u = co' u) (v : ℕ) :
    Wc I k co v = Wc I k co' v := by
  unfold Wc; congr 1; apply Finset.filter_congr
  intro u hu
  simp only [Finset.mem_Ico] at hu
  unfold InW Short
  rw [h u hu.2]
  constructor
  · rintro ⟨a, b, c⟩; refine ⟨a, b, fun ⟨z, hz, hadj, h0, hm⟩ => c ⟨z, hz, hadj, ?_, ?_⟩⟩
    · rw [h z hz]; exact h0
    · rw [h z hz]; exact hm
  · rintro ⟨a, b, c⟩; refine ⟨a, b, fun ⟨z, hz, hadj, h0, hm⟩ => c ⟨z, hz, hadj, ?_, ?_⟩⟩
    · rw [← h z hz]; exact h0
    · rw [← h z hz]; exact hm

theorem φW_local (Bw : ℝ) (v : ℕ) (co co' : ℕ → ℤ) (h : ∀ u, u < I.n → co u = co' u) :
    φW I k w A Bw v co = φW I k w A Bw v co' := by
  unfold φW ΦW; rw [Wc_local I k h, Corr_local (wN I w) h]

theorem wskip_inst (Bw : ℝ) (hmax : ∀ u, u < I.n → szN I u ≤ k) (v : ℕ) (hv : v < I.n) (co : ℕ → ℤ)
    (hca : ∀ u, u < I.n → -2 ≤ co u) (h : ¬ (co v = -2 ∧ cntP I co v (szN I v) = k)) :
    φW I k w A Bw v co ≤ φW I k w A Bw (v + 1) co := by
  unfold φW
  rw [wstep_skip (wN I w) I k A Bw co v hv ?_]
  intro hin
  apply h
  exact ⟨hin.1, (inW_iff I k co v (hmax v hv) hin.1).mp hin⟩

def WOK (Bw : ℝ) : Prop := Bw = 0 ∨ (IsListColoring I w ∧ 0 ≤ Bw)

theorem wguess_inst (Bw : ℝ) (hwok : WOK I w Bw) (hmax : ∀ u, u < I.n → szN I u ≤ k) (v : ℕ) (hv : v < I.n)
    (co : ℕ → ℤ) (hcv : co v = -2) (hc : cntP I co v (szN I v) = k) :
    φW I k w A Bw v co ≤ hAz I k (φW I k w A Bw) v co := by
  rcases hwok with h0 | ⟨hw, hB⟩
  · have hcst : ∀ v co, φW I k w A Bw v co = A := by intro v co; unfold φW ΦW; rw [h0]; ring
    rw [hAz_const I k A _ hcst, hcst]
  · obtain ⟨i0, hi0, h0, hne⟩ := gv_wit I k w hw hmax v hv
    have hin : InW I k co v := (inW_iff I k co v (hmax v hv) hcv).mpr hc
    exact wstep (wN I w) I k A Bw hB co v hv hin (gv I v) (fun i => by unfold gv; split_ifs <;> simp) i0 hi0 h0 hne

theorem w_end (Bw : ℝ) (co : ℕ → ℤ) :
    φW I k w A Bw I.n co = A + Bw * (if Corr (wN I w) co I.n then 1 else 0) := by
  unfold φW ΦW
  have : Wc I k co I.n = 0 := by unfold Wc; simp
  rw [this]; simp

theorem zw_bridge (hm : 1 ≤ m) (hBc : 0 ≤ Bc) (hzw : Bc = 0 ∨ IsListColoring I w) (co : ℕ → ℤ) :
    φZ I k Δ₁ w m θ A Bc I.n co ≤ φW I k w A (Bc * 2 ^ (k * m)) 0 co := by
  rcases hzw with h0 | _
  · unfold φZ φW Φz ΦW; rw [h0]; simp
  · unfold φZ φW
    refine le_trans (zend (wN I w) I.n m k θ (GG I k Δ₁ w) (TG I k Δ₁ w) (badCount k Δ₁ I w) A Bc co
      (fun u _ z hz => TG_lt I k Δ₁ w u z hz) hm hBc (Wc I k co 0) (fun hC => ?_)) (le_of_eq ?_)
    · have := wc_bridge I k Δ₁ w co hC; omega
    · unfold ΦW; ring

end

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

def TRIAL (t k : ℕ) (P : Program) : PS :=
  .seq (ZPH t k) (.seq (WPH k) (.seq (.st KPH) (.seq (.st PRE) (.seq (.call P) (.st POST)))))

def OracleF (I : ListInstance) (P : Program) (q : Polynomial ℕ) (E Bi k : ℕ) (e : ℝ) : Prop :=
  ∀ K : ℕ → ℕ → Prop, MaxListLE (k - 1) (fInst I K) →
    ∃ By, By ≤ Bi ∧ AllRunsBounded P q (encList (fInst I K)) By ∧
      ((∃ y, IsColoringOutput (fInst I K) y) → 1 - e ≤ coinFrac P (encList (fInst I K)) By
        (IsColoringOutput (fInst I K))) ∧
      q.eval (bitSize (encList (fInst I K))) ≤ E

structure TH (I : ListInstance) (P : Program) (q : Polynomial ℕ) (E W inB OB COB KB NB1 ST N Bi t k : ℕ) : Prop where
  hin : 112 ≤ inB
  hiO : inB + (encList I).length ≤ OB
  hOC : OB + (encList I).length + 2 ≤ COB
  hCK : KB = COB + (encList I).length
  hKN : NB1 = KB + (encList I).length
  hST : 2 ^ E + (encList I).length + CPof P + 1 ≤ ST
  hroom : 4 * (2 ^ E + NB1 + (N + 1) * ST + CPof P) + 4 * (encList I).length + 2 ^ E + 400 < 2 ^ W
  ht : 2 ^ (t + 1) + 2 < 2 ^ W
  hk : 2 ^ (k + 1) + 2 < 2 ^ W
  hn : 1 ≤ I.n
  hk2 : 2 ≤ k
  hmax : ∀ u, u < I.n → szN I u ≤ k

def ML (I : ListInstance) (W inB OB COB KB NB1 ST N : ℕ) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  PhS I inB COB KB W σ ∧ σ 18 = OB ∧ σ 41 = N ∧ σ 42 = ST ∧ σ 43 = NB1 + j * ST ∧
    (∀ a, NB1 + j * ST ≤ a → σ a = 0) ∧ (σ 44 = 0 ∨ (σ 44 = 1 ∧ OutOK' I OB σ))

theorem coinFrac_mono (P : Program) (x : List ℤ) (B : ℕ) (G1 G2 : List ℤ → Prop)
    (h : ∀ o, G1 o → G2 o) : coinFrac P x B G1 ≤ coinFrac P x B G2 := by
  unfold coinFrac
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun c hc => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact h _ hc)

theorem reg_bound (P : Program) (q : Polynomial ℕ) (c : ℕ → Bool) (y : List ℤ) (B : ℕ)
    (hR : RunBounded P noOracle c y B q 0) (t j : ℕ) :
    ((run P noOracle c y t).reg j).natAbs < 2 ^ q.eval (bitSize y) := by
  have h1 := hR.2 t j
  rw [run_ansBits] at h1
  simp only [Nat.add_zero] at h1
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) h1)

theorem isCol_len (I : ListInstance) (y : List ℤ) (h : IsColoringOutput I y) : y.length = I.n := by
  obtain ⟨c, -, rfl⟩ := h; simp [encColoring]

noncomputable def CTR (n L : ℕ) (P : Program) (Bi t k : ℕ) : ℕ :=
  (8 + forCost n (Ex.size (.v 40)) (CZB t k)) + ((8 + forCost n (Ex.size (.v 40)) (CWB n k)) +
    ((8 + forCost n (Ex.size (.v 40)) (CKB n k)) + (CPRE n L + ((3 + (3 * P.length + 40) * (Bi + 1)) + CPOST n L))))

def CSet (inB L : ℕ) (a : ℕ) : Prop :=
  a = 17 ∨ a = 18 ∨ a = 40 ∨ a = 41 ∨ a = 42 ∨ a = 45 ∨ a = 63 ∨ a = 64 ∨ (inB ≤ a ∧ a < inB + L)

theorem PhS.of_keep {I : ListInstance} {inB COB KB W : ℕ} {σT σ : ℕ → ℤ} (h : PhS I inB COB KB W σT)
    (hk : ∀ a, CSet inB (encList I).length a → σ a = σT a) : PhS I inB COB KB W σ := by
  refine ⟨?_, ?_, ?_, ?_, fun j hj => ?_, h.hin, h.hic, h.hck, h.hW⟩
  · rw [hk 17 (by unfold CSet; omega)]; exact h.h17
  · rw [hk 40 (by unfold CSet; omega)]; exact h.h40
  · rw [hk 63 (by unfold CSet; omega)]; exact h.h63
  · rw [hk 64 (by unfold CSet; omega)]; exact h.h64
  · rw [hk (inB + j) (by unfold CSet; omega)]; exact h.hx j hj

theorem readBlock_shift (σ' r : ℕ → ℤ) (NB : ℕ) (h : ∀ j, σ' (NB + j) = r j) :
    readBlock σ' NB (σ' NB).toNat = readBlock r 0 (r 0).toNat := by
  have h0 := h 0; rw [Nat.add_zero] at h0; rw [h0]
  simp only [readBlock]
  apply List.map_congr_left; intro i _
  rw [show NB + 1 + i = NB + (1 + i) by omega, h, Nat.zero_add]

section
variable {I : ListInstance} {P : Program} {q : Polynomial ℕ} {E W inB OB COB KB NB1 ST N Bi t k : ℕ}

set_option maxHeartbeats 2000000 in
theorem trial_psht (hT : TH I P q E W inB OB COB KB NB1 ST N Bi t k) (Δ₁ : ℕ) (w : Fin I.n → ℕ) (m : ℕ)
    (θ A β e : ℝ) (hβ : 0 ≤ β) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hO : OracleF I P q E Bi k e)
    (j : ℕ) (hj : j < N) (hm : 1 ≤ m)
    (hgood : β = 0 ∨ (IsListColoring I w ∧ θ = 1 / 2 ^ t ∧
      θ * I.n + badCount k Δ₁ I w + ∑ u ∈ GG I k Δ₁ w, (1 - θ) ^ (TG I k Δ₁ w u).card ≤ m / 2)) :
    PSHT W (TRIAL t k P) (fun σ => (ML I W inB OB COB KB NB1 ST N j σ ∧ σ 45 = j) ∧ σ 44 = 0)
      (fun σ => ML I W inB OB COB KB NB1 ST N (j + 1) σ ∧ σ 45 = j)
      (fun σ => A + β * (if σ 44 = 1 then 1 else 0))
      (fun _ => A + β * (1 - e) / 2 ^ (k * m) / 2)
      (I.n * (t + k) + I.n * k + Bi) (CTR I.n (encList I).length P Bi t k) := by
  have hin := hT.hin; have hiO := hT.hiO; have hOC := hT.hOC; have hCK := hT.hCK; have hKN := hT.hKN
  have hST := hT.hST; have hroom := hT.hroom
  set L := (encList I).length with hL
  set NB := NB1 + j * ST with hNB
  set Bw := β * (1 - e) with hBw
  set Bc := Bw / 2 ^ (k * m) with hBc
  have hBw0 : 0 ≤ Bw := mul_nonneg hβ (by linarith)
  have hBc0 : 0 ≤ Bc := div_nonneg hBw0 (by positivity)
  have hBcw : Bc * 2 ^ (k * m) = Bw := by rw [hBc]; field_simp
  have hC16 : 16 ≤ COB := by omega
  have hcw : β = 0 ∨ IsListColoring I w := by rcases hgood with h | h; exact Or.inl h; exact Or.inr h.1
  have hBc_or : Bc = 0 ∨ IsListColoring I w := by
    rcases hcw with h | h
    · left; rw [hBc, hBw, h]; simp
    · exact Or.inr h
  apply L31.PSHT.of_forall
  rintro σT ⟨⟨⟨hS, h18, h41, h42, h43, hz, h44o⟩, h45⟩, h44⟩
  have hW := hS.hW

  let fZ : ℕ → (ℕ → ℤ) → ℝ := fun v σ => φZ I k Δ₁ w m θ A Bc v (coOf COB σ)
  let fW : ℕ → (ℕ → ℤ) → ℝ := fun v σ => φW I k w A Bw v (coOf COB σ)
  let fC : (ℕ → ℤ) → ℝ := fun σ => A + Bw * (if Corr (wN I w) (coOf COB σ) I.n then 1 else 0)
  have iZ : ∀ v, Inv16 (fZ v) := fun v => inv16_co' COB hC16 _
  have iW : ∀ v, Inv16 (fW v) := fun v => inv16_co' COB hC16 _
  have iC : Inv16 fC := inv16_co' COB hC16 (fun co => A + Bw * (if Corr (wN I w) co I.n then 1 else 0))

  have sZ := zph_psht I inB COB KB W σT hS t k hT.ht hT.hk (φZ I k Δ₁ w m θ A Bc)
    (fun v hv co => zstep_inst I k Δ₁ w m t θ A Bc hT.hmax (by
      rcases hgood with h | h
      · left; rw [hBc, hBw, h]; simp
      · exact Or.inr ⟨h.1, h.2.1⟩) v hv co)
  have sZ' : PSHT W (ZPH t k) (· = σT) (fun σ => ZI I inB COB KB σT I.n σ ∧ σ 47 = I.n)
      (fW 0) (fun _ => A + β * (1 - e) / 2 ^ (k * m) / 2) (0 + I.n * (0 + (t + (k + 0))))
      (8 + forCost I.n (Ex.size (.v 40)) (CZB t k)) := by
    refine sZ.mono (fun σ h => by rw [h]; intro a _; rfl) (fun _ h => h) (iZ I.n) (iW 0) (iZ 0)
      (Inv16.const _) (fun σ _ => ?_) (fun σ h => ?_) le_rfl le_rfl
    · have := zw_bridge I k Δ₁ w m θ A Bc hm hBc0 hBc_or (coOf COB σ)
      rw [hBcw] at this; exact this
    · subst h
      show A + Bc / 2 ≤ _
      rcases hgood with h0 | ⟨_, _, hX⟩
      · have : Bc = 0 := by rw [hBc, hBw, h0]; simp
        unfold φZ Φz; rw [this]; simp
      · exact zstart (wN I w) I.n m k θ (GG I k Δ₁ w) (TG I k Δ₁ w) (badCount k Δ₁ I w) A Bc _ hm hBc0 hX

  have sW := wph_psht I inB COB KB W σT k hS hT.hmax hT.hk (φW I k w A Bw) (φW_local I k w A Bw)
    (fun v hv co hca h => wskip_inst I k w A Bw hT.hmax v hv co hca h)
    (fun v hv co hcv hc => wguess_inst I k w A Bw (by
      rcases hcw with h | h
      · left; rw [hBw, h]; simp
      · exact Or.inr ⟨h, hBw0⟩) hT.hmax v hv co hcv hc)
  have sW' : PSHT W (WPH k) (fun σ => ZI I inB COB KB σT I.n σ ∧ σ 47 = I.n)
      (fun σ => WI I inB COB KB σT k I.n σ ∧ σ 47 = I.n) fC (fW 0) (0 + I.n * (0 + (k + 0)))
      (8 + forCost I.n (Ex.size (.v 40)) (CWB I.n k)) := by
    refine sW.mono (fun σ ⟨⟨hF, _, hca⟩, _⟩ => ⟨hF, hca⟩) (fun _ h => h) (iW I.n) iC (iW 0) (iW 0)
      (fun σ _ => ?_) (fun _ _ => le_rfl) le_rfl le_rfl
    show φW I k w A Bw I.n (coOf COB σ) ≤ _
    rw [w_end]
  have hNB1 : NB1 ≤ NB := by omega
  have hSKP : ∀ a, SK KB L a → SP COB KB L a := by
    intro a h; unfold SK at h; unfold SP; omega
  let P2 : (ℕ → ℤ) → Prop := fun σ => WI I inB COB KB σT k I.n σ ∧ σ 47 = I.n
  let P3 : (ℕ → ℤ) → Prop := fun σ => ∃ σK, P2 σK ∧ KV I inB COB KB σK I.n σ ∧ σ 47 = I.n
  let P4 : (ℕ → ℤ) → Prop := fun σ => ∃ σK σ3, P2 σK ∧ KV I inB COB KB σK I.n σ3 ∧
    (∀ a, a < NB → ¬ PX a → σ a = σ3 a) ∧ σ 43 = NB + ST ∧ σ 53 = NB ∧ BuildPost (yOf I KB σ3) NB σ
  have fcC : ∀ σ σ' : ℕ → ℤ, (∀ u, u < I.n → σ' (COB + u) = σ (COB + u)) → fC σ' = fC σ := by
    intro σ σ' h
    show A + Bw * (if Corr (wN I w) (coOf COB σ') I.n then 1 else 0) =
      A + Bw * (if Corr (wN I w) (coOf COB σ) I.n then 1 else 0)
    rw [show Corr (wN I w) (coOf COB σ') I.n ↔ Corr (wN I w) (coOf COB σ) I.n from Corr_local _ h]
  have sK : PSHT W (.st KPH) P2 P3 fC fC 0 (8 + forCost I.n (Ex.size (.v 40)) (CKB I.n k)) := by
    apply PSHT.st _ iC iC
    intro σK hP2
    refine (kph_ht I inB COB KB W k σK (hS.of_fr hP2.1.1) hT.hmax).mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hKV, h47⟩
    refine ⟨⟨σK, hP2, hKV, h47⟩, le_of_eq (fcC σ σK (fun u hu => ?_))⟩
    exact (hKV.1 _ (by unfold SK; have := hS.hck; omega)).symm
  have sPRE : PSHT W (.st PRE) P3 P4 fC fC 0 (CPRE I.n L) := by
    apply PSHT.st _ iC iC
    rintro σ3 ⟨σK, hP2, hKV, h47⟩
    have hF3 : Fr (SP COB KB L) σT σ3 := hP2.1.1.trans (hKV.1.mono hSKP)
    have hP3 := hS.of_fr hF3
    have hck := hS.hck
    refine (pre_ht σ3 hP3 NB ST (by rw [hF3 42 (by unfold SP; omega)]; exact h42)
      (by rw [hF3 43 (by unfold SP; omega)]; exact h43)
      (fun a ha => by rw [hF3 a (by unfold SP; omega)]; exact hz a ha) (by omega) (by
        have h1 : j * ST + ST ≤ (N + 1) * ST := by nlinarith
        have h2 : NB + ST ≤ NB1 + (N + 1) * ST := by rw [hNB]; omega
        have h3 := hroom
        have hLL : (encList I).length = L := hL.symm
        have h4 : NB + ST + 2 * (encList I).length + 200 ≤
            4 * (2 ^ E + NB1 + (N + 1) * ST + CPof P) + 4 * L + 2 ^ E + 400 := by
          rw [hLL]
          generalize 2 ^ E = X at *
          generalize CPof P = Y at *
          generalize (N + 1) * ST = Z at *
          omega
        exact lt_of_le_of_lt h4 h3)).mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hfr, h43', h53, hBP⟩
    refine ⟨⟨σK, σ3, hP2, hKV, hfr, h43', h53, hBP⟩, le_of_eq (fcC σ σ3 (fun u hu => ?_))⟩
    exact (hfr _ (by omega) (by unfold PX; omega)).symm

  let fP : (ℕ → ℤ) → ℝ := fun σ => A + β * (if IsColoringOutput I (readBlock σ NB (σ NB).toNat) then 1 else 0)
  have iP : Inv16 fP := L31.Inv16_of (fun a => NB ≤ a) (fun a h => by omega) (fun σ σ' h => by
    have e : readBlock σ NB (σ NB).toNat = readBlock σ' NB (σ' NB).toNat := by
      rw [h NB le_rfl]; simp only [readBlock]
      apply List.map_congr_left; intro i _; exact h _ (by omega)
    simp only [fP, e])
  let Q5 : (ℕ → ℤ) → Prop := fun σ => (∀ a, (CSet inB L a ∨ a = 44) → σ a = σT a) ∧
    σ 43 = NB + ST ∧ σ 53 = NB ∧ (∀ a, NB + ST ≤ a → σ a = 0) ∧ (σ NB).natAbs < 2 ^ E
  have hE1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hNBr : NB + ST ≤ NB1 + (N + 1) * ST := by
    have h1 : j * ST + ST ≤ (N + 1) * ST := by nlinarith
    rw [hNB]; omega
  have hNBW : 4 * (2 ^ E + NB + CPof P) + 4 < 2 ^ W := by
    clear_value NB L
    generalize 2 ^ E = X at *
    generalize CPof P = Y at *
    generalize (N + 1) * ST = Z at *
    omega
  have s5 : PSHT W (.call P) P4 Q5 fP fC Bi (3 + (3 * P.length + 40) * (Bi + 1)) := by
    apply L31.PSHT.of_forall
    rintro σ4 ⟨σK, σ3, hP2, hKV, hfr, h43', h53, hBP⟩
    set fl := flOf KB σ3 with hfl_def
    set co := coOf COB σK with hco
    set J := fInst I (Kf fl I) with hJ
    have hck := hS.hck
    have hfl : ∀ u, u < I.n → ∀ i, i < szN I u → fl (offN I u + 1 + i) = bit (keep I co u i) := by
      intro u hu i hi
      show σ3 (KB + (offN I u + 1 + i)) = _
      rw [show KB + (offN I u + 1 + i) = KB + offN I u + 1 + i by omega]
      exact hKV.2.2 u hu i hi
    have hc : ∀ u, u < I.n → -1 ≤ co u ∨ cntP I co u (szN I u) < k := by
      intro u hu
      by_cases h2 : σK (COB + u) = -2
      · exact Or.inr (hP2.1.2.2.2 u hu h2)
      · left; have := hP2.1.2.2.1 u hu; show -1 ≤ σK (COB + u); omega
    have hmaxJ := maxList_J I k hT.hk2 fl co hfl hc
    obtain ⟨By, hByB, hR, hcol, hqE⟩ := hO (Kf fl I) hmaxJ
    have hyy : yOf I KB σ3 = encList J := rfl
    rw [hyy] at hBP
    obtain ⟨hR', hcf⟩ := allRuns_extend P q (encList J) By Bi hByB hR (IsColoringOutput J)
    have hqE' : 2 ^ q.eval (bitSize (encList J)) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hqE
    have hyl : (encList J).length ≤ L := len_y_le (I := I) (KEB := KB) (σ0 := σ3)
    let F : List ℤ → ℝ := fun o => A + β * (if IsColoringOutput I o then 1 else 0)
    refine (PSHT.call P (encList J) Bi NB q σ4 Q5 fP F hR' hBP (by omega) (by omega) ?_).mono
      (fun _ h => h) (fun _ h => h) iP iP (Inv16.const _) iC (fun _ _ => le_rfl) ?_ le_rfl le_rfl
    · intro σ' d hfr' hreg
      have hrz := run_reg_zero P (extendCoins d) (encList J) Bi q (hR' d) (2 ^ E + L + CPof P)
        (fun ins h => by have := insMax_le_CP P ins h; omega) (by omega) (by omega) Bi
      have hfrT : ∀ a, (CSet inB L a ∨ a = 44) → σ' a = σT a := by
        intro a ha
        have hx : 16 ≤ a ∧ a < NB ∧ ¬ PX a ∧ ¬ SP COB KB L a := by
          unfold CSet at ha; unfold PX SP; omega
        rw [hfr' a hx.1 hx.2.1, hfr a hx.2.1 hx.2.2.1, hKV.1 a (fun h => hx.2.2.2 (hSKP a h)),
          hP2.1.1 a hx.2.2.2]
      refine ⟨⟨hfrT, by rw [hfr' 43 (by norm_num) (by omega)]; exact h43',
        by rw [hfr' 53 (by norm_num) (by omega)]; exact h53, fun a ha => ?_, ?_⟩, ?_⟩
      · rw [show a = NB + (a - NB) by omega, hreg]; exact hrz _ (by omega)
      · have h0 := hreg 0; rw [Nat.add_zero] at h0; rw [h0]
        exact lt_of_lt_of_le (reg_bound P q _ _ Bi (hR' d) Bi 0) hqE'
      · apply le_of_eq
        simp only [F, fP]
        rw [readBlock_shift σ' _ NB hreg]; rfl
    · rintro σ rfl
      show A + Bw * (if Corr (wN I w) (coOf COB σ) I.n then 1 else 0) ≤
        ex Bi (fun d => F (outputAfter P noOracle d (encList J) Bi))
      rw [L31.ex_ind Bi A β (fun d => IsColoringOutput I (outputAfter P noOracle d (encList J) Bi))]
      have hpr0 : 0 ≤ pr Bi (fun d => IsColoringOutput I (outputAfter P noOracle d (encList J) Bi)) := by
        rw [← coinFrac_eq_pr]; unfold coinFrac; positivity
      have hfc : fC σ = fC σK := fcC σK σ (fun u hu => by
        have hx : ¬ PX (COB + u) ∧ ¬ SK KB L (COB + u) := by unfold PX SK; omega
        rw [hfr _ (by omega) hx.1, hKV.1 _ hx.2])
      change fC σ ≤ _
      rw [hfc]
      show A + Bw * (if Corr (wN I w) co I.n then 1 else 0) ≤ _
      split_ifs with hC
      · rcases hcw with h0 | hw
        · rw [hBw, h0]; simp
        · have hJc : ∃ y, IsColoringOutput J y := ⟨encColoring w, w, col_J I w hw fl co hfl hC, rfl⟩
          have h1 := hcol hJc
          rw [← hcf, coinFrac_eq_pr] at h1
          have h2 := coinFrac_mono P (encList J) Bi (IsColoringOutput J) (IsColoringOutput I)
            (fun o ho => out_J_I I _ o ho)
          rw [coinFrac_eq_pr, coinFrac_eq_pr] at h2
          rw [hBw, mul_one]
          nlinarith
      · rw [mul_zero]; nlinarith

  let fE : (ℕ → ℤ) → ℝ := fun σ => A + β * (if σ 44 = 1 then 1 else 0)
  have iE : Inv16 fE := L31.Inv16_of (· = 44) (fun a h => by omega) (fun σ σ' h => by
    simp only [fE, h 44 rfl])
  have s6 : PSHT W (.st POST) Q5 (fun σ => ML I W inB OB COB KB NB1 ST N (j + 1) σ ∧ σ 45 = j)
      fE fP 0 (CPOST I.n L) := by
    apply PSHT.st _ iE iP
    rintro σ5 ⟨hfr5, h435, h535, hz5, hb5⟩
    have hk5 : ∀ a, CSet inB L a → σ5 a = σT a := fun a h => hfr5 a (Or.inl h)
    have hnL : I.n ≤ L := by have := xnn_le_len I; have := Nat.le_mul_self I.n; omega
    have h17 : σ5 17 = inB := by rw [hk5 17 (by unfold CSet; omega)]; exact hS.h17
    have h185 : σ5 18 = OB := by rw [hk5 18 (by unfold CSet; omega)]; exact h18
    have h40 : σ5 40 = I.n := by rw [hk5 40 (by unfold CSet; omega)]; exact hS.h40
    have hx5 : ∀ j, j < L → σ5 (inB + j) = (encList I).getD j 0 := fun j' hj' => by
      rw [hk5 _ (by unfold CSet; omega)]; exact hS.hx j' hj'
    have htn : (σ5 NB).toNat ≤ 2 ^ E := by omega
    refine (post_ht I inB OB NB W σ5 h17 hx5 h185 h40 h535 (by omega) hiO (by omega) (by
      clear_value NB L
      generalize 2 ^ E = X at *
      generalize CPof P = Y at *
      generalize (N + 1) * ST = Z at *
      omega)).mono (fun _ h => h) ?_ le_rfl
    rintro σ ⟨hq, hcol, h44'⟩
    have hk : ∀ a, CSet inB L a → σ a = σT a := fun a ha => by
      rw [hq a (by unfold CSet at ha; unfold QX; omega)]; exact hk5 a ha
    have h44T : σ5 44 = 0 := by rw [hfr5 44 (Or.inr rfl)]; exact h44
    refine ⟨⟨⟨hS.of_keep hk, by rw [hk 18 (by unfold CSet; omega)]; exact h18,
      by rw [hk 41 (by unfold CSet; omega)]; exact h41, by rw [hk 42 (by unfold CSet; omega)]; exact h42,
      ?_, fun a ha => ?_, ?_⟩, by rw [hk 45 (by unfold CSet; omega)]; exact h45⟩, ?_⟩
    · rw [hq 43 (by unfold QX; omega), h435, hNB]; push_cast; ring
    · have : NB + ST ≤ a := by rw [hNB]; nlinarith
      rw [hq a (by unfold QX; omega)]; exact hz5 a this
    · rcases h44' with h | h
      · left; rw [h, h44T]
      · exact Or.inr h
    · show A + β * (if IsColoringOutput I (readBlock σ5 NB (σ5 NB).toNat) then 1 else 0) ≤
        A + β * (if σ 44 = 1 then 1 else 0)
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        have hl := isCol_len I _ h1
        simp only [readBlock, List.length_map, List.length_range] at hl
        have hn1 := hT.hn
        exact (hcol h1 (by omega)).1
      · rw [mul_zero]; nlinarith
      · exact le_rfl
  have all := sZ'.seq (sW'.seq (sK.seq (sPRE.seq (s5.seq s6))))
  refine all.mono (fun _ h => h) (fun _ h => h) iE iE (Inv16.const _) (Inv16.const _)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (by nlinarith) ?_
  unfold CTR; omega

end

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

def SKIPT : St := .asg 43 (.add (.v 43) (.v 42))

def BODY (t k : ℕ) (P : Program) : PS := .ite (.v 44) (.c 0) (TRIAL t k P) (.st SKIPT)

def LOOP (t k : ℕ) (P : Program) : PS := PS.forL 45 (.v 41) (BODY t k P)

noncomputable def gL (s r : ℝ) (N j : ℕ) (σ : ℕ → ℤ) : ℝ := s * (if σ 44 = 1 then 1 else 1 - r ^ (N - j))

theorem gL_inv (s r : ℝ) (N j : ℕ) : Inv16 (gL s r N j) :=
  L31.Inv16_of (· = 44) (fun a h => by omega) (fun σ σ' h => by simp only [gL, h 44 rfl])

noncomputable def CBODY (n L : ℕ) (P : Program) (Bi t k : ℕ) : ℕ :=
  Ex.size (.v 44) + Ex.size (.c 0) + (CTR n L P Bi t k + (Ex.size (.add (.v 43) (.v 42)) + 1) + 2)

theorem Inv16_of_44 (s : ℝ) : Inv16 (fun σ : ℕ → ℤ => s * (if σ 44 = 1 then 1 else 0)) :=
  L31.Inv16_of (· = 44) (fun a h => by omega) (fun σ σ' h => by simp only [h 44 rfl])

theorem Inv16_44 (A β : ℝ) : Inv16 (fun σ : ℕ → ℤ => A + β * (if σ 44 = 1 then 1 else 0)) :=
  L31.Inv16_of (· = 44) (fun a h => by omega) (fun σ σ' h => by simp only [h 44 rfl])

theorem PhS.upd {I : ListInstance} {inB COB KB W : ℕ} {σ : ℕ → ℤ} (h : PhS I inB COB KB W σ) (a : ℕ) (z : ℤ)
    (ha : a ≠ 17 ∧ a ≠ 40 ∧ a ≠ 63 ∧ a ≠ 64 ∧ a < inB) : PhS I inB COB KB W (Function.update σ a z) := by
  refine ⟨?_, ?_, ?_, ?_, fun j hj => ?_, h.hin, h.hic, h.hck, h.hW⟩
  · rw [Function.update_of_ne (by omega)]; exact h.h17
  · rw [Function.update_of_ne (by omega)]; exact h.h40
  · rw [Function.update_of_ne (by omega)]; exact h.h63
  · rw [Function.update_of_ne (by omega)]; exact h.h64
  · rw [Function.update_of_ne (by omega)]; exact h.hx j hj

theorem ML.upd {I : ListInstance} {W inB OB COB KB NB1 ST N j : ℕ} {σ : ℕ → ℤ}
    (h : ML I W inB OB COB KB NB1 ST N j σ) (hiO : inB ≤ OB) (hN : inB ≤ NB1) (a : ℕ) (z : ℤ)
    (ha : a ≠ 17 ∧ a ≠ 18 ∧ a ≠ 40 ∧ a ≠ 41 ∧ a ≠ 42 ∧ a ≠ 43 ∧ a ≠ 44 ∧ a ≠ 63 ∧ a ≠ 64 ∧ a < inB) :
    ML I W inB OB COB KB NB1 ST N j (Function.update σ a z) := by
  obtain ⟨hS, h18, h41, h42, h43, hz, h44⟩ := h
  refine ⟨hS.upd a z (by omega), ?_, ?_, ?_, ?_, fun b hb => ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h18
  · rw [Function.update_of_ne (by omega)]; exact h41
  · rw [Function.update_of_ne (by omega)]; exact h42
  · rw [Function.update_of_ne (by omega)]; exact h43
  · rw [Function.update_of_ne (by intro e; subst e; have := Nat.zero_le (j * ST); omega)]; exact hz b hb
  · rw [Function.update_of_ne (by omega)]
    rcases h44 with h | ⟨h1, c, hc, hadj⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, c, fun u hu => ?_, hadj⟩
      rw [Function.update_of_ne (by omega)]; exact hc u hu

section
variable {I : ListInstance} {P : Program} {q : Polynomial ℕ} {E W inB OB COB KB NB1 ST N Bi t k : ℕ}

set_option maxHeartbeats 1000000 in
theorem loop_psht (hT : TH I P q E W inB OB COB KB NB1 ST N Bi t k) (Δ₁ : ℕ) (w : Fin I.n → ℕ) (m : ℕ)
    (θ s e : ℝ) (hs : 0 ≤ s) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hO : OracleF I P q E Bi k e) (hm : 1 ≤ m)
    (hgood : s = 0 ∨ (IsListColoring I w ∧ θ = 1 / 2 ^ t ∧
      θ * I.n + badCount k Δ₁ I w + ∑ u ∈ GG I k Δ₁ w, (1 - θ) ^ (TG I k Δ₁ w u).card ≤ m / 2)) :
    PSHT W (LOOP t k P) (fun σ => ML I W inB OB COB KB NB1 ST N 0 σ ∧ σ 44 = 0)
      (fun σ => ML I W inB OB COB KB NB1 ST N N σ ∧ σ 45 = N)
      (fun σ => s * (if σ 44 = 1 then 1 else 0))
      (fun _ => s * (1 - (1 - (1 - e) / 2 ^ (k * m) / 2) ^ N))
      (N * (I.n * (t + k) + I.n * k + Bi))
      (forCost N (Ex.size (.v 41)) (CBODY I.n (encList I).length P Bi t k)) := by
  have hroom := hT.hroom
  have hp0 : 0 ≤ (1 - e) / 2 ^ (k * m) / 2 := by
    apply div_nonneg (div_nonneg (by linarith) (by positivity)) (by norm_num)
  set p0 := (1 - e) / 2 ^ (k * m) / 2 with hp0d
  set r := 1 - p0 with hr
  have hNW : N + 2 < 2 ^ W := by
    have : N + 1 ≤ (N + 1) * ST := Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hT.hST)
    generalize 2 ^ E = X at *
    generalize CPof P = Y at *
    generalize (N + 1) * ST = Z at *
    generalize 2 ^ W = U at *
    omega
  have hiO : inB ≤ OB := by have := hT.hiO; omega
  have hiN : inB ≤ NB1 := by
    have h1 := hT.hiO; have h2 := hT.hOC; have h3 := hT.hCK; have h4 := hT.hKN
    generalize (encList I).length = L at *
    omega
  have hin := hT.hin
  have hl := PSHT.forL (W := W) (i := 45) (hi := .v 41) (body := BODY t k P)
    (P := fun σ => ML I W inB OB COB KB NB1 ST N 0 σ ∧ σ 44 = 0) N
    (fun j σ => ML I W inB OB COB KB NB1 ST N j σ) (gL s r N)
    (Kb := I.n * (t + k) + I.n * k + Bi) (Tb := CBODY I.n (encList I).length P Bi t k)
    (by norm_num) (by simp [Ex.depth]) hNW
    (fun σ ⟨h, _⟩ => ?_) (fun j σ _ h => ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact h.2.2.1⟩)
    (fun j σ z h => ?_) (fun j => gL_inv s r N j)
    (fun j σ z => by simp only [gL]; rw [Function.update_of_ne (by norm_num)]) ?_
  · refine hl.mono (fun σ h => h) (fun σ h => h) (gL_inv s r N N) (Inv16_of_44 s) (gL_inv s r N 0)
      (Inv16.const _) (fun σ _ => ?_) (fun σ ⟨_, h44⟩ => ?_) le_rfl le_rfl
    · simp only [gL, Nat.sub_self, pow_zero]; split_ifs <;> simp
    · simp only [gL, h44, Nat.sub_zero]; norm_num
  · have := h.upd hiO hiN 45 0 (by omega)
    simpa using this
  · exact h.upd hiO hiN 45 z (by omega)
  · intro j hj
    have hr0 : 0 ≤ r := by
      have h1 : p0 ≤ 1 / 2 := by
        rw [hp0d]
        have : (1 - e) / 2 ^ (k * m) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ 2 ^ (k * m) := one_le_pow₀ (by norm_num)
          linarith
        linarith
      linarith
    set A := s * (1 - r ^ (N - (j + 1))) with hA
    set β := s * r ^ (N - (j + 1)) with hβd
    have hβ : 0 ≤ β := mul_nonneg hs (pow_nonneg hr0 _)
    have hgood' : β = 0 ∨ (IsListColoring I w ∧ θ = 1 / 2 ^ t ∧
        θ * I.n + badCount k Δ₁ I w + ∑ u ∈ GG I k Δ₁ w, (1 - θ) ^ (TG I k Δ₁ w u).card ≤ m / 2) := by
      rcases hgood with h | h
      · left; rw [hβd, h, zero_mul]
      · exact Or.inr h
    have tr := trial_psht hT Δ₁ w m θ A β e hβ he0 he1 hO j hj hm hgood'
    have h1 : PSHT W (TRIAL t k P)
        (fun σ => (ML I W inB OB COB KB NB1 ST N j σ ∧ σ 45 = j) ∧ (Ex.v 44).eval σ ≤ (Ex.c 0).eval σ)
        (fun σ => ML I W inB OB COB KB NB1 ST N (j + 1) σ ∧ σ 45 = j) (gL s r N (j + 1)) (gL s r N j)
        (I.n * (t + k) + I.n * k + Bi) (CTR I.n (encList I).length P Bi t k) := by
      refine tr.mono (fun σ ⟨h, hle⟩ => ⟨h, ?_⟩) (fun _ h => h) (Inv16_44 A β) (gL_inv s r N (j + 1))
        (Inv16.const _) (gL_inv s r N j) (fun σ _ => ?_) (fun σ ⟨_, hle⟩ => ?_) le_rfl le_rfl
      · simp only [Ex.eval] at hle
        rcases h.1.2.2.2.2.2.2 with h0 | ⟨h0, _⟩
        · exact h0
        · omega
      · simp only [gL]
        split_ifs
        · rw [hA, hβd]; ring_nf; exact le_rfl
        · rw [hA]; simp
      · simp only [Ex.eval] at hle
        have h44 : σ 44 ≠ 1 := by omega
        simp only [gL, if_neg h44]
        have e1 : N - j = N - (j + 1) + 1 := by omega
        rw [e1, pow_succ, hA, hβd, hr, hp0d]
        apply le_of_eq; ring
    have h2 : PSHT W (.st SKIPT)
        (fun σ => (ML I W inB OB COB KB NB1 ST N j σ ∧ σ 45 = j) ∧ ¬ (Ex.v 44).eval σ ≤ (Ex.c 0).eval σ)
        (fun σ => ML I W inB OB COB KB NB1 ST N (j + 1) σ ∧ σ 45 = j) (gL s r N (j + 1)) (gL s r N j)
        (I.n * (t + k) + I.n * k + Bi) (Ex.size (.add (.v 43) (.v 42)) + 1) := by
      refine (PSHT.st (fun σ0 hσ0 => ?_) (gL_inv s r N (j + 1)) (gL_inv s r N j)).mono (fun _ h => h)
        (fun _ h => h) (gL_inv _ _ _ _) (gL_inv _ _ _ _) (gL_inv _ _ _ _) (gL_inv _ _ _ _)
        (fun _ _ => le_rfl) (fun _ _ => le_rfl) (Nat.zero_le _) le_rfl
      obtain ⟨⟨⟨hS, h18, h41, h42, h43, hz, h44⟩, h45⟩, hgt⟩ := hσ0
      simp only [Ex.eval] at hgt
      have h44' : σ0 44 = 1 ∧ OutOK' I OB σ0 := by
        rcases h44 with h | h
        · omega
        · exact h
      have hsum : (NB1 + (j + 1) * ST : ℕ) + 2 < 2 ^ W := by
        have : (j + 1) * ST ≤ (N + 1) * ST := Nat.mul_le_mul_right _ (by omega)
        generalize 2 ^ E = X at *
        generalize CPof P = Y at *
        generalize (N + 1) * ST = Z at *
        generalize 2 ^ W = U at *
        omega
      have hok : (Ex.add (.v 43) (.v 42)).ok W σ0 := by
        simp only [Ex.ok, Ex.eval, h43, h42]
        refine ⟨by norm_num, by norm_num, ?_⟩
        rw [show (NB1 : ℤ) + (j : ℤ) * (ST : ℤ) + (ST : ℤ) = ((NB1 + (j + 1) * ST : ℕ) : ℤ) by push_cast; ring,
          Int.natAbs_natCast]
        omega
      refine (asg_eq σ0 43 _ (by simp [Ex.depth]) (by norm_num) hok).mono (fun _ h => h) ?_ le_rfl
      rintro σ rfl
      simp only [Ex.eval, h43, h42]
      have hv : (NB1 : ℤ) + (j : ℤ) * (ST : ℤ) + (ST : ℤ) = ((NB1 + (j + 1) * ST : ℕ) : ℤ) := by push_cast; ring
      rw [hv]
      refine ⟨⟨⟨hS.upd 43 _ (by omega), ?_, ?_, ?_, by simp, fun a ha => ?_, Or.inr ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h18
      · rw [Function.update_of_ne (by norm_num)]; exact h41
      · rw [Function.update_of_ne (by norm_num)]; exact h42
      · rw [Function.update_of_ne (by intro e; subst e; omega)]
        exact hz a (by nlinarith)
      · rw [Function.update_of_ne (by norm_num)]; exact h44'.1
      · obtain ⟨c, hc, hadj⟩ := h44'.2
        refine ⟨c, fun u hu => ?_, hadj⟩
        rw [Function.update_of_ne (by omega)]; exact hc u hu
      · rw [Function.update_of_ne (by norm_num)]; exact h45
      · simp only [gL, Function.update_of_ne (show (44 : ℕ) ≠ 43 by norm_num), h44'.1, if_pos]
        exact le_rfl
    have := PSHT.ite (gL_inv s r N j) (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok]⟩) h1 h2
    exact this

end

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

theorem asg_val {W : ℕ} (σ0 : ℕ → ℤ) (i : ℕ) (e : Ex) (z : ℤ) (hd : e.depth ≤ 16) (h16 : 16 ≤ i)
    (hok : e.ok W σ0) (hz : e.eval σ0 = z) :
    SHT W (.asg i e) (· = σ0) (· = Function.update σ0 i z) (e.size + 1) := by
  rw [← hz]; exact asg_eq σ0 i e hd h16 hok

def E63 : Ex := .add (.mul (.c 3) (.v 16)) (.c 2)
def E64 : Ex := .add (.add (.v 18) (.v 16)) (.c 2)
def E43 : Ex := .add (.add (.v 17) (.mul (.c 4) (.v 16))) (.c 2)
def EM (D : ℕ) : Ex := .div (.add (.v 40) (.c ((D : ℤ) - 1))) (.c D)
def EN : Ex := .mul (.mul (.c 4) (.add (.v 40) (.c 1))) (.v 62)

def INITA : St := .seq (.asg 40 (.rd (.v 17))) (.seq (.asg 63 E63) (.seq (.asg 64 E64)
  (.seq (.asg 43 E43) (.asg 44 (.c 0)))))

def NCOMP (D k : ℕ) : St := .seq (.asg 61 (EM D)) (.seq (.asg 62 (.c 1))
  (.seq (St.forL 60 (.mul (.c k) (.v 61)) (.asg 62 (.mul (.c 2) (.v 62)))) (.asg 41 EN)))

def INITS (D k : ℕ) : St := .seq INITA (NCOMP D k)

def mOf (D n : ℕ) : ℕ := (n + D - 1) / D

def NOf (D k n : ℕ) : ℕ := 4 * (n + 1) * 2 ^ (k * mOf D n)

noncomputable def CINITS (D k : ℕ) (n : ℕ) : ℕ :=
  ((Ex.size (.rd (.v 17)) + 1) + ((E63.size + 1) + ((E64.size + 1) + ((E43.size + 1) + (Ex.size (.c 0) + 1))))) +
  ((Ex.size (EM D) + 1) + ((Ex.size (.c 1) + 1) +
    (forCost (k * mOf D n) (Ex.size (.mul (.c k) (.v 61))) (Ex.size (.mul (.c 2) (.v 62)) + 1) + (EN.size + 1))))

def IPost (I : ListInstance) (W ST D k : ℕ) (σ : ℕ → ℤ) : Prop :=
  let L := (encList I).length
  let inB := 16 * L + 64
  σ 18 = inB + L ∧ σ 40 = I.n ∧ (1 ≤ I.n → ML I W inB (inB + L) (inB + 2 * L + 2) (inB + 3 * L + 2)
    (inB + 4 * L + 2) ST (NOf D k I.n) 0 σ ∧ σ 44 = 0)

theorem mOf_le (D n : ℕ) (hD : 1 ≤ D) : mOf D n ≤ n := by
  unfold mOf
  rcases n with _ | n'
  · rw [Nat.div_eq_of_lt (by omega)]
  · calc (n' + 1 + D - 1) / D ≤ ((n' + 1) * D) / D := Nat.div_le_div_right (by
          rw [show n' + 1 + D - 1 = n' + D by omega, add_mul, one_mul]; nlinarith)
      _ = n' + 1 := Nat.mul_div_cancel _ (by omega)

theorem mOf_pos (D n : ℕ) (hD : 1 ≤ D) (hn : 1 ≤ n) : 1 ≤ mOf D n := by
  unfold mOf; rw [Nat.le_div_iff_mul_le (by omega)]; omega

theorem km_le_N (D k n : ℕ) : k * mOf D n + 2 ≤ NOf D k n := by
  unfold NOf
  have h1 : k * mOf D n < 2 ^ (k * mOf D n) := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ (k * mOf D n) := Nat.one_le_two_pow
  nlinarith

set_option maxHeartbeats 4000000 in
theorem inits_ht (I : ListInstance) (W ST D k : ℕ) (σ0 : ℕ → ℤ) (hD : 1 ≤ D)
    (hP : PreS (encList I) σ0) (h42 : σ0 42 = ST)
    (hWr : 4 * NOf D k I.n + 32 * (encList I).length + D + k + 200 < 2 ^ W) :
    SHT W (INITS D k) (· = σ0) (IPost I W ST D k) (CINITS D k I.n) := by
  set L := (encList I).length with hL
  set n := I.n with hn
  set m := mOf D n with hm
  set N := NOf D k n with hN
  have hmn : m ≤ n := mOf_le D n hD
  have hkmN := km_le_N D k n
  rw [← hm, ← hN] at hkmN
  have hnL : 1 + n * n ≤ L := xnn_le_len I
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hN1 : 4 * (n + 1) ≤ N := by
    rw [hN, NOf]; exact Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  obtain ⟨p16, p17, p18, pin, pz⟩ := hP
  simp only [← hL, inBase] at p16 p17 p18 pin pz
  set inB := 16 * L + 64 with hinB
  have hW0 : W ≠ 0 := by rintro rfl; simp at hWr
  have h2W : 200 < 2 ^ W := by omega
  have hrd : σ0 inB = n := by
    have := pin 0 (by omega); rw [Nat.add_zero] at this; rw [this, XL.encList_getD_zero]

  set σ1 := Function.update σ0 40 (n : ℤ) with hσ1
  set σ2 := Function.update σ1 63 ((3 * L + 2 : ℕ) : ℤ) with hσ2
  set σ3 := Function.update σ2 64 ((inB + 2 * L + 2 : ℕ) : ℤ) with hσ3
  set σ4 := Function.update σ3 43 ((inB + 4 * L + 2 : ℕ) : ℤ) with hσ4
  set σ5 := Function.update σ4 44 (0 : ℤ) with hσ5
  have e16 : ∀ σ : ℕ → ℤ, σ = σ1 ∨ σ = σ2 ∨ σ = σ3 → σ 16 = L ∧ σ 17 = inB ∧ σ 18 = inB + L := by
    rintro σ (rfl | rfl | rfl) <;> simp [hσ1, hσ2, hσ3, Function.update_apply, p16, p17, p18]
  have sA : SHT W INITA (· = σ0) (· = σ5)
      ((Ex.size (.rd (.v 17)) + 1) + ((E63.size + 1) + ((E64.size + 1) + ((E43.size + 1) + (Ex.size (.c 0) + 1))))) := by
    refine SHT.seq (asg_val σ0 40 _ _ (by simp [Ex.depth]) (by norm_num) ?_ ?_)
      (SHT.seq (asg_val σ1 63 _ _ (by simp [E63, Ex.depth]) (by norm_num) ?_ ?_)
      (SHT.seq (asg_val σ2 64 _ _ (by simp [E64, Ex.depth]) (by norm_num) ?_ ?_)
      (SHT.seq (asg_val σ3 43 _ _ (by simp [E43, Ex.depth]) (by norm_num) ?_ ?_)
      (asg_val σ4 44 _ _ (by simp [Ex.depth]) (by norm_num) ?_ ?_))))
    · simp only [Ex.ok, Ex.eval, p17]; exact ⟨by norm_num, by omega⟩
    · simp only [Ex.eval, p17, Int.toNat_natCast, hrd]
    · obtain ⟨a, b, c⟩ := e16 σ1 (Or.inl rfl)
      simp only [E63, Ex.ok, Ex.eval, a]
      refine ⟨⟨by norm_num <;> omega, by norm_num <;> omega, ?_⟩, by norm_num <;> omega, ?_⟩ <;> omega
    · obtain ⟨a, b, c⟩ := e16 σ1 (Or.inl rfl)
      simp only [E63, Ex.eval, a]; push_cast; ring
    · obtain ⟨a, b, c⟩ := e16 σ2 (Or.inr (Or.inl rfl))
      simp only [E64, Ex.ok, Ex.eval, a, c]
      refine ⟨⟨by norm_num <;> omega, by norm_num <;> omega, ?_⟩, by norm_num <;> omega, ?_⟩ <;> omega
    · obtain ⟨a, b, c⟩ := e16 σ2 (Or.inr (Or.inl rfl))
      simp only [E64, Ex.eval, a, c]; push_cast; ring
    · obtain ⟨a, b, c⟩ := e16 σ3 (Or.inr (Or.inr rfl))
      simp only [E43, Ex.ok, Ex.eval, a, b]
      refine ⟨⟨by norm_num, ⟨by norm_num <;> omega, by norm_num, ?_⟩, ?_⟩, by norm_num <;> omega, ?_⟩ <;> omega
    · obtain ⟨a, b, c⟩ := e16 σ3 (Or.inr (Or.inr rfl))
      simp only [E43, Ex.eval, a, b]; push_cast; ring
    · simp [Ex.ok]
    · simp [Ex.eval]

  have v40 : σ5 40 = n := by simp [hσ5, hσ4, hσ3, hσ2, hσ1, Function.update_apply]
  set σ6 := Function.update σ5 61 (m : ℤ) with hσ6
  set σ7 := Function.update σ6 62 (1 : ℤ) with hσ7
  have v61 : σ7 61 = m := by simp [hσ7, hσ6, Function.update_apply]
  have hNW : N + 2 < 2 ^ W := by omega
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => σ 62 = 2 ^ j ∧ ∀ a, a ≠ 60 → a ≠ 62 → σ a = σ7 a
  have hpow : ∀ j, j ≤ k * m → (2 : ℤ) ^ j ≤ N := by
    intro j hj
    have : 2 ^ j ≤ 2 ^ (k * m) := Nat.pow_le_pow_right (by norm_num) hj
    have : 2 ^ (k * m) ≤ N := by rw [hN, NOf]; exact Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast (show 2 ^ j ≤ N by omega)
  have sL : SHT W (St.forL 60 (.mul (.c k) (.v 61)) (.asg 62 (.mul (.c 2) (.v 62)))) (· = σ7)
      (fun σ => Inv (k * m) σ ∧ σ 60 = (k * m : ℕ))
      (forCost (k * m) (Ex.size (.mul (.c k) (.v 61))) (Ex.size (.mul (.c 2) (.v 62)) + 1)) := by
    apply SHT.forL (k * m) Inv (by norm_num) (by simp [Ex.depth]) (by omega)
    · rintro σ rfl; refine ⟨by simp [hσ7], fun a h1 h2 => by rw [Function.update_of_ne h1]⟩
    · intro j σ hj ⟨_, hf⟩
      have h61 : σ 61 = m := by rw [hf 61 (by norm_num) (by norm_num), v61]
      simp only [Ex.ok, Ex.eval, h61]
      refine ⟨⟨by simp; omega, by norm_num, ?_⟩, by push_cast; ring⟩
      rw [show (k : ℤ) * (m : ℤ) = ((k * m : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega
    · intro j σ z ⟨h1, h2⟩
      refine ⟨by rw [Function.update_of_ne (by norm_num)]; exact h1, fun a ha hb => ?_⟩
      rw [Function.update_of_ne ha]; exact h2 a ha hb
    · intro j hj
      apply SHT.asg (by simp [Ex.depth])
      rintro σ ⟨⟨h1, h2⟩, h3⟩
      have hb := hpow (j + 1) (by omega)
      have hb2 : (2 : ℤ) * 2 ^ j = 2 ^ (j + 1) := by ring
      refine ⟨by norm_num, ⟨by simp [Ex.ok]; omega, by simp [Ex.ok], ?_⟩, ⟨?_, fun a ha hb' => ?_⟩, ?_⟩
      · simp only [Ex.eval, h1, hb2]
        have : (0 : ℤ) ≤ 2 ^ (j + 1) := by positivity
        omega
      · simp only [Ex.eval, Function.update_self, h1]; ring
      · rw [Function.update_of_ne hb']; exact h2 a ha hb'
      · rw [Function.update_of_ne (by norm_num)]; exact h3
  have hL3 : 1 ≤ n → 3 ≤ L := by
    intro hn1
    have h := xoffN_le_len I n le_rfl
    have : n ≤ ∑ u ∈ Finset.range n, (1 + szN I u) := by
      calc n = ∑ u ∈ Finset.range n, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun u _ => by omega
    unfold offN at h; rw [← hn] at h; nlinarith
  have hmz : ((n : ℤ) + ((D : ℤ) - 1)) / (D : ℤ) = (m : ℤ) := by
    rw [show (n : ℤ) + ((D : ℤ) - 1) = ((n + D - 1 : ℕ) : ℤ) by push_cast [show 1 ≤ n + D by omega]; ring,
      ← Int.natCast_div, hm]; rfl
  have s61 : SHT W (.asg 61 (EM D)) (· = σ5) (· = σ6) (Ex.size (EM D) + 1) := by
    refine asg_val σ5 61 _ _ (by simp [EM, Ex.depth]) (by norm_num) ?_ (by simp only [EM, Ex.eval, v40]; exact hmz)
    simp only [EM, Ex.ok, Ex.eval, v40, hmz]
    refine ⟨⟨by norm_num, ?_, ?_⟩, ?_, ?_⟩
    · rw [show (D : ℤ) - 1 = ((D - 1 : ℕ) : ℤ) by push_cast [hD]; ring, Int.natAbs_natCast]; omega
    · rw [show (n : ℤ) + ((D : ℤ) - 1) = ((n + D - 1 : ℕ) : ℤ) by push_cast [show 1 ≤ n + D by omega]; ring,
        Int.natAbs_natCast]; omega
    · simp; omega
    · simp; omega
  have s62 : SHT W (.asg 62 (.c 1)) (· = σ6) (· = σ7) (Ex.size (.c 1) + 1) :=
    asg_val σ6 62 _ _ (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok]; omega) (by simp [Ex.eval])

  have v7 : ∀ a, a ≠ 40 → a ≠ 43 → a ≠ 44 → a ≠ 61 → a ≠ 62 → a ≠ 63 → a ≠ 64 → σ7 a = σ0 a := by
    intro a h1 h2 h3 h4 h5 h6 h7
    simp [hσ7, hσ6, hσ5, hσ4, hσ3, hσ2, hσ1, Function.update_of_ne, h1, h2, h3, h4, h5, h6, h7]
  have s41 : SHT W (.asg 41 EN) (fun σ => Inv (k * m) σ ∧ σ 60 = (k * m : ℕ)) (IPost I W ST D k) (EN.size + 1) := by
    apply SHT.asg (by simp [EN, Ex.depth])
    rintro σ ⟨⟨h62, hf⟩, _⟩
    have g40 : σ 40 = n := by rw [hf 40 (by norm_num) (by norm_num)]; simp [hσ7, hσ6, v40]
    have hNz : (4 : ℤ) * ((n : ℤ) + 1) * 2 ^ (k * m) = (N : ℤ) := by rw [hN, NOf]; push_cast; ring
    have hval : EN.eval σ = N := by simp only [EN, Ex.eval, g40, h62]; exact hNz
    refine ⟨by norm_num, ?_, ?_⟩
    · simp only [EN, Ex.ok, Ex.eval, g40, h62]
      refine ⟨⟨by simp; omega, ⟨by norm_num, by simp; omega, by omega⟩, by omega⟩, by norm_num, ?_⟩
      rw [hNz]; omega
    rw [hval]
    have fr : ∀ a, a ≠ 40 → a ≠ 41 → a ≠ 43 → a ≠ 44 → a ≠ 60 → a ≠ 61 → a ≠ 62 → a ≠ 63 → a ≠ 64 →
        Function.update σ 41 (N : ℤ) a = σ0 a := by
      intro a h1 h0 h2 h3 h8 h4 h5 h6 h7
      rw [Function.update_of_ne h0, hf a h8 h5, v7 a h1 h2 h3 h4 h5 h6 h7]
    have g : ∀ a, a ≠ 41 → a ≠ 60 → a ≠ 62 → Function.update σ 41 (N : ℤ) a = σ7 a := by
      intro a h0 h1 h2; rw [Function.update_of_ne h0, hf a h1 h2]
    refine ⟨by rw [fr 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), p18],
      by rw [g 40 (by norm_num) (by norm_num) (by norm_num)]; simp [hσ7, hσ6, v40, hn], fun hn1 => ?_⟩
    have hL3' := hL3 hn1
    show ML I W inB (inB + L) (inB + 2 * L + 2) (inB + 3 * L + 2) (inB + 4 * L + 2) ST N 0
      (Function.update σ 41 (N : ℤ)) ∧ Function.update σ 41 (N : ℤ) 44 = 0
    have e43 : Function.update σ 41 (N : ℤ) 43 = ((inB + 4 * L + 2 : ℕ) : ℤ) := by
      rw [g 43 (by norm_num) (by norm_num) (by norm_num)]; simp [hσ7, hσ6, hσ5, hσ4]
    have e44 : Function.update σ 41 (N : ℤ) 44 = 0 := by
      rw [g 44 (by norm_num) (by norm_num) (by norm_num)]; simp [hσ7, hσ6, hσ5]
    refine ⟨⟨⟨?_, ?_, ?_, ?_, fun j hj => ?_, by omega, by omega, by omega, by omega⟩, ?_, by simp, ?_, ?_,
      fun a ha => ?_, Or.inl e44⟩, e44⟩
    · rw [fr 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), p17]
    · rw [g 40 (by norm_num) (by norm_num) (by norm_num)]; simp [hσ7, hσ6, v40, hn]
    · rw [g 63 (by norm_num) (by norm_num) (by norm_num)]; simp [hσ7, hσ6, hσ5, hσ4, hσ3, hσ2]; push_cast; ring
    · rw [g 64 (by norm_num) (by norm_num) (by norm_num)]; simp [hσ7, hσ6, hσ5, hσ4, hσ3]
    · rw [fr (inB + j) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact pin j hj
    · rw [fr 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), p18]; push_cast; ring
    · rw [fr 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num), h42]
    · rw [e43]; push_cast; ring
    · rw [fr a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]; exact pz a (by omega)
  exact SHT.seq sA (SHT.seq s61 (SHT.seq s62 (SHT.seq sL s41)))

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

def SEED (d C D t k : ℕ) (P : Program) : PS :=
  .seq (.st (.seq (L31.SETUP d C (CPof P)) (INITS D k)))
    (.seq (.ite (.c 1) (.v 40) (LOOP t k P) (.st .skip)) (.st L31.FIN))

noncomputable def CSEED (I : ListInstance) (P : Program) (d C D t k Bi : ℕ) : ℕ :=
  (L31.CSETUP (encList I).length (bitSize (encList I)) d (C * (bitSize (encList I) + 1) ^ d) + CINITS D k I.n) +
  ((Ex.size (.c 1) + Ex.size (.v 40) +
    (forCost (NOf D k I.n) (Ex.size (.v 41)) (CBODY I.n (encList I).length P Bi t k) + 0 + 2)) + L31.FIN.cost)

theorem outOK_of (I : ListInstance) (P : Program) (q : Polynomial ℕ) (E R W : ℕ) (σ : ℕ → ℤ)
    (h : OutOK' I (16 * (encList I).length + 64 + (encList I).length) σ) :
    L31.OutOK ⟨I, P, q, E, R, W⟩ σ := h

set_option maxHeartbeats 2000000 in
theorem seed_psht (I : ListInstance) (P : Program) (q : Polynomial ℕ) (E W ST d C D t k Bi Δ₁ : ℕ)
    (w : Fin I.n → ℕ) (θ s e : ℝ) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hE : E = C * (bitSize (encList I) + 1) ^ d)
    (hWs : C * (bitSize (encList I) + 1) ^ d + bitSize (encList I) + CPof P + 10 ≤ W)
    (hST : ST = 2 ^ E + (encList I).length + CPof P + 1)
    (hWr : 4 * NOf D k I.n + 32 * (encList I).length + D + k + 200 < 2 ^ W)
    (hRoom : L31.Room ⟨I, P, q, E, 0, W⟩)
    (hTH : 1 ≤ I.n → TH I P q E W (16 * (encList I).length + 64)
      (16 * (encList I).length + 64 + (encList I).length)
      (16 * (encList I).length + 64 + 2 * (encList I).length + 2)
      (16 * (encList I).length + 64 + 3 * (encList I).length + 2)
      (16 * (encList I).length + 64 + 4 * (encList I).length + 2) ST (NOf D k I.n) Bi t k)
    (hO : 1 ≤ I.n → OracleF I P q E Bi k e)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hgood : s = 0 ∨ (IsListColoring I w ∧ θ = 1 / 2 ^ t ∧
      θ * I.n + badCount k Δ₁ I w + ∑ u ∈ GG I k Δ₁ w, (1 - θ) ^ (TG I k Δ₁ w u).card ≤ mOf D I.n / 2)) :
    PSHT W (SEED d C D t k P) (PreS (encList I))
      (fun σ => ∃ out : List ℤ, out.length ≤ (encList I).length ∧ PostS W out σ)
      (goodPot W (IsColoringOutput I))
      (fun _ => s * (1 - (1 - (1 - e) / 2 ^ (k * mOf D I.n) / 2) ^ NOf D k I.n))
      (0 + (NOf D k I.n * (I.n * (t + k) + I.n * k + Bi) + 0)) (CSEED I P d C D t k Bi) := by
  set L := (encList I).length with hL
  set N := NOf D k I.n with hN
  set r := 1 - (1 - e) / 2 ^ (k * mOf D I.n) / 2 with hr
  let cx : L31.Ctx := ⟨I, P, q, E, 0, W⟩
  have hr0 : 0 ≤ r := by
    have : (1 - e) / 2 ^ (k * mOf D I.n) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ 2 ^ (k * mOf D I.n) := one_le_pow₀ (by norm_num)
      linarith
    rw [hr]; linarith
  have hg1 : s * (1 - r ^ N) ≤ 1 := by
    have : 0 ≤ r ^ N := pow_nonneg hr0 N
    nlinarith
  have hL1 : 1 ≤ L := by have := xnn_le_len I; omega

  have hs1' : PSHT W (.st (.seq (L31.SETUP d C (CPof P)) (INITS D k))) (PreS (encList I)) (IPost I W ST D k)
      (fun _ => s * (1 - r ^ N)) (fun _ => s * (1 - r ^ N)) 0
      (L31.CSETUP L (bitSize (encList I)) d (C * (bitSize (encList I) + 1) ^ d) + CINITS D k I.n) := by
    apply PSHT.st _ (Inv16.const _) (Inv16.const _)
    intro σ0 hP
    have hsu := L31.setup_ht (x := encList I) (σ0 := σ0) (W := W) d C (CPof P) hP hL1 hC hWs
    refine SHT.seq (R := fun σ => PreS (encList I) σ ∧ σ 42 = ST) (hsu.mono (fun _ h => h) ?_ le_rfl)
      ((L31.SHT.of_forall' fun σ h => inits_ht I W ST D k σ hD h.1 h.2 hWr).mono (fun _ h => h)
        (fun σ h => ⟨h, le_rfl⟩) le_rfl)
    rintro σ ⟨hfr, h42⟩
    obtain ⟨p16, p17, p18, pin, pz⟩ := hP
    refine ⟨⟨by rw [hfr 16 (by norm_num) (by norm_num)]; exact p16,
      by rw [hfr 17 (by norm_num) (by norm_num)]; exact p17,
      by rw [hfr 18 (by norm_num) (by norm_num)]; exact p18,
      fun j hj => by rw [hfr _ (by unfold inBase; omega) (Or.inr (by unfold inBase; omega))]; exact pin j hj,
      fun a ha => by rw [hfr _ (by unfold inBase at ha; omega) (Or.inr (by unfold inBase at ha; omega))]
                     exact pz a ha⟩, ?_⟩
    rw [h42, hST, hE]
  have hite : PSHT W (.ite (.c 1) (.v 40) (LOOP t k P) (.st .skip)) (IPost I W ST D k)
      (fun σ => σ 18 = cx.OB ∧ σ 40 = cx.I.n) (L31.gF cx) (fun _ => s * (1 - r ^ N))
      (N * (I.n * (t + k) + I.n * k + Bi))
      (Ex.size (.c 1) + Ex.size (.v 40) + (forCost N (Ex.size (.v 41)) (CBODY I.n L P Bi t k) + 0 + 2)) := by
    refine PSHT.ite (T1 := forCost N (Ex.size (.v 41)) (CBODY I.n L P Bi t k)) (T2 := 0)
      (Inv16.const _) (by simp [Ex.depth]) (by simp [Ex.depth]) ?_ ?_ ?_
    · intro σ _
      refine ⟨?_, by simp [Ex.ok]⟩
      simp only [Ex.ok]; have := Nat.one_le_two_pow (n := W); omega
    · by_cases hn1 : 1 ≤ I.n
      · have hl := loop_psht (hTH hn1) Δ₁ w (mOf D I.n) θ s e hs he0 he1 (hO hn1) (mOf_pos D I.n hD hn1) hgood
        refine hl.mono (fun σ ⟨h, _⟩ => h.2.2 hn1) (fun σ ⟨h, _⟩ => ⟨h.2.1, h.1.h40⟩) (Inv16_of_44 s)
          (L31.gF_inv16 cx) (Inv16.const _) (Inv16.const _) (fun σ ⟨h, _⟩ => ?_) (fun _ _ => le_rfl) le_rfl le_rfl
        unfold L31.gF
        split_ifs with h1 h2 h2
        · linarith
        · exfalso; apply h2
          rcases h.2.2.2.2.2.2 with h3 | ⟨_, h3⟩
          · rw [h3] at h1; norm_num at h1
          · exact outOK_of I P q E 0 W σ h3
        · simp only [mul_zero]; norm_num
        · simp only [mul_zero]; norm_num
      · apply L31.PSHT.of_forall
        rintro σ0 ⟨hI, hle⟩
        exfalso; simp only [Ex.eval, hI.2.1] at hle; exact hn1 (by exact_mod_cast hle)
    · by_cases hn1 : 1 ≤ I.n
      · apply L31.PSHT.of_forall
        rintro σ0 ⟨hI, hle⟩
        exfalso; simp only [Ex.eval, hI.2.1] at hle; exact hle (by exact_mod_cast hn1)
      · refine (PSHT.st (fun σ0 hσ0 => ?_) (L31.gF_inv16 cx) (Inv16.const _)).mono (fun _ h => h)
          (fun _ h => h) (L31.gF_inv16 cx) (L31.gF_inv16 cx) (Inv16.const _) (Inv16.const _)
          (fun _ _ => le_rfl) (fun _ _ => le_rfl) (Nat.zero_le _) le_rfl
        refine (SHT.skip _).mono (fun _ h => h) ?_ le_rfl
        rintro σ rfl
        obtain ⟨⟨h18, h40, _⟩, _⟩ := hσ0
        refine ⟨⟨h18, h40⟩, ?_⟩
        have hOK : L31.OutOK cx σ := ⟨fun _ => 0, fun u hu => absurd hu (by show ¬ u < I.n; omega),
          fun i hi => absurd hi (by show ¬ i < I.n; omega)⟩
        unfold L31.gF; rw [if_pos hOK]; exact hg1
  exact hs1'.seq (hite.seq (L31.fin_psht cx hRoom))

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

set_option maxHeartbeats 2000000 in
theorem cbody_bound (n L : ℕ) (P : Program) (Bi t k M : ℕ) (hM : 64 ≤ M) (hn1 : n + 1 ≤ M) (hL : L ≤ M)
    (ht : t ≤ M) (hk : k ≤ M) (hP : 3 * P.length + 40 ≤ M) :
    CBODY n L P Bi t k ≤ M ^ 14 * (Bi + 1) := by
  have hn : n ≤ M := by omega
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = Bi + 1 := ⟨_, rfl⟩
  rw [← hYd]
  have hY : 1 ≤ Y := by omega
  have hM1 : 1 ≤ M := by omega
  have hp : ∀ k k', k + 1 = k' → 64 * (M ^ k * Y) ≤ M ^ k' * Y := fun k k' h => h ▸ L31.pw_step M Y k hM
  have hm : ∀ k, 1 ≤ k → M ≤ M ^ k * Y := fun k hk => L31.pw_M M Y k hM1 hY hk
  have hmo : ∀ k k', k ≤ k' → M ^ k * Y ≤ M ^ k' * Y := fun k k' h => L31.pw_mono M Y k k' hM1 h
  have hM1' : ∀ z, z ≤ M → z ≤ M ^ 1 := fun z h => by simpa using h
  have hc : ∀ z, z ≤ 64 → z ≤ M ^ 1 * Y := fun z h => by have := hm 1 le_rfl; omega
  have cR : ∀ x, x ≤ M → CRAND x ≤ M ^ 4 * Y := by
    intro x hx; unfold CRAND
    have := L31.fc_pow' M Y 1 1 3 x 1 (2 + 6) hM hY le_rfl le_rfl (hM1' _ hx) (by omega) (hc _ (by norm_num))
    have := hp 3 4 rfl; have := hm 3 (by norm_num); omega
  have cZB : CZB t k ≤ M ^ 5 * Y := by
    unfold CZB; have := cR t ht; have := cR k hk; have := hp 4 5 rfl; have := hm 4 (by norm_num); omega
  have cKEI : CKEI n ≤ M ^ 4 * Y := by
    unfold CKEI; rw [show KEC.cost = 12 from rfl, show KEZ.cost = 42 from rfl]
    have := L31.fc_pow' M Y 1 1 3 n 1 42 hM hY le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by norm_num))
    have := hp 3 4 rfl; have := hm 3 (by norm_num); omega
  have cKEU : CKEU n k ≤ M ^ 7 * Y := by
    unfold CKEU
    have := L31.fc_pow' M Y 1 4 6 k 1 _ hM hY le_rfl (by norm_num) (hM1' _ hk) (by omega) cKEI
    have := hp 6 7 rfl; have := hm 6 (by norm_num); omega
  have cWB : CWB n k ≤ M ^ 8 * Y := by
    unfold CWB; have := cR k hk; have := hmo 4 7 (by norm_num); have := hp 7 8 rfl
    have := hm 7 (by norm_num); omega
  have cKB : CKB n k ≤ M ^ 8 * Y := by
    unfold CKB; have := hp 7 8 rfl; have := hm 7 (by norm_num); omega
  have cFVB : CFVB L ≤ M ^ 4 * Y := by
    unfold CFVB; rw [show FCB.cost = 26 from rfl, show FEB.cost = 40 from rfl]
    have := L31.fc_pow' M Y 1 1 3 L 1 26 hM hY le_rfl le_rfl (hM1' _ hL) (by omega) (hc _ (by norm_num))
    have := L31.fc_pow' M Y 1 1 3 L 1 40 hM hY le_rfl le_rfl (hM1' _ hL) (by omega) (hc _ (by norm_num))
    have := hp 3 4 rfl; have := hm 3 (by norm_num); omega
  have cFIL : CFILTER n L ≤ M ^ 7 * Y := by
    unfold CFILTER
    have h1 := L31.fc_pow' M Y 2 1 4 (n * n + 1) 5 10 hM hY (by norm_num) le_rfl
      (by rw [pow_two]; nlinarith [Nat.mul_le_mul hn1 hn1]) (by omega) (hc _ (by norm_num))
    have h2 := L31.fc_pow' M Y 1 4 6 n 1 _ hM hY le_rfl (by norm_num) (hM1' _ hn) (by omega) cFVB
    have := hmo 4 6 (by norm_num); have := hp 6 7 rfl; have := hm 6 (by norm_num); omega
  have cPRE : CPRE n L ≤ M ^ 8 * Y := by
    unfold CPRE; have := hp 7 8 rfl; have := hm 7 (by norm_num); omega
  have cMEMB : CMEMB L ≤ M ^ 4 * Y := by
    unfold CMEMB; rw [show MB.cost = 30 from rfl, show MCHK.cost = 10 from rfl]
    have := L31.fc_pow' M Y 1 1 3 L 1 30 hM hY le_rfl le_rfl (hM1' _ hL) (by omega) (hc _ (by norm_num))
    have := hp 3 4 rfl; have := hm 3 (by norm_num); omega
  have cVB : CVB n L ≤ M ^ 7 * Y := by
    unfold CVB; rw [show EDGEB.cost = 56 from rfl]
    have h1 := L31.fc_pow' M Y 1 4 6 n 1 _ hM hY le_rfl (by norm_num) (hM1' _ hn) (by omega) cMEMB
    have h2 := L31.fc_pow' M Y 1 1 3 n 1 56 hM hY le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by norm_num))
    have h3 := L31.fc_pow' M Y 1 3 5 n 1 _ hM hY le_rfl (by norm_num) (hM1' _ hn) (by omega) h2
    have := hmo 5 6 (by norm_num); have := hp 6 7 rfl; have := hm 6 (by norm_num); omega
  have cVER : CVER n L ≤ M ^ 8 * Y := by
    unfold CVER; have := hp 7 8 rfl; have := hm 7 (by norm_num); omega
  have cPOST : CPOST n L ≤ M ^ 9 * Y := by
    unfold CPOST
    have := L31.fc_pow' M Y 1 1 3 n 1 12 hM hY le_rfl le_rfl (hM1' _ hn) (by omega) (hc _ (by norm_num))
    have := hmo 3 8 (by norm_num); have := hp 8 9 rfl; have := hm 8 (by norm_num); omega
  have cCALL : 3 + (3 * P.length + 40) * Y ≤ M ^ 2 * Y := by
    have : (3 * P.length + 40) * Y ≤ M ^ 1 * Y := Nat.mul_le_mul_right _ (by simpa using hP)
    have := hp 1 2 rfl; have := hm 1 le_rfl; omega
  have cTR : CTR n L P (Y - 1) t k ≤ M ^ 13 * Y := by
    unfold CTR
    have hY1 : Y - 1 + 1 = Y := by omega
    rw [hY1]
    have hs : Ex.size (.v 40) = 1 := rfl
    rw [hs]
    have h1 := L31.fc_pow' M Y 1 5 7 n 1 _ hM hY le_rfl (by norm_num) (hM1' _ hn) (by omega) cZB
    have h2 := L31.fc_pow' M Y 1 8 10 n 1 _ hM hY le_rfl (by norm_num) (hM1' _ hn) (by omega) cWB
    have h3 := L31.fc_pow' M Y 1 8 10 n 1 _ hM hY le_rfl (by norm_num) (hM1' _ hn) (by omega) cKB
    have := hmo 7 12 (by norm_num); have := hmo 10 12 (by norm_num); have := hmo 8 12 (by norm_num)
    have := hmo 9 12 (by norm_num); have := hmo 2 12 (by norm_num)
    have := hp 12 13 rfl; have := hm 12 (by norm_num); omega
  unfold CBODY
  have hY1 : Bi = Y - 1 := by omega
  rw [hY1]
  have hs : Ex.size (.v 44) + Ex.size (.c 0) + (Ex.size (.add (.v 43) (.v 42)) + 1) = 6 := rfl
  have := hp 13 14 rfl; have := hm 13 (by norm_num); omega

end KColoringFaster.ListBootstrap.SD

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

theorem cinits_le (D k n M2 : ℕ) (hkm : k * mOf D n ≤ M2 ^ 2) (h64 : 64 * M2 ^ 2 ≤ M2 ^ 3)
    (h2 : 64 ≤ M2 ^ 2) :
    CINITS D k n ≤ M2 ^ 3 := by
  unfold CINITS forCost
  have : k * mOf D n * (Ex.size (.mul (.c 2) (.v 62)) + 1 + 4 + (1 + (Ex.size (.mul (.c (k : ℤ)) (.v 61)) + 2)) + 2)
      ≤ M2 ^ 2 * 20 := Nat.mul_le_mul hkm (by simp [Ex.size])
  simp only [Ex.size, E63, E64, E43, EM, EN] at this ⊢; omega

set_option maxHeartbeats 2000000 in
theorem seed_cost (I : ListInstance) (P : Program) (q : Polynomial ℕ) (E d C D t k Bi M M2 : ℕ)
    (hM : M = 4 * bitSize (encList I) + (3 * P.length + C + d + 200)) (hM2 : M2 = M + t + k + D) (hD : 1 ≤ D) :
    proCost (encList I).length + 3 + CSEED I P d C D t k Bi + emCost (encList I).length ≤
      (NOf D k I.n + 1) * (8 * M2 ^ (d + 31) * (Bi + 1)) ∧
    0 + (NOf D k I.n * (I.n * (t + k) + I.n * k + Bi) + 0) ≤
      (NOf D k I.n + 1) * (8 * M2 ^ (d + 31) * (Bi + 1)) := by
  let cx : L31.Ctx := ⟨I, P, q, E, 4 * (encList I).length, 0⟩
  obtain ⟨h1, -⟩ := L31.cost_bound cx d C 1 Bi M hM rfl le_rfl
  have hb : (encList I).length ≤ bitSize (encList I) := length_le_bitSize _
  have hnL : 1 + I.n * I.n ≤ (encList I).length := xnn_le_len I
  have hnn : I.n ≤ I.n * I.n := Nat.le_mul_self _
  set L := (encList I).length with hL
  set b := bitSize (encList I) with hbd
  set N := NOf D k I.n with hN
  set n := I.n with hn
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = Bi + 1 := ⟨_, rfl⟩
  have hY : 1 ≤ Y := by omega
  have hM64 : 64 ≤ M2 := by omega
  have hMM : M ≤ M2 := by omega
  have hM1 : 1 ≤ M2 := by omega
  set e := d + 31 with he
  have hpowM : M ^ e ≤ M2 ^ e := Nat.pow_le_pow_left hMM _
  have hP14 : M2 ^ 14 ≤ M2 ^ e := Nat.pow_le_pow_right hM1 (by omega)
  have hP2 : M2 ^ 2 ≤ M2 ^ e := Nat.pow_le_pow_right hM1 (by omega)
  have hP3 : M2 ^ 3 ≤ M2 ^ e := Nat.pow_le_pow_right hM1 (by omega)
  have hM2sq : M2 * M2 = M2 ^ 2 := by ring
  have hM3 : M2 ^ 2 * M2 = M2 ^ 3 := by ring
  have h64 : 64 * M2 ^ 2 ≤ M2 ^ 3 := by rw [← hM3]; nlinarith
  have hcb := cbody_bound n L P Bi t k M2 hM64 (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [← hYd] at hcb

  have hfc : forCost N (Ex.size (.v 41)) (CBODY n L P Bi t k) ≤ 8 + N * (M2 ^ e * Y + 10) := by
    unfold forCost
    have : N * (CBODY n L P Bi t k + 4 + (1 + (Ex.size (.v 41) + 2)) + 2) ≤ N * (M2 ^ e * Y + 10) := by
      apply Nat.mul_le_mul_left
      have : M2 ^ 14 * Y ≤ M2 ^ e * Y := Nat.mul_le_mul_right _ hP14
      simp only [Ex.size]; omega
    simp only [Ex.size] at this ⊢; omega

  have hkm : k * mOf D n ≤ M2 ^ 2 := by
    have := mOf_le D n hD
    rw [← hM2sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hci : CINITS D k n ≤ M2 ^ 3 := cinits_le D k n M2 hkm h64 (by nlinarith)
  have hY1 : M2 ^ e ≤ M2 ^ e * Y := Nat.le_mul_of_pos_right _ (by omega)
  have hA : M ^ e * (Bi + 1) ≤ M2 ^ e * Y := by rw [← hYd]; exact Nat.mul_le_mul_right _ hpowM
  have key1 : proCost L + 3 + L31.CSETUP L b d (C * (b + 1) ^ d) + L31.FIN.cost + emCost L ≤ M2 ^ e * Y := by
    have h1' : proCost L + 3 + (L31.CSETUP L b d (C * (b + 1) ^ d) + L31.INIT.cost + ((Ex.size (.c 1) +
        Ex.size (.v 40) + ((if 1 ≤ n then forCost n (Ex.size (.v 40)) (L31.VBc cx Bi) else 0) +
          (if 1 ≤ n then 0 else L31.BFc cx) + 2)) + L31.FIN.cost)) + emCost L ≤ M ^ e * (Bi + 1) := h1
    clear_value L b N n e
    generalize L31.CSETUP L b d (C * (b + 1) ^ d) = X1 at *
    generalize (if 1 ≤ n then forCost n (Ex.size (.v 40)) (L31.VBc cx Bi) else 0) = X2 at *
    generalize (if 1 ≤ n then 0 else L31.BFc cx) = X3 at *
    generalize M ^ e * (Bi + 1) = X4 at *
    omega
  have hNY : N * (M2 ^ e * Y + 10) ≤ N * (2 * (M2 ^ e * Y)) := Nat.mul_le_mul_left _ (by
    have : 64 ≤ M2 ^ e := le_trans hM64 (by
      calc M2 = M2 ^ 1 := (pow_one _).symm
        _ ≤ M2 ^ e := Nat.pow_le_pow_right hM1 (by omega))
    have : M2 ^ e ≤ M2 ^ e * Y := hY1
    omega)
  have hfin : (N + 1) * (8 * M2 ^ e * Y) = 8 * (M2 ^ e * Y) + N * (8 * (M2 ^ e * Y)) := by ring
  have hNle : N * (2 * (M2 ^ e * Y)) ≤ N * (8 * (M2 ^ e * Y)) := Nat.mul_le_mul_left _ (by omega)
  rw [← hYd]
  refine ⟨?_, ?_⟩
  · show proCost L + 3 + ((L31.CSETUP L b d (C * (b + 1) ^ d) + CINITS D k n) +
      ((Ex.size (.c 1) + Ex.size (.v 40) + (forCost N (Ex.size (.v 41)) (CBODY n L P Bi t k) + 0 + 2)) +
        L31.FIN.cost)) + emCost L ≤ (N + 1) * (8 * M2 ^ e * Y)
    rw [hfin]
    have h3 : M2 ^ 3 ≤ M2 ^ e * Y := le_trans hP3 hY1
    have hci' := hci
    simp only [Ex.size] at hfc ⊢
    clear_value L b N n e
    generalize L31.CSETUP L b d (C * (b + 1) ^ d) = X1 at *
    generalize forCost N 1 (CBODY n L P Bi t k) = X2 at *
    generalize N * (M2 ^ e * Y + 10) = X3 at *
    generalize N * (2 * (M2 ^ e * Y)) = X4 at *
    generalize N * (8 * (M2 ^ e * Y)) = X5 at *
    generalize M2 ^ e * Y = X6 at *
    generalize CINITS D k n = X7 at *
    generalize M2 ^ 3 = X8 at *
    omega
  · show 0 + (N * (n * (t + k) + n * k + Bi) + 0) ≤ (N + 1) * (8 * M2 ^ e * Y)
    rw [hfin]
    have hX : n * (t + k) + n * k + Bi ≤ 8 * (M2 ^ e * Y) := by
      have h3 : n * (t + k) + n * k ≤ M2 * M2 + M2 * M2 := by
        have : t + k ≤ M2 := by omega
        have : n ≤ M2 := by omega
        exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (Nat.mul_le_mul (by omega) (by omega))
      have : M2 ^ 2 ≤ M2 ^ e * Y := le_trans hP2 hY1
      have : Bi ≤ M2 ^ e * Y := by
        have : Y ≤ M2 ^ e * Y := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
        omega
      rw [hM2sq] at h3; omega
    have := Nat.mul_le_mul_left N hX
    omega

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

theorem N_bound (D k n : ℕ) (hD : 1 ≤ D) : NOf D k n + 1 ≤ 2 ^ ((k + 1) * n + 3) := by
  unfold NOf
  have hm := mOf_le D n hD
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ (k * mOf D n) ≤ 2 ^ (k * n) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hm)
  have h3 : 4 * (n + 1) * 2 ^ (k * mOf D n) ≤ 4 * 2 ^ n * 2 ^ (k * n) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
  have h4 : 2 ^ ((k + 1) * n + 3) = 8 * (2 ^ n * 2 ^ (k * n)) := by
    rw [show (k + 1) * n + 3 = n + k * n + 3 by ring, pow_add, pow_add]; ring
  have h5 : 1 ≤ 2 ^ n * 2 ^ (k * n) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [h4]; nlinarith

set_option maxHeartbeats 2000000 in
theorem seed_room (I : ListInstance) (P : Program) (q : Polynomial ℕ) (E D k t W : ℕ) (hD : 1 ≤ D)
    (hDt : D ≤ t) (hW : W = L31.WOf E (bitSize (encList I)) (CPof P) (k + t + 4)) :
    4 * (2 ^ E + (16 * (encList I).length + 64 + 4 * (encList I).length + 2) +
      (NOf D k I.n + 1) * (2 ^ E + (encList I).length + CPof P + 1) + CPof P) +
      4 * (encList I).length + 2 ^ E + 400 < 2 ^ W ∧
    2 ^ (t + 1) + 2 < 2 ^ W ∧ 2 ^ (k + 1) + 2 < 2 ^ W ∧
    4 * NOf D k I.n + 32 * (encList I).length + D + k + 200 < 2 ^ W ∧
    L31.Room ⟨I, P, q, E, 0, W⟩ ∧ growL proPre (2 ^ (bitSize (encList I) + 8)) < 2 ^ W ∧
    bitSize (encList I) ≤ W ∧ E + bitSize (encList I) + CPof P + 10 ≤ W := by
  have hLb : (encList I).length ≤ bitSize (encList I) := length_le_bitSize _
  have hnL : 1 + I.n * I.n ≤ (encList I).length := xnn_le_len I
  have hnn : I.n ≤ I.n * I.n := Nat.le_mul_self _
  obtain ⟨b, hb⟩ : ∃ b, b = bitSize (encList I) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (encList I).length := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = I.n := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = NOf D k I.n := ⟨_, rfl⟩
  obtain ⟨CP, hCP⟩ : ∃ CP, CP = CPof P := ⟨_, rfl⟩
  have hNb := N_bound D k I.n hD
  rw [← hb] at hLb hW ⊢; rw [← hL] at hLb hnL ⊢; rw [← hN] at hNb ⊢; rw [← hn] at hnL hnn hNb
  rw [← hCP] at hW ⊢
  have hRoom_def : L31.Room ⟨I, P, q, E, 0, W⟩ ↔
      4 * (2 ^ E + (16 * L + 64 + L + L + 2) + (L + 1) * (0 + 1) * (2 ^ E + L + CP + 1) + CP) + 4 * L + 200
        < 2 ^ W := by
    unfold L31.Room; rw [hL, hCP]; rfl
  rw [hRoom_def]
  obtain ⟨U, hU⟩ : ∃ U, U = b + CP + 1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ E := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 2 ^ U := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 ^ ((k + t + 4) * (b + 1)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2 ^ ((b + 8) * 2 ^ 55) := ⟨_, rfl⟩
  rw [← hA]
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_two_pow
  have hV1 : 1 ≤ V := hV ▸ Nat.one_le_two_pow
  have hZ1 : 1 ≤ Z := hZ ▸ Nat.one_le_two_pow
  have hG1 : 1 ≤ G := hG ▸ Nat.one_le_two_pow
  have hUV : U < V := hV ▸ Nat.lt_two_pow_self
  have h2W : 2 ^ W = A * V * V * V * (2 ^ 30 * G * Z) := by
    rw [hW, hA, hV, hG, hZ, L31.WOf, ← hU]
    rw [show E + 3 * U + 30 + (b + 8) * 2 ^ 55 + (k + t + 4) * (b + 1) =
      E + U + U + U + (30 + (b + 8) * 2 ^ 55 + (k + t + 4) * (b + 1)) by ring]
    simp only [pow_add]

  have hnb : n ≤ b := by nlinarith
  have hNZ : N + 1 ≤ Z := by
    refine hNb.trans (hZ ▸ Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith
  have htZ : 2 ^ (t + 1) ≤ Z := hZ ▸ Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hkZ : 2 ^ (k + 1) ≤ Z := hZ ▸ Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have ht2 : t + 1 < 2 ^ (t + 1) := Nat.lt_two_pow_self
  have hk2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = A * V := ⟨_, rfl⟩
  have hAQ : A ≤ Q := hQ ▸ Nat.le_mul_of_pos_right _ hV1
  have hVQ : V ≤ Q := hQ ▸ Nat.le_mul_of_pos_left _ hA1
  have hST : A + L + CP + 1 ≤ 2 * Q := by
    have : (A - 1) * (V - 1) + A + V ≤ A * V + 1 := by
      rcases A with _ | A; · omega
      rcases V with _ | V; · omega
      simp; ring_nf; omega
    omega
  have hNS : (N + 1) * (A + L + CP + 1) ≤ Z * (2 * Q) := Nat.mul_le_mul hNZ hST
  have hLS : (L + 1) * (0 + 1) * (A + L + CP + 1) ≤ V * (2 * Q) := by
    rw [show (L + 1) * (0 + 1) = L + 1 by ring]; exact Nat.mul_le_mul (by omega) hST
  have hZQ : Z ≤ Z * Q := Nat.le_mul_of_pos_right _ (by omega)
  have hQZ : Q ≤ Z * Q := Nat.le_mul_of_pos_left _ hZ1
  have hQV : Q ≤ Q * V := Nat.le_mul_of_pos_right _ hV1
  have h2W' : 2 ^ W = 2 ^ 30 * (Z * Q) * V * V * G := by rw [h2W, hQ]; ring
  have hX : 2 ^ 30 * (Z * Q) ≤ 2 ^ W := by
    rw [h2W']
    have : 1 ≤ V * V * G := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 2 ^ 30 * (Z * Q) = 2 ^ 30 * (Z * Q) * 1 := by ring
      _ ≤ 2 ^ 30 * (Z * Q) * (V * V * G) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have hX2 : 2 ^ 30 * (Q * V) ≤ 2 ^ W := by
    rw [h2W']
    have : 1 ≤ Z * V * G := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 2 ^ 30 * (Q * V) = 2 ^ 30 * (Q * V) * 1 := by ring
      _ ≤ 2 ^ 30 * (Q * V) * (Z * V * G) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have hVQV : V * (2 * Q) = 2 * (Q * V) := by ring
  have hZ2 : Z * (2 * Q) = 2 * (Z * Q) := by ring
  have hbV : b < V := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · have h := growL_le_pow proPre (2 ^ (b + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at h
    refine lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) ?_)
    rw [hW, L31.WOf]; omega
  · rw [hW, L31.WOf]; omega
  · rw [hW, L31.WOf]; omega

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

theorem rho_pow (k : ℕ) (ε : ℝ) (hε : 0 < ε) : (2 : ℝ) ^ k ≤ (1 + ε) ^ (⌈(2 : ℝ) ^ k / ε⌉₊ + 1) := by
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ ε by linarith) (⌈(2 : ℝ) ^ k / ε⌉₊ + 1)
  have h2 : (2 : ℝ) ^ k / ε ≤ ⌈(2 : ℝ) ^ k / ε⌉₊ := Nat.le_ceil _
  have h3 : (2 : ℝ) ^ k ≤ (⌈(2 : ℝ) ^ k / ε⌉₊ : ℝ) * ε := by
    rw [div_le_iff₀ hε] at h2; exact h2
  push_cast at h1
  nlinarith

theorem mOf_mul (D n : ℕ) (hD : 1 ≤ D) : n ≤ mOf D n * D := by
  unfold mOf
  have h1 := Nat.div_add_mod (n + D - 1) D
  have h2 := Nat.mod_lt (n + D - 1) (show 0 < D by omega)
  rw [Nat.mul_comm]; omega

theorem mOf_sub (D n : ℕ) (hD : 1 ≤ D) : (mOf D n - 1) * D ≤ n := by
  unfold mOf
  have h := Nat.div_mul_le_self (n + D - 1) D
  rcases Nat.eq_zero_or_pos ((n + D - 1) / D) with h0 | h0
  · rw [h0]; simp
  · rw [Nat.sub_mul, one_mul]; omega

theorem pow_km (k D n : ℕ) (ρ : ℝ) (hρ : 1 ≤ ρ) (hρD : (2 : ℝ) ^ k ≤ ρ ^ D) (hD : 1 ≤ D) :
    (2 : ℝ) ^ (k * mOf D n) ≤ 2 ^ k * ρ ^ n := by
  rcases Nat.eq_zero_or_pos (mOf D n) with h0 | h0
  · rw [h0, mul_zero, pow_zero]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ ρ ^ n := one_le_pow₀ hρ
    nlinarith
  · have e : k * mOf D n = k + k * (mOf D n - 1) := by
      rw [show k + k * (mOf D n - 1) = k * (1 + (mOf D n - 1)) by ring]; congr 1; omega
    rw [e, pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc (2 : ℝ) ^ (k * (mOf D n - 1)) = ((2 : ℝ) ^ k) ^ (mOf D n - 1) := by rw [pow_mul]
      _ ≤ (ρ ^ D) ^ (mOf D n - 1) := pow_le_pow_left₀ (by positivity) hρD _
      _ = ρ ^ ((mOf D n - 1) * D) := by rw [← pow_mul, mul_comm]
      _ ≤ ρ ^ n := pow_le_pow_right₀ hρ (mOf_sub D n hD)

theorem rN_le (k D n : ℕ) (hn : 1 ≤ n) :
    (1 - (1 - Real.exp (-(1 * (n : ℝ)))) / 2 ^ (k * mOf D n) / 2) ^ NOf D k n ≤ Real.exp (-(1 * (n : ℝ))) := by
  set e := Real.exp (-(1 * (n : ℝ))) with he
  set X : ℝ := 2 ^ (k * mOf D n) with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have he1 : e ≤ 1 / 2 := by
    have h1 : e ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg] at h1
    calc e ≤ (Real.exp 1)⁻¹ := h1
      _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 2 := by norm_num
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  set p0 := (1 - e) / X / 2 with hp0
  have hp00 : 0 ≤ p0 := div_nonneg (div_nonneg (by linarith) (by linarith)) (by norm_num)
  have hp01 : p0 ≤ 1 := by
    rw [hp0, div_div, div_le_one (by positivity)]; nlinarith
  have h1 : (1 - p0) ^ NOf D k n ≤ Real.exp (-p0) ^ NOf D k n :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p0)]) _
  rw [← Real.exp_nat_mul] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hN : (NOf D k n : ℝ) = 4 * ((n : ℝ) + 1) * X := by rw [NOf, hX]; push_cast; ring
  rw [hN, hp0]
  have : (4 * ((n : ℝ) + 1) * X) * (-((1 - e) / X / 2)) = -(2 * ((n : ℝ) + 1) * (1 - e)) := by
    field_simp; ring
  rw [this]
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

theorem one_sub_pow_le (θ : ℝ) (Δ : ℕ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (1 - θ) ^ Δ * (1 + θ * Δ) ≤ 1 := by
  have a := one_add_mul_le_pow (show (-2 : ℝ) ≤ θ by linarith) Δ
  have b : (1 - θ) ^ Δ * (1 + θ) ^ Δ ≤ 1 := by
    rw [← mul_pow]; apply pow_le_one₀ (by nlinarith) (by nlinarith)
  have c : 0 ≤ (1 - θ) ^ Δ := pow_nonneg (by linarith) _
  calc (1 - θ) ^ Δ * (1 + θ * Δ) = (1 - θ) ^ Δ * (1 + Δ * θ) := by ring
    _ ≤ (1 - θ) ^ Δ * (1 + θ) ^ Δ := mul_le_mul_of_nonneg_left a c
    _ ≤ 1 := b

theorem good_num (I : ListInstance) (k D t Δ₁ : ℕ) (w : Fin I.n → ℕ) (hD : 1 ≤ D) (ht : t = 6 * D)
    (hΔ : Δ₁ = 6 * D * 2 ^ t) (hbad : (badCount k Δ₁ I w : ℝ) ≤ 1 / (6 * D) * I.n) :
    1 / 2 ^ t * I.n + badCount k Δ₁ I w + ∑ u ∈ GG I k Δ₁ w, (1 - 1 / 2 ^ t) ^ (TG I k Δ₁ w u).card
      ≤ (mOf D I.n : ℝ) / 2 := by
  set θ : ℝ := 1 / 2 ^ t with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hD6 : (0 : ℝ) < 6 * D := by linarith
  have hn0 : (0 : ℝ) ≤ I.n := by positivity

  have h2t : (6 * D : ℝ) ≤ 2 ^ t := by
    have : t < 2 ^ t := Nat.lt_two_pow_self
    have : (t : ℝ) < 2 ^ t := by exact_mod_cast this
    have e : (t : ℝ) = 6 * D := by rw [ht]; push_cast; ring
    linarith
  have hA : θ * I.n ≤ 1 / (6 * D) * I.n := by
    apply mul_le_mul_of_nonneg_right _ hn0
    rw [hθ]; exact one_div_le_one_div_of_le hD6 h2t

  have hterm : ∀ u ∈ GG I k Δ₁ w, (1 - θ) ^ (TG I k Δ₁ w u).card ≤ (1 - θ) ^ Δ₁ := by
    intro u hu
    have hg : GoodN I k Δ₁ w u := (Finset.mem_filter.mp hu).2
    exact pow_le_pow_of_le_one (by linarith) (by linarith) (TG_spec I k Δ₁ w u hg).2.le
  have hcard : ((GG I k Δ₁ w).card : ℝ) ≤ I.n := by
    have : (GG I k Δ₁ w).card ≤ I.n := by
      unfold GG; exact (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have hθΔ : θ * Δ₁ = 6 * D := by
    rw [hθ, hΔ]; push_cast; field_simp
  have hpow : (1 - θ) ^ Δ₁ ≤ 1 / (6 * D) := by
    have := one_sub_pow_le θ Δ₁ hθ0 hθ1
    rw [hθΔ] at this
    rw [le_div_iff₀ hD6]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 - θ by linarith) Δ₁]
  have hB : ∑ u ∈ GG I k Δ₁ w, (1 - θ) ^ (TG I k Δ₁ w u).card ≤ 1 / (6 * D) * I.n := by
    calc ∑ u ∈ GG I k Δ₁ w, (1 - θ) ^ (TG I k Δ₁ w u).card ≤ ∑ u ∈ GG I k Δ₁ w, (1 - θ) ^ Δ₁ :=
          Finset.sum_le_sum hterm
      _ = (GG I k Δ₁ w).card * (1 - θ) ^ Δ₁ := by simp
      _ ≤ I.n * (1 / (6 * D)) := mul_le_mul hcard hpow (pow_nonneg (by linarith) _) hn0
      _ = _ := by ring
  have hm : (I.n : ℝ) ≤ mOf D I.n * D := by exact_mod_cast mOf_mul D I.n hD
  have hfin : 1 / (6 * (D : ℝ)) * I.n * 3 ≤ (mOf D I.n : ℝ) / 2 := by
    rw [show 1 / (6 * (D : ℝ)) * I.n * 3 = I.n / (2 * D) by field_simp; ring]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  linarith

end KColoringFaster.ListBootstrap.SD
end

section
open Classical
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.SD
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc KColoringFaster.ListBootstrap.XL

theorem L3_of (I : ListInstance) (hn : 1 ≤ I.n) : 3 ≤ (encList I).length := by
  have h := xoffN_le_len I I.n le_rfl
  have : I.n ≤ ∑ u ∈ Finset.range I.n, (1 + szN I u) := by
    calc I.n = ∑ u ∈ Finset.range I.n, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun u _ => by omega
  unfold offN at h; nlinarith

theorem oracleF_of (I : ListInstance) (P : Program) (p q : Polynomial ℕ) (k E : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hP : ∀ J : ListInstance, MaxListLE (k - 1) J →
      AllRunsBounded P q (encList J) (budget p (encList J) (a ^ J.n)) ∧
      ((∃ y, IsColoringOutput J y) → 1 - expErr 1 J.n ≤
        coinFrac P (encList J) (budget p (encList J) (a ^ J.n)) (IsColoringOutput J)))
    (hE : q.eval 1 * (bitSize (encList I) + 1) ^ q.natDegree ≤ E) :
    OracleF I P q E (budget p (encList I) (a ^ I.n)) k (expErr 1 I.n) := by
  intro K hK
  obtain ⟨hR, hY⟩ := hP (fInst I K) hK
  refine ⟨budget p (encList (fInst I K)) (a ^ I.n), L31.budget_mono p _ _ _ (by positivity)
    (bitSize_fInst_le I K), hR, hY, ?_⟩
  calc q.eval (bitSize (encList (fInst I K))) ≤ q.eval (bitSize (encList I)) := peval_mono q (bitSize_fInst_le I K)
    _ ≤ q.eval 1 * (bitSize (encList I) + 1) ^ q.natDegree := L31.eval_le_one_mul q _
    _ ≤ E := hE

theorem budget_bound (b n k d K0 Bi N M2 : ℕ) (p : Polynomial ℕ) (a ρ : ℝ) (ha : 1 ≤ a) (hρ : 1 ≤ ρ)
    (hnb : n ≤ b) (hBi : (Bi : ℝ) < ((p.eval b : ℕ) : ℝ) * a ^ n + 1)
    (hN : (N : ℝ) + 1 ≤ 5 * ((n : ℝ) + 1) * (2 ^ k * ρ ^ n)) (hM2 : M2 = 4 * b + K0) :
    (((N + 1) * (8 * M2 ^ (d + 31) * (Bi + 1)) : ℕ) : ℝ) ≤
      ((Polynomial.C (40 * 2 ^ k) * (Polynomial.X + 1) *
        (Polynomial.C 4 * Polynomial.X + Polynomial.C K0) ^ (d + 31) * (p + 2)).eval b : ℕ) * (a * ρ) ^ n := by
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  push_cast
  rw [hM2]; push_cast
  have han : (1 : ℝ) ≤ a ^ n := one_le_pow₀ ha
  have hρn : (1 : ℝ) ≤ ρ ^ n := one_le_pow₀ hρ
  have hpb : (0 : ℝ) ≤ ((p.eval b : ℕ) : ℝ) := by positivity
  have hB1 : (Bi : ℝ) + 1 ≤ (((p.eval b : ℕ) : ℝ) + 2) * a ^ n := by nlinarith
  have hnb' : (n : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnb 1
  set X : ℝ := (4 * (b : ℝ) + K0) ^ (d + 31) with hX
  have hX0 : 0 ≤ X := by positivity
  have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
  have hBi0 : (0 : ℝ) ≤ (Bi : ℝ) + 1 := by positivity
  calc ((N : ℝ) + 1) * (8 * X * ((Bi : ℝ) + 1))
      ≤ (5 * ((n : ℝ) + 1) * (2 ^ k * ρ ^ n)) * (8 * X * ((((p.eval b : ℕ) : ℝ) + 2) * a ^ n)) := by
        apply mul_le_mul hN _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left hB1 (by positivity)
    _ ≤ (5 * ((b : ℝ) + 1) * (2 ^ k * ρ ^ n)) * (8 * X * ((((p.eval b : ℕ) : ℝ) + 2) * a ^ n)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = 40 * 2 ^ k * ((b : ℝ) + 1) * X * (((p.eval b : ℕ) : ℝ) + 2) * (a * ρ) ^ n := by rw [mul_pow]; ring

theorem N_real (k D n : ℕ) (ρ : ℝ) (h : (2 : ℝ) ^ (k * mOf D n) ≤ 2 ^ k * ρ ^ n) :
    (NOf D k n : ℝ) + 1 ≤ 5 * ((n : ℝ) + 1) * (2 ^ k * ρ ^ n) := by
  have hNr : (NOf D k n : ℝ) = 4 * ((n : ℝ) + 1) * 2 ^ (k * mOf D n) := by
    unfold NOf; push_cast; ring
  have hX : (1 : ℝ) ≤ 2 ^ (k * mOf D n) := one_le_pow₀ (by norm_num)
  have hn : (0 : ℝ) ≤ n := by positivity
  rw [hNr]
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * 2 ^ (k * mOf D n) := by nlinarith
  have h2 : ((n : ℝ) + 1) * 2 ^ (k * mOf D n) ≤ ((n : ℝ) + 1) * (2 ^ k * ρ ^ n) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  nlinarith

set_option maxHeartbeats 4000000 in
theorem seed_core_proof (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha1 : 1 ≤ a) (ha2 : a < 2) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ Δ₁ : ℕ, ∃ CS : ℝ, CS < 2 ∧ ∃ c : ℝ, 0 < c ∧
      (RandFinds encList ListInstance.n (MaxListLE (k - 1)) IsColoringOutput
          (fun I => a ^ I.n) (expErr 1) →
        ∃ (P : Program) (p q : Polynomial ℕ), ∀ I : ListInstance, MaxListLE k I →
          AllRunsBounded P q (encList I) (budget p (encList I) (CS ^ I.n)) ∧
          ∀ w : Fin I.n → ℕ, IsListColoring I w → (badCount k Δ₁ I w : ℝ) ≤ β₀ * I.n →
            1 - expErr c I.n ≤
              coinFrac P (encList I) (budget p (encList I) (CS ^ I.n)) (IsColoringOutput I)) := by
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = (2 - a) / (2 * a) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; apply div_pos <;> linarith
  obtain ⟨D, hDd⟩ : ∃ D, D = ⌈(2 : ℝ) ^ k / ε⌉₊ + 1 := ⟨_, rfl⟩
  have hD : 1 ≤ D := by omega
  have hρD : (2 : ℝ) ^ k ≤ (1 + ε) ^ D := by rw [hDd]; exact rho_pow k ε hε
  obtain ⟨t, ht⟩ : ∃ t, t = 6 * D := ⟨_, rfl⟩
  obtain ⟨Δ₁, hΔ⟩ : ∃ Δ₁, Δ₁ = 6 * D * 2 ^ t := ⟨_, rfl⟩
  have hCS : a * (1 + ε) = (a + 2) / 2 := by rw [hεd]; field_simp; ring
  have hD0 : (0 : ℝ) < 6 * D := by have : (1 : ℝ) ≤ D := by exact_mod_cast hD
                                   linarith
  refine ⟨1 / (6 * D), by positivity, Δ₁, (a + 2) / 2, by linarith, 1, one_pos, fun hRF => ?_⟩
  obtain ⟨P, p, q, hP⟩ := hRF
  obtain ⟨d, hd⟩ : ∃ d, d = q.natDegree := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C, C = q.eval 1 + 1 := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = 3 * P.length + C + d + 200 + t + k + D := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = k + t + 4 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : Polynomial ℕ, p' = Polynomial.C (40 * 2 ^ k) * (Polynomial.X + 1) *
      (Polynomial.C 4 * Polynomial.X + Polynomial.C K0) ^ (d + 31) * (p + 2) := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q' : Polynomial ℕ,
      q' = Polynomial.C C * (Polynomial.X + 1) ^ d + 3 * (Polynomial.X + Polynomial.C (CPof P + 1)) + 30 +
        (Polynomial.X + 8) * Polynomial.C (2 ^ 55) + Polynomial.C n0 * (Polynomial.X + 1) := ⟨_, rfl⟩
  refine ⟨(mainP (SEED d C D t k P).code).compile 0, p', q', fun I hI => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, b = bitSize (encList I) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = C * (b + 1) ^ d := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = L31.WOf E b (CPof P) n0 := ⟨_, rfl⟩
  obtain ⟨ST, hST⟩ : ∃ ST, ST = 2 ^ E + (encList I).length + CPof P + 1 := ⟨_, rfl⟩
  obtain ⟨Bi, hBi⟩ : ∃ Bi, Bi = budget p (encList I) (a ^ I.n) := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = budget p' (encList I) (((a + 2) / 2) ^ I.n) := ⟨_, rfl⟩
  rw [← hBd]
  have hroom := seed_room I P q E D k t W hD (by omega) (by rw [hW, hb, hn0])
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8⟩ := hroom
  rw [← hb] at hR6 hR7 hR8
  have hLb : (encList I).length ≤ b := hb ▸ length_le_bitSize _
  have hnL : 1 + I.n * I.n ≤ (encList I).length := xnn_le_len I
  have hnn : I.n ≤ I.n * I.n := Nat.le_mul_self _
  have hL1 : 1 ≤ (encList I).length := by omega
  have hnb : I.n ≤ b := by omega
  have hO : 1 ≤ I.n → OracleF I P q E Bi k (expErr 1 I.n) := fun _ => by
    rw [hBi]
    refine oracleF_of I P p q k E a ha1 (fun J hJ => hP J hJ) ?_
    rw [← hb, hE, hCd, ← hd]; exact Nat.mul_le_mul_right _ (by omega)
  have hTH : 1 ≤ I.n → TH I P q E W (16 * (encList I).length + 64)
      (16 * (encList I).length + 64 + (encList I).length)
      (16 * (encList I).length + 64 + 2 * (encList I).length + 2)
      (16 * (encList I).length + 64 + 3 * (encList I).length + 2)
      (16 * (encList I).length + 64 + 4 * (encList I).length + 2) ST (NOf D k I.n) Bi t k := by
    intro hn1
    have hL3 := L3_of I hn1
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, hR2, hR3, hn1, hk, fun u hu => ?_⟩
    · rw [hST]; exact hR1
    · unfold szN; rw [LN_of_lt I u hu]; exact hI _
  have he0 : 0 ≤ expErr 1 I.n := (Real.exp_pos _).le
  have he1 : expErr 1 I.n ≤ 1 := by
    unfold expErr; apply Real.exp_le_one_iff.mpr
    have : (0 : ℝ) ≤ I.n := by positivity
    linarith

  obtain ⟨M, hM⟩ : ∃ M, M = 4 * bitSize (encList I) + (3 * P.length + C + d + 200) := ⟨_, rfl⟩
  obtain ⟨hc1, hc2⟩ := seed_cost I P q E d C D t k Bi M (M + t + k + D) hM rfl hD
  have hbb : (((NOf D k I.n + 1) * (8 * (M + t + k + D) ^ (d + 31) * (Bi + 1)) : ℕ) : ℝ) ≤
      (p'.eval b : ℕ) * ((a + 2) / 2) ^ I.n := by
    rw [hp', ← hCS]
    refine budget_bound b I.n k d K0 Bi (NOf D k I.n) (M + t + k + D) p a (1 + ε) ha1 (by linarith)
      hnb ?_ ?_ (by rw [hM, hK0, ← hb]; ring)
    · rw [hBi, budget, ← hb]; exact Nat.ceil_lt_add_one (by positivity)
    · exact N_real k D I.n (1 + ε) (pow_km k D I.n (1 + ε) (by linarith) hρD hD)
  have hBB : (NOf D k I.n + 1) * (8 * (M + t + k + D) ^ (d + 31) * (Bi + 1)) ≤ B := by
    rw [hBd, budget, ← hb]
    exact_mod_cast hbb.trans (Nat.le_ceil _)
  have hqW : W ≤ q'.eval b := by
    rw [hW, hq', L31.WOf, hE]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    omega
  have main : ∀ (s θ : ℝ) (w : Fin I.n → ℕ), 0 ≤ s → s ≤ 1 →
      (s = 0 ∨ (IsListColoring I w ∧ θ = 1 / 2 ^ t ∧
        θ * I.n + badCount k Δ₁ I w + ∑ u ∈ GG I k Δ₁ w, (1 - θ) ^ (TG I k Δ₁ w u).card ≤ mOf D I.n / 2)) →
      AllRunsBounded ((mainP (SEED d C D t k P).code).compile 0) q' (encList I) B ∧
      s * (1 - (1 - (1 - expErr 1 I.n) / 2 ^ (k * mOf D I.n) / 2) ^ NOf D k I.n) ≤
        coinFrac ((mainP (SEED d C D t k P).code).compile 0) (encList I) B (IsColoringOutput I) := by
    intro s θ w hs hs1 hgood
    have hS := seed_psht I P q E W ST d C D t k Bi Δ₁ w θ s (expErr 1 I.n) (by omega) hD (by rw [hE, hb])
      (by rw [← hb, ← hE]; exact hR8) hST hR4 hR5 hTH hO hs hs1 he0 he1 hgood
    exact top_PT (SEED d C D t k P) (encList I) W _ _ (encList I).length B (IsColoringOutput I) _ q' hL1
      (by rw [← hb]; exact hR6) hS (hc1.trans hBB) (hc2.trans hBB) (by rw [← hb]; exact hR7) (by rw [← hb]; exact hqW)
  refine ⟨(main 0 0 (fun _ => 0) le_rfl zero_le_one (Or.inl rfl)).1, fun w hw hbad => ?_⟩
  by_cases hn : 1 ≤ I.n
  · have hg := good_num I k D t Δ₁ w hD ht hΔ hbad
    have h := (main 1 (1 / 2 ^ t) w zero_le_one le_rfl (Or.inr ⟨hw, rfl, hg⟩)).2
    have hr := rN_le k D I.n hn
    unfold expErr at h ⊢
    linarith
  · have h0 : I.n = 0 := by omega
    have : 0 ≤ coinFrac ((mainP (SEED d C D t k P).code).compile 0) (encList I) B (IsColoringOutput I) := by
      unfold coinFrac; positivity
    unfold expErr; rw [h0]; simp; exact this

end KColoringFaster.ListBootstrap.SD
end

open Classical
open KColoringFaster.ListBootstrap CongruencyTU

theorem solution (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha1 : 1 ≤ a) (ha2 : a < 2) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ Δ₁ : ℕ, ∃ CS : ℝ, CS < 2 ∧ ∃ c : ℝ, 0 < c ∧
      (RandFinds encList ListInstance.n (MaxListLE (k - 1)) IsColoringOutput
          (fun I => a ^ I.n) (expErr 1) →
        ∃ (P : Program) (p q : Polynomial ℕ), ∀ I : ListInstance, MaxListLE k I →
          AllRunsBounded P q (encList I) (budget p (encList I) (CS ^ I.n)) ∧
          ∀ w : Fin I.n → ℕ, IsListColoring I w → (badCount k Δ₁ I w : ℝ) ≤ β₀ * I.n →
            1 - expErr c I.n ≤
              coinFrac P (encList I) (budget p (encList I) (CS ^ I.n)) (IsColoringOutput I)) :=
  KColoringFaster.ListBootstrap.SD.seed_core_proof k hk a ha1 ha2
