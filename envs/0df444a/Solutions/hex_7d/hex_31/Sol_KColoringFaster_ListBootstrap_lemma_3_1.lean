-- Prove2me | solution 1 for KColoringFaster.ListBootstrap.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:06:45.36516+00:00
-- url     : https://prove2.me/submissions/c22819a2-575d-45c3-88c8-ac0bb0dc90c1

import Mathlib
import Definitions.hex_7a.hex_ab.Def_KColoringFaster_ListBootstrap_Instances
import Definitions.hex_09.hex_4c.Def_KColoringFaster_ListBootstrap_Algorithms
import Definitions.hex_7e.hex_6b.Def_KCF_L31_J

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

open Classical
open KColoringFaster.ListBootstrap CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc
  KColoringFaster.ListBootstrap.L31

theorem solution (Dom : ListInstance → Prop)
    (hDom : ∀ I, Dom I → ∀ v, ∀ c ∈ I.L v, Dom (restrictAt I v c))
    (T : ℕ → ℝ) (hT : ∀ n, 1 ≤ T n) (c : ℝ) (hc : 0 < c)
    (hdec : RandDecides encList ListInstance.n Dom ListColorable (fun I => T I.n)
      (expErr c) (expErr c)) :
    RandFinds encList ListInstance.n Dom IsColoringOutput (fun I => T I.n) (expErr 1) := by
  obtain ⟨P, p, q, hP⟩ := hdec
  obtain ⟨d, hd⟩ : ∃ d, d = q.natDegree := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = q.eval 1 + 1 := ⟨_, rfl⟩
  obtain ⟨n0, hn0⟩ : ∃ n0, n0 = ⌈Real.log 16 / c⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = d + n0 + 30 := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = 3 * P.length + C + d + 200 := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : Polynomial ℕ,
      p' = (Polynomial.C 4 * Polynomial.X + Polynomial.C K0) ^ D * (p + 2) := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q' : Polynomial ℕ,
      q' = Polynomial.C C * (Polynomial.X + 1) ^ d + 3 * (Polynomial.X + Polynomial.C (CPof P + 1)) + 30 +
        (Polynomial.X + 8) * Polynomial.C (2 ^ 55) + Polynomial.C n0 * (Polynomial.X + 1) := ⟨_, rfl⟩
  refine ⟨(mainP (SRCH d C (CPof P) n0 P).code).compile 0, p', q', fun I hI => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, b = bitSize (encList I) := ⟨_, rfl⟩
  let cx : Ctx := ⟨I, P, q, C * (b + 1) ^ d, 4 * (encList I).length,
    WOf (C * (b + 1) ^ d) b (CPof P) n0⟩
  have hcxb : bitSize cx.x = b := hb.symm
  have hR4 : cx.R = 4 * cx.L := rfl
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  obtain ⟨hRoom, hBR, hn0W, hM, hIW⟩ := room_of_W cx n0 hR4 (by rw [hcxb])
  obtain ⟨e, he⟩ : ∃ e, e = expErr c I.n := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; exact (Real.exp_pos _).le
  obtain ⟨Bi, hBi⟩ : ∃ Bi, Bi = budget p (encList I) (T I.n) := ⟨_, rfl⟩
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = if n0 ≤ I.n then (1 / 2 : ℝ) ^ cx.R * (1 + 3 * e) ^ cx.R else 0 :=
    ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδd]; split_ifs <;> positivity
  have hWs : C * (bitSize cx.x + 1) ^ d + bitSize cx.x + CPof cx.P + 10 ≤ cx.W := by
    rw [hcxb]; show _ ≤ WOf _ _ _ _; unfold WOf; show _ + b + CPof P + 10 ≤ _; omega
  have hS := search_ht cx d C n0 (by omega) (by omega) (by rw [hcxb]) hWs hRoom hR4 hn0W Bi e δ he0 hδ0
    (fun h => by rw [hδd, if_pos h]) (fun h => by
      rw [hBi, he]
      exact oracle_ok Dom hDom T hT c P p q hP cx hI rfl rfl (by
        rw [hcxb, ← hd]; exact Nat.mul_le_mul_right _ (by omega))) hBR
  obtain ⟨M, hMd⟩ : ∃ M, M = 4 * bitSize cx.x + (3 * cx.P.length + C + d + 200) := ⟨_, rfl⟩
  obtain ⟨hcost, hK⟩ := cost_bound cx d C n0 Bi M hMd hR4 (by omega)
  rw [← hD] at hcost hK
  have hT1 := hT I.n
  have hBB : M ^ D * (Bi + 1) ≤ budget p' (encList I) (T I.n) := by
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = p.eval b := ⟨_, rfl⟩
    have hpe : p'.eval b = M ^ D * (pb + 2) := by
      rw [hp', hMd, hcxb, hK0, hpb]
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_ofNat]
      rfl
    have h1 : (Bi : ℝ) < (pb : ℝ) * T I.n + 1 := by
      rw [hBi, budget, ← hb, ← hpb]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : ((M ^ D * (Bi + 1) : ℕ) : ℝ) ≤ ((p'.eval b : ℕ) : ℝ) * T I.n := by
      rw [hpe]; push_cast
      have hpb0 : (0 : ℝ) ≤ (pb : ℝ) := by positivity
      have h3 : (Bi : ℝ) + 1 ≤ ((pb : ℝ) + 2) * T I.n := by nlinarith
      calc (M : ℝ) ^ D * ((Bi : ℝ) + 1) ≤ (M : ℝ) ^ D * (((pb : ℝ) + 2) * T I.n) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    have h4 := h2.trans (Nat.le_ceil _)
    rw [budget, ← hb]
    exact_mod_cast h4
  have hqW : cx.W ≤ q'.eval (bitSize (encList I)) := by
    show WOf _ _ _ _ ≤ _
    rw [hq', ← hb]
    unfold WOf
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    omega
  have htop := top_PT (SRCH d C (CPof P) n0 P) (encList I) cx.W _ _ cx.L _ (IsColoringOutput I) _ q'
    hL1 hM hS (hcost.trans hBB) (hK.trans hBB) hIW hqW
  refine ⟨htop.1, fun ⟨y, hy⟩ => le_trans ?_ htop.2⟩
  have hcol : ListColorable I := by obtain ⟨c', hc', -⟩ := hy; exact ⟨c', hc'⟩
  have hcolx : ListColorable cx.I := hcol
  rw [if_pos hcolx]
  have hbound : δ * cx.L ≤ expErr 1 I.n := by
    rw [hδd]
    split_ifs with hn
    · have he16 : e ≤ 1 / 16 := by
        rw [he, expErr]
        have hlog : Real.log 16 ≤ c * I.n := by
          have h1 : Real.log 16 / c ≤ (n0 : ℝ) := by
            rw [hn0]; push_cast
            linarith [Nat.le_ceil (Real.log 16 / c)]
          have h2 : (n0 : ℝ) ≤ I.n := by exact_mod_cast hn
          have h3 : Real.log 16 / c ≤ I.n := h1.trans h2
          rw [div_le_iff₀ hc] at h3; linarith
        calc Real.exp (-(c * I.n)) ≤ Real.exp (-Real.log 16) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / 16 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      have hnL : I.n ≤ cx.L := by have := Nat.le_mul_self cx.I.n; exact (show cx.I.n ≤ cx.L by omega)
      have := delta_bound cx.L I.n hnL e he0 he16
      rw [hR4]; unfold expErr; exact this
    · rw [zero_mul]; exact (Real.exp_pos _).le
  linarith
