-- Prove2me | solution 1 for JwsEmsaPss.pss_sign_verify_jws
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T21:39:45.092531+00:00
-- url     : https://prove2.me/submissions/3c7d2918-f72c-4d8a-9afb-09bf444f7fe6

import Mathlib
import Definitions.hex_aa.hex_68.Def_JwsEmsaPss

namespace JwsEmsaPss

/-! ## Octet-level lemmas -/

lemma uint8_and_xor (x y m : UInt8) : (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_xor]
  ext i hi
  simp
  generalize x.toBitVec[i] = a
  generalize y.toBitVec[i] = b
  generalize m.toBitVec[i] = c
  cases a <;> cases b <;> cases c <;> rfl

lemma clearLeft_xor (z : ℕ) (a b : UInt8) :
    clearLeft z (a ^^^ b) = clearLeft z a ^^^ clearLeft z b := uint8_and_xor a b (lowMask z)

lemma clearLeft_idem (z : ℕ) (a : UInt8) : clearLeft z (clearLeft z a) = clearLeft z a := by
  unfold clearLeft; rw [UInt8.and_assoc, UInt8.and_self]

lemma clearLeft_unmask (z : ℕ) (a b : UInt8) :
    clearLeft z (clearLeft z (a ^^^ b) ^^^ b) = clearLeft z a := by
  rw [clearLeft_xor z (clearLeft z (a ^^^ b)) b, clearLeft_idem, clearLeft_xor z a b,
    xor_cancel_right]

lemma clearLeft_leftBitsZero (z : ℕ) (a : UInt8) : leftBitsZero z (clearLeft z a) = true := by
  unfold leftBitsZero clearLeft
  rw [UInt8.and_assoc]
  simp

lemma clearLeft_one (z : ℕ) (hz : z < 8) : clearLeft z 1 = 1 := by
  unfold clearLeft lowMask
  interval_cases z <;> decide

lemma clearLeft_zero (z : ℕ) : clearLeft z 0 = 0 := by
  unfold clearLeft; exact UInt8.zero_and

/-! ## Octet-string lemmas -/

lemma xorOct_length (a b : Octets) : (xorOct a b).length = min a.length b.length := by
  unfold xorOct; simp

lemma xorOct_cancel : ∀ (a b : Octets), a.length = b.length → xorOct (xorOct a b) b = a
  | [], [], _ => by simp [xorOct]
  | x :: a, y :: b, h => by
      have := xorOct_cancel a b (by simpa using h)
      simp only [xorOct, List.zipWith_cons_cons] at this ⊢
      rw [xor_cancel_right, this]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma clearLeftHead_length (z : ℕ) (l : Octets) : (clearLeftHead z l).length = l.length := by
  cases l <;> simp [clearLeftHead]

lemma clearLeftHead_headZero (z : ℕ) (l : Octets) :
    headLeftBitsZero z (clearLeftHead z l) = true := by
  cases l with
  | nil => simp [clearLeftHead, headLeftBitsZero]
  | cons b t => simpa [clearLeftHead, headLeftBitsZero] using clearLeft_leftBitsZero z b

lemma clearLeftHead_unmask (z : ℕ) :
    ∀ (a b : Octets), a.length = b.length →
      clearLeftHead z (xorOct (clearLeftHead z (xorOct a b)) b) = clearLeftHead z a
  | [], [], _ => by simp [clearLeftHead, xorOct]
  | x :: a, y :: b, h => by
      have h1 := xorOct_cancel a b (by simpa using h)
      simp only [xorOct, List.zipWith_cons_cons] at h1 ⊢
      simp only [clearLeftHead, List.zipWith_cons_cons, h1, clearLeft_unmask]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma clearLeftHead_db (z : ℕ) (hz : z < 8) (k : ℕ) (salt : Octets) :
    clearLeftHead z (zeroOctets k ++ [0x01] ++ salt) = zeroOctets k ++ [0x01] ++ salt := by
  cases k with
  | zero => simp [zeroOctets, clearLeftHead, clearLeft_one z hz]
  | succ k => simp [zeroOctets, List.replicate_succ, clearLeftHead, clearLeft_zero]

lemma zeroBits_lt (emBits : ℕ) : zeroBits emBits < 8 := by
  unfold zeroBits emLen; omega

/-! ## I2OSP / OS2IP -/

lemma i2osp_length : ∀ (len x : ℕ), (i2osp x len).length = len
  | 0, _ => by simp [i2osp]
  | len + 1, x => by simp [i2osp, i2osp_length len]

lemma os2ip_append_singleton (l : Octets) (b : UInt8) :
    os2ip (l ++ [b]) = os2ip l * 256 + b.toNat := by
  simp [os2ip, List.foldl_append]

lemma os2ip_i2osp : ∀ (len x : ℕ), x < 256 ^ len → os2ip (i2osp x len) = x
  | 0, x, h => by simp [i2osp, os2ip] at h ⊢; omega
  | len + 1, x, h => by
      have h1 : x / 256 < 256 ^ len := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at h; exact h
      rw [i2osp, os2ip_append_singleton, os2ip_i2osp len _ h1, UInt8.toNat_ofNat']
      have := Nat.div_add_mod x 256
      simp at this ⊢; omega

lemma i2osp_os2ip (l : Octets) : i2osp (os2ip l) l.length = l := by
  induction l using List.reverseRecOn with
  | nil => simp [i2osp, os2ip]
  | append_singleton l b ih =>
      rw [os2ip_append_singleton, List.length_append, List.length_singleton, i2osp]
      have h1 : (os2ip l * 256 + b.toNat) / 256 = os2ip l := by
        have : b.toNat < 256 := b.toNat_lt
        omega
      rw [h1, ih, UInt8.ofNat_add]
      simp

lemma os2ip_lt (l : Octets) : os2ip l < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [os2ip]
  | append_singleton l b ih =>
      rw [os2ip_append_singleton, List.length_append, List.length_singleton, pow_succ]
      have : b.toNat < 256 := b.toNat_lt
      nlinarith

lemma os2ip_cons (b : UInt8) (t : Octets) :
    os2ip (b :: t) = b.toNat * 256 ^ t.length + os2ip t := by
  have key : ∀ (t : Octets) (a : ℕ),
      t.foldl (fun acc b => acc * 256 + b.toNat) a
        = a * 256 ^ t.length + t.foldl (fun acc b => acc * 256 + b.toNat) 0 := by
    intro t
    induction t with
    | nil => intro a; simp
    | cons x t ih =>
        intro a
        simp only [List.foldl_cons, List.length_cons]
        rw [ih, ih (0 * 256 + x.toNat)]
        ring
  unfold os2ip
  rw [List.foldl_cons, key t (0 * 256 + b.toNat)]
  simp

set_option maxRecDepth 100000 in
lemma leftBitsZero_lt (z : ℕ) (hz : z < 8) (b : UInt8) (h : leftBitsZero z b = true) :
    b.toNat < 2 ^ (8 - z) := by
  revert b
  interval_cases z <;> decide

lemma os2ip_lt_of_head (z : ℕ) (hz : z < 8) (l : Octets) (hne : l ≠ [])
    (h : headLeftBitsZero z l = true) : os2ip l < 2 ^ (8 * l.length - z) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons b t =>
      have hb : b.toNat < 2 ^ (8 - z) := leftBitsZero_lt z hz b (by simpa [headLeftBitsZero] using h)
      rw [os2ip_cons]
      have ht := os2ip_lt t
      have e : 8 * (b :: t).length - z = (8 - z) + 8 * t.length := by simp; omega
      rw [e, pow_add]
      have h256 : (256 : ℕ) ^ t.length = (2 ^ 8) ^ t.length := by norm_num
      have h2 : (2 ^ 8 : ℕ) ^ t.length = 2 ^ (8 * t.length) := (pow_mul 2 8 t.length).symm
      rw [h256, h2] at ht ⊢
      nlinarith

/-! ## The RSA inverse law on canonical representatives -/

lemma fermat_pow (p : ℕ) (hp : p.Prime) (k m : ℕ) : m ^ (1 + (p - 1) * k) ≡ m [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  by_cases h0 : (m : ZMod p) = 0
  · rw [h0]; simp
  · rw [pow_add, pow_one, pow_mul, ZMod.pow_card_sub_one_eq_one h0, one_pow, mul_one]

lemma rsa_inverse (p q e d : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : 0 < e) (hd : 0 < d) (hed : e * d ≡ 1 [MOD (p - 1) * (q - 1)])
    (m : ℕ) (hm : m < p * q) :
    (m ^ d % (p * q)) ^ e % (p * q) = m := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hed1 : 1 ≤ e * d := Nat.mul_pos he hd
  obtain ⟨t, ht⟩ : (p - 1) * (q - 1) ∣ e * d - 1 := (Nat.modEq_iff_dvd' hed1).1 hed.symm
  have h1 : e * d = 1 + (p - 1) * ((q - 1) * t) := by
    have := Nat.sub_add_cancel hed1
    rw [ht] at this
    rw [← mul_assoc]; omega
  have h2 : e * d = 1 + (q - 1) * ((p - 1) * t) := by
    rw [h1]; ring
  have hmp : m ^ (e * d) ≡ m [MOD p] := by rw [h1]; exact fermat_pow p hp _ m
  have hmq : m ^ (e * d) ≡ m [MOD q] := by rw [h2]; exact fermat_pow q hq _ m
  have hmn : m ^ (e * d) ≡ m [MOD p * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨hmp, hmq⟩
  calc (m ^ d % (p * q)) ^ e % (p * q) = (m ^ d) ^ e % (p * q) := (Nat.pow_mod _ _ _).symm
    _ = m ^ (e * d) % (p * q) := by rw [← pow_mul, mul_comm]
    _ = m % (p * q) := hmn
    _ = m := Nat.mod_eq_of_lt hm


/-! ## EMSA-PSS-VERIFY accepts EMSA-PSS-ENCODE -/

/-- RFC 8017 §9.1: for any hash `Hash` with `hLen`-octet outputs and any mask generation function `MGF`
returning the requested number of octets (at the one length used), whenever `emLen ≥ hLen + sLen + 2`
and the message passes the hash input limit, EMSA-PSS-ENCODE with a salt of `sLen` octets succeeds
and EMSA-PSS-VERIFY outputs "consistent" on its result. -/
theorem verify_encode (Hash : Octets → Octets) (MGF : Octets → ℕ → Octets)
    (hLen sLen inputLimit : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen)
    (emBits : ℕ)
    (hMGF : ∀ s, (MGF s (emLen emBits - hLen - 1)).length = emLen emBits - hLen - 1)
    (hlen : hLen + sLen + 2 ≤ emLen emBits)
    (M salt : Octets) (hM : M.length ≤ inputLimit) (hsalt : salt.length = sLen) :
    ∃ em, encode Hash MGF hLen sLen inputLimit M salt emBits = .ok em ∧
      em.length = emLen emBits ∧
      headLeftBitsZero (zeroBits emBits) em = true ∧
      verify Hash MGF hLen sLen inputLimit M em emBits = true := by
  set L := emLen emBits with hL
  set z := zeroBits emBits with hz
  have hz8 : z < 8 := zeroBits_lt emBits
  set Hm := Hash (zeroOctets 8 ++ Hash M ++ salt) with hHm
  set DB : Octets := zeroOctets (L - sLen - hLen - 2) ++ [0x01] ++ salt with hDB
  have hDBlen : DB.length = L - hLen - 1 := by
    simp [hDB, zeroOctets, hsalt]; omega
  have hHmlen : Hm.length = hLen := hHash _
  have hxlen : (xorOct DB (MGF Hm (L - hLen - 1))).length = L - hLen - 1 := by
    rw [xorOct_length, hDBlen, hMGF]; simp
  set mdb := clearLeftHead z (xorOct DB (MGF Hm (L - hLen - 1))) with hmdb
  have hmdblen : mdb.length = L - hLen - 1 := by rw [hmdb, clearLeftHead_length, hxlen]
  have hnot : ¬ inputLimit < M.length := by omega
  have hnot2 : ¬ L < hLen + sLen + 2 := by omega
  have henc : encode Hash MGF hLen sLen inputLimit M salt emBits = .ok (mdb ++ Hm ++ [0xbc]) := by
    simp only [encode, ← hL, ← hz, hnot, hnot2, if_false]
    rfl
  refine ⟨mdb ++ Hm ++ [0xbc], henc, ?_, ?_, ?_⟩
  · simp [hmdblen, hHmlen]; omega
  · have h6 : headLeftBitsZero z mdb = true := clearLeftHead_headZero z _
    cases hmd : mdb with
    | nil => rw [hmd] at hmdblen; simp at hmdblen; omega
    | cons b t => rw [hmd] at h6; simpa [headLeftBitsZero] using h6
  · have htake : (mdb ++ Hm ++ [0xbc]).take (L - hLen - 1) = mdb := by
      rw [List.append_assoc, List.take_left' hmdblen]
    have hdrop : ((mdb ++ Hm ++ [0xbc]).drop (L - hLen - 1)).take hLen = Hm := by
      rw [List.append_assoc, List.drop_left' hmdblen, List.take_left' hHmlen]
    have hlast : (mdb ++ Hm ++ [0xbc]).getLast? = some 0xbc := by simp
    have hstep6 : headLeftBitsZero z mdb = true := clearLeftHead_headZero z _
    have hDB' : clearLeftHead z (xorOct mdb (MGF Hm (L - hLen - 1))) = DB := by
      rw [hmdb, clearLeftHead_unmask z _ _ (by rw [hDBlen, hMGF]), hDB, clearLeftHead_db z hz8]
    have hn2 : ¬ L < hLen + sLen + 2 := hnot2
    have hdbtake : DB.take (L - hLen - sLen - 2) = zeroOctets (L - hLen - sLen - 2) := by
      have : L - sLen - hLen - 2 = L - hLen - sLen - 2 := by omega
      rw [hDB, this, List.append_assoc, List.take_left']
      simp [zeroOctets]
    have hdbsep : DB[L - hLen - sLen - 2]? = some 0x01 := by
      have : L - sLen - hLen - 2 = L - hLen - sLen - 2 := by omega
      rw [hDB, this]
      simp [zeroOctets]
    have hsaltd : DB.drop (DB.length - sLen) = salt := by
      have e : DB.length - sLen = (zeroOctets (L - sLen - hLen - 2) ++ [0x01]).length := by
        rw [hDBlen]; simp [zeroOctets]; omega
      rw [e, hDB]
      exact List.drop_left' rfl
    simp only [verify, ← hL, ← hz, hnot, hn2, hlast, htake, hdrop, hstep6, hDB', hdbtake, hdbsep, hsaltd]
    simp [hHm, List.append_assoc]


/-! ## MGF1 has the output length the abstract hypothesis requires -/

/-- RFC 8017 §B.2.1: MGF1 over a hash with `hLen > 0` octet outputs returns exactly `maskLen` octets
for every `maskLen ≤ 2^32 * hLen` (it is the "mask too long" error beyond that). -/
theorem mgf1_length (Hash : Octets → Octets) (hLen : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen) (hpos : 0 < hLen)
    (seed : Octets) (maskLen : ℕ) (hbound : maskLen ≤ 2 ^ 32 * hLen) :
    ∃ mask, mgf1 Hash hLen seed maskLen = some mask ∧ mask.length = maskLen := by
  have hnot : ¬ 2 ^ 32 * hLen < maskLen := by omega
  have hdef : mgf1 Hash hLen seed maskLen = some (((List.range ((maskLen + hLen - 1) / hLen)).flatMap
      (fun counter => Hash (seed ++ i2osp counter 4))).take maskLen) := by
    simp only [mgf1, hnot, if_false]
  refine ⟨_, hdef, ?_⟩
  set c := (maskLen + hLen - 1) / hLen with hc
  have hdm := Nat.div_add_mod (maskLen + hLen - 1) hLen
  have hlt := Nat.mod_lt (maskLen + hLen - 1) hpos
  have hge : maskLen ≤ hLen * c := by
    generalize hLen * c = P at hdm
    omega
  have hflat : ((List.range c).flatMap
      (fun counter => Hash (seed ++ i2osp counter 4))).length = hLen * c := by
    rw [List.length_flatMap]
    simp [hHash]
    ring
  rw [List.length_take, hflat]
  exact Nat.min_eq_left hge


lemma mgf1Total_length (Hash : Octets → Octets) (hLen : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen) (hpos : 0 < hLen) (s : Octets) (maskLen : ℕ)
    (hbound : maskLen ≤ 2 ^ 32 * hLen) : (mgf1Total Hash hLen s maskLen).length = maskLen := by
  obtain ⟨mask, hm, hl⟩ := mgf1_length Hash hLen hHash hpos s maskLen hbound
  simp only [mgf1Total, hm, Option.getD_some]
  exact hl


/-! ## RSASSA-PSS: sign then verify -/

lemma head_append_zero (z : ℕ) (a b : Octets) (ha : a ≠ []) (h : headLeftBitsZero z a = true) :
    headLeftBitsZero z (a ++ b) = true := by
  cases a with
  | nil => exact absurd rfl ha
  | cons x t => simpa [headLeftBitsZero] using h

/-- RFC 8017 §8.1: with `n = p q` for distinct primes, `e d ≡ 1 (mod (p-1)(q-1))`, `n` of exactly
`modBits` bits, RSASSA-PSS-SIGN succeeds and RSASSA-PSS-VERIFY accepts its output. -/
theorem pss_sign_verify (Hash : Octets → Octets) (MGF : Octets → ℕ → Octets)
    (hLen sLen inputLimit : ℕ) (hHash : ∀ x, (Hash x).length = hLen)
    (p q e d modBits : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : 0 < e) (hd : 0 < d) (hed : e * d ≡ 1 [MOD (p - 1) * (q - 1)])
    (hlo : 2 ^ (modBits - 1) ≤ p * q) (hhi : p * q < 2 ^ modBits)
    (hMGF : ∀ s, (MGF s (emLen (modBits - 1) - hLen - 1)).length
      = emLen (modBits - 1) - hLen - 1)
    (hlen : hLen + sLen + 2 ≤ emLen (modBits - 1))
    (M salt : Octets) (hM : M.length ≤ inputLimit) (hsalt : salt.length = sLen) :
    ∃ S, pssSign Hash MGF hLen sLen inputLimit (p * q) d modBits M salt = some S ∧
      S.length = modOctets modBits ∧
      pssVerify Hash MGF hLen sLen inputLimit (p * q) e modBits M S = true := by
  obtain ⟨em, henc, hemlen, hhead, hver⟩ :=
    verify_encode Hash MGF hLen sLen inputLimit hHash (modBits - 1) hMGF hlen M salt hM hsalt
  have hmb : 1 ≤ modBits := by
    by_contra h
    have : modBits = 0 := by omega
    subst this
    have := hp.two_le; have := hq.two_le
    simp at hhi
    omega
  have hne : em ≠ [] := by
    intro h; rw [h] at hemlen; simp at hemlen; omega
  have hz8 := zeroBits_lt (modBits - 1)
  have h8E : modBits - 1 ≤ 8 * emLen (modBits - 1) := by unfold emLen; omega
  have hexp : 8 * em.length - zeroBits (modBits - 1) = modBits - 1 := by
    rw [hemlen]; unfold zeroBits; omega
  have hmlt : os2ip em < p * q := by
    have := os2ip_lt_of_head _ hz8 em hne hhead
    rw [hexp] at this
    omega
  have hnpos : 0 < p * q := by omega
  have hk8 : modBits ≤ 8 * modOctets modBits := by unfold modOctets; omega
  have h256k : p * q < 256 ^ modOctets modBits := by
    have : (256 : ℕ) ^ modOctets modBits = 2 ^ (8 * modOctets modBits) := by
      rw [pow_mul]; norm_num
    rw [this]
    calc p * q < 2 ^ modBits := hhi
      _ ≤ 2 ^ (8 * modOctets modBits) := Nat.pow_le_pow_right (by norm_num) hk8
  have hmE : os2ip em < 256 ^ emLen (modBits - 1) := by
    have : (256 : ℕ) ^ emLen (modBits - 1) = 2 ^ (8 * emLen (modBits - 1)) := by
      rw [pow_mul]; norm_num
    rw [this]
    have h1 := os2ip_lt_of_head _ hz8 em hne hhead
    rw [hexp] at h1
    calc os2ip em < 2 ^ (modBits - 1) := h1
      _ ≤ 2 ^ (8 * emLen (modBits - 1)) := Nat.pow_le_pow_right (by norm_num) h8E
  have hi2 : i2osp (os2ip em) (emLen (modBits - 1)) = em := by
    have := i2osp_os2ip em
    rw [hemlen] at this
    exact this
  have hsign : pssSign Hash MGF hLen sLen inputLimit (p * q) d modBits M salt
      = some (i2osp (os2ip em ^ d % (p * q)) (modOctets modBits)) := by
    simp only [pssSign, henc, rsasp1, hmlt, if_true, Option.map_some]
  refine ⟨_, hsign, i2osp_length _ _, ?_⟩
  have hslt : os2ip em ^ d % (p * q) < p * q := Nat.mod_lt _ hnpos
  have hOS : os2ip (i2osp (os2ip em ^ d % (p * q)) (modOctets modBits))
      = os2ip em ^ d % (p * q) := os2ip_i2osp _ _ (lt_trans hslt h256k)
  have hback : (os2ip em ^ d % (p * q)) ^ e % (p * q) = os2ip em :=
    rsa_inverse p q e d hp hq hpq he hd hed _ hmlt
  have hlen' : (i2osp (os2ip em ^ d % (p * q)) (modOctets modBits)).length
      = modOctets modBits := i2osp_length _ _
  unfold pssVerify
  simp only [hlen', ne_eq, not_true_eq_false, if_false, hOS, rsavp1, hslt, if_true, hback,
    not_le.mpr hmE, hi2, hver]


/-- JWS PS256/PS384/PS512 (RFC 7518 §3.5) with an RSA key of at least 2048 bits: `sLen = hLen`,
MGF1 with the same hash; RSASSA-PSS-SIGN succeeds and RSASSA-PSS-VERIFY accepts its output. -/
theorem pss_sign_verify_jws (Hash : Octets → Octets) (hLen inputLimit : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen) (hh : hLen = 32 ∨ hLen = 48 ∨ hLen = 64)
    (p q e d modBits : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : 0 < e) (hd : 0 < d) (hed : e * d ≡ 1 [MOD (p - 1) * (q - 1)])
    (hlo : 2 ^ (modBits - 1) ≤ p * q) (hhi : p * q < 2 ^ modBits)
    (hmod : 2048 ≤ modBits)
    (hbig : emLen (modBits - 1) - hLen - 1 ≤ 2 ^ 32 * hLen)
    (M salt : Octets) (hM : M.length ≤ inputLimit) (hsalt : salt.length = hLen) :
    ∃ S, pssSign Hash (mgf1Total Hash hLen) hLen hLen inputLimit (p * q) d modBits M salt
        = some S ∧
      S.length = modOctets modBits ∧
      pssVerify Hash (mgf1Total Hash hLen) hLen hLen inputLimit (p * q) e modBits M S
        = true := by
  have hpos : 0 < hLen := by omega
  have hE : 256 ≤ emLen (modBits - 1) := by unfold emLen; omega
  exact pss_sign_verify Hash (mgf1Total Hash hLen) hLen hLen inputLimit hHash p q e d modBits
    hp hq hpq he hd hed hlo hhi
    (fun s => mgf1Total_length Hash hLen hHash hpos s _ hbig) (by omega) M salt hM hsalt

end JwsEmsaPss

open JwsEmsaPss

/-- JWS PS256/PS384/PS512 (RFC 7518 §3.5) with an RSA key of at least 2048 bits: `sLen = hLen`,
MGF1 with the same hash; RSASSA-PSS-SIGN succeeds and RSASSA-PSS-VERIFY accepts its output. -/
theorem solution (Hash : Octets → Octets) (hLen inputLimit : ℕ)
    (hHash : ∀ x, (Hash x).length = hLen) (hh : hLen = 32 ∨ hLen = 48 ∨ hLen = 64)
    (p q e d modBits : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : 0 < e) (hd : 0 < d) (hed : e * d ≡ 1 [MOD (p - 1) * (q - 1)])
    (hlo : 2 ^ (modBits - 1) ≤ p * q) (hhi : p * q < 2 ^ modBits)
    (hmod : 2048 ≤ modBits)
    (hbig : emLen (modBits - 1) - hLen - 1 ≤ 2 ^ 32 * hLen)
    (M salt : Octets) (hM : M.length ≤ inputLimit) (hsalt : salt.length = hLen) :
    ∃ S, pssSign Hash (mgf1Total Hash hLen) hLen hLen inputLimit (p * q) d modBits M salt
        = some S ∧
      S.length = modOctets modBits ∧
      pssVerify Hash (mgf1Total Hash hLen) hLen hLen inputLimit (p * q) e modBits M S
        = true := by
  apply JwsEmsaPss.pss_sign_verify_jws <;> assumption
