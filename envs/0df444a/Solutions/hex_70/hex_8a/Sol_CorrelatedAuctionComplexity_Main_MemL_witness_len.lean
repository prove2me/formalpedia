-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.MemL.witness_len
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:53.984145+00:00
-- url     : https://prove2.me/submissions/b58f4172-cc8b-4744-a09c-04431cf359b7

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL
set_option autoImplicit false
namespace CorrelatedAuctionComplexity.Main.MemL.WLAux
open CorrelatedAuctionComplexity.Main CorrelatedAuctionComplexity.Main.MemL
theorem len_encodeNat_le (x w : ℕ) (hx : x < 2 ^ w) : (encodeNat x).length ≤ 2 * w + 1 := by
  have h := (Nat.digits_length_le_iff (by norm_num : 1 < 2) x).2 hx
  simp [encodeNat, natBits]; omega
theorem len_pack_le (L : List ℕ) (w : ℕ) (hL : ∀ x ∈ L, x < 2 ^ w) :
    (pack L).length ≤ L.length * (2 * w + 1) := by
  induction L with
  | nil => simp [pack]
  | cons a L ih =>
    have h1 := len_encodeNat_le a w (hL a (by simp))
    have h2 := ih (fun x hx => hL x (by simp [hx]))
    simp only [pack, List.flatMap_cons, List.length_append, List.length_cons] at *
    nlinarith
theorem unpackAux_len : ∀ (k : ℕ) (s : Bits) (ns : List ℕ), unpackAux k s = some ns → ns.length ≤ k
  | 0, s, ns, h => by
    simp only [unpackAux] at h; split_ifs at h; simp at h; subst h; simp
  | k+1, s, ns, h => by
    simp only [unpackAux] at h
    split_ifs at h
    · simp at h; subst h; simp
    · cases hr : readNat s with
      | none => simp [hr] at h
      | some p =>
        cases hu : unpackAux k p.2 with
        | none => simp [hr, hu] at h
        | some ns' =>
          simp [hr, hu] at h
          subst h; simp; exact unpackAux_len k p.2 ns' hu
theorem decode_len (s : List Bool) (n : ℕ) (A : DFPA (Fin n)) (hdec : decodeD s = some ⟨n, A⟩) :
    ∃ ns, unpack s = some ns ∧ ns.length = 3 + 2*ns.getD 1 0 + ns.getD 2 0 * (2*ns.getD 0 0 + 2) := by
  unfold decodeD at hdec
  cases hu : unpack s with
  | none => rw [hu] at hdec; exact absurd hdec (by simp)
  | some ns =>
    refine ⟨ns, rfl, ?_⟩
    rw [hu] at hdec
    dsimp only [bind, Option.bind] at hdec
    split_ifs at hdec with h1
    exact h1.2.2.2
theorem typesL_len (ns : List ℕ) (i : ℕ) : (typesL ns i).length ≤ mOf ns := by
  unfold typesL; rw [List.length_mergeSort]
  exact (List.dedup_sublist _).length_le.trans (by simp)
theorem clonesL_len (ns : List ℕ) : (clonesL ns).length ≤ nOf ns * mOf ns := by
  unfold clonesL; rw [List.length_flatMap]
  have := List.sum_le_card_nsmul ((List.range (nOf ns)).map fun i =>
    ((typesL ns i).map fun v => (i, v)).length) (mOf ns) (by
      simp only [List.mem_map, List.mem_range, List.length_map]
      rintro _ ⟨i, -, rfl⟩; exact typesL_len ns i)
  simpa using this
theorem ratCode_le (P Q R : ℕ) (hP : P ≤ R) (hQ : Q ≤ R) : ∀ c ∈ ratCode ((P:ℚ)/Q), c ≤ 2 * R := by
  intro c hc
  by_cases hQ0 : Q = 0
  · subst hQ0; simp [ratCode, intCode] at hc; omega
  have e : ((P:ℚ)/Q) = Rat.divInt P Q := by rw [Rat.divInt_eq_div]; simp
  have hQ0' : (Q:ℤ) ≠ 0 := by exact_mod_cast hQ0
  simp only [ratCode, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · have hnn : 0 ≤ ((P:ℚ)/Q).num := Rat.num_nonneg.mpr (by positivity)
    have hle : ((P:ℚ)/Q).num.natAbs ≤ P := by
      rcases Nat.eq_zero_or_pos P with h0 | hpos
      · subst h0; simp
      · have hd : ((P:ℚ)/Q).num ∣ (P:ℤ) := by rw [e]; exact Rat.num_dvd _ hQ0'
        exact Nat.le_of_dvd hpos (by have := Int.natAbs_dvd_natAbs.mpr hd; simpa using this)
    have : ¬ ((P:ℚ)/Q).num < 0 := not_lt.mpr hnn
    simp only [intCode, this, if_false]; omega
  · have hd : (((P:ℚ)/Q).den : ℤ) ∣ (Q:ℤ) := by rw [e]; exact Rat.den_dvd _ _
    have : ((P:ℚ)/Q).den ≤ Q := Nat.le_of_dvd (Nat.pos_of_ne_zero hQ0) (by exact_mod_cast hd)
    omega
theorem sum_nat (l : List ℕ) (g : ℕ → ℚ) (D : ℚ) (B : ℕ) (hg : ∀ b, ∃ k : ℕ, k ≤ B ∧ g b * D = k) :
    ∃ k : ℕ, k ≤ l.length * B ∧ (l.map g).sum * D = k := by
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons b l ih =>
    obtain ⟨k1, hk1, e1⟩ := hg b
    obtain ⟨k2, hk2, e2⟩ := ih
    refine ⟨k1 + k2, ?_, ?_⟩
    · simp only [List.length_cons]; nlinarith
    · simp only [List.map_cons, List.sum_cons, add_mul, e1, e2]; push_cast; ring
theorem entry_form (ns : List ℕ) (cl : List (ℕ × ℚ)) (h : ℚ) (z : List ℚ) (M Hd Hn : ℕ)
    (hM : 0 < M) (hHd : 0 < Hd) (hh : h = (Hn:ℚ)/Hd)
    (hz : ∀ y, ∃ a : ℕ, a ≤ M ∧ z.getD y 0 = (a:ℚ)/M) :
    ∀ q ∈ rhoL ns cl h z, ∃ P Q : ℕ, P ≤ (kOf ns+1)*M*(Hd+Hn) ∧ Q ≤ (kOf ns+1)*M*(Hd+Hn) ∧
      q = (P:ℚ)/Q := by
  intro q hq
  simp only [rhoL, List.mem_map, List.mem_range] at hq
  obtain ⟨x, -, rfl⟩ := hq
  split_ifs with hleg
  · have hD : ((M:ℚ)*Hd) ≠ 0 := by positivity
    have hM' : (M:ℚ) ≠ 0 := by positivity
    have hHd' : (Hd:ℚ) ≠ 0 := by positivity
    obtain ⟨a, haM, ha⟩ := hz x
    obtain ⟨kS, hkS, hS⟩ := sum_nat ((List.range (kOf ns)).filter fun b =>
        decide (bidAt ns b ≤ (cl.getD (x / kOf ns) (0,0)).2))
      (fun b => z.getD (x / kOf ns * kOf ns + b) 0) ((M:ℚ)*Hd) (M*Hd) (fun b => by
        obtain ⟨a', ha'M, ha'⟩ := hz (x / kOf ns * kOf ns + b)
        refine ⟨a'*Hd, Nat.mul_le_mul_right _ ha'M, ?_⟩
        rw [ha']; field_simp; push_cast; ring)
    obtain ⟨kc, hkc, hc⟩ := sum_nat ((List.range (kOf ns)).filter fun b =>
        decide (bidAt ns b ≤ (cl.getD (x / kOf ns) (0,0)).2))
      (fun _ => (1:ℚ)) 1 1 (fun _ => ⟨1, le_rfl, by simp⟩)
    have hlen : ((List.range (kOf ns)).filter fun b =>
        decide (bidAt ns b ≤ (cl.getD (x / kOf ns) (0,0)).2)).length ≤ kOf ns :=
      (List.length_filter_le _ _).trans (by simp)
    have hkS' : kS ≤ kOf ns * (M*Hd) := hkS.trans (Nat.mul_le_mul_right _ hlen)
    have hkc' : kc ≤ kOf ns := by have := hkc.trans (Nat.mul_le_mul_right 1 hlen); simpa using this
    refine ⟨a*Hd + Hn*M, kS + kc*Hn*M, ?_, ?_, ?_⟩
    · have : a*Hd ≤ M*Hd := Nat.mul_le_mul_right _ haM
      nlinarith
    · have : kc*Hn*M ≤ kOf ns*Hn*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkc')
      nlinarith
    · unfold legalSum
      rw [← mul_div_mul_right _ _ hD]
      congr 1
      · rw [ha, hh]; field_simp; push_cast; ring
      · rw [add_mul, hS]
        simp only [mul_one] at hc
        rw [mul_assoc, mul_comm _ ((M:ℚ)*Hd), ← mul_assoc, hc, hh]
        field_simp; push_cast; ring
  · exact ⟨0, 0, by simp, by simp, by simp⟩
theorem h_repr (ε : ℚ) (hε : 0 < ε) (K : ℕ) (hK : 1 ≤ K) :
    ∃ p q : ℕ, 1 ≤ p ∧ p ≤ q ∧ q ≤ ε.den ∧
      hOf ε K = ((p^2 : ℕ) : ℚ) / ((128*K^3*(K+1)*q^2 : ℕ) : ℚ) := by
  set μ := min ε 1 with hμ
  have hμpos : 0 < μ := lt_min hε one_pos
  have hμ1 : μ ≤ 1 := min_le_right _ _
  have hnum : 0 < μ.num := Rat.num_pos.mpr hμpos
  have e0 := Rat.mul_den_eq_num μ
  have hden : (0:ℚ) < μ.den := by exact_mod_cast μ.den_pos
  refine ⟨μ.num.toNat, μ.den, ?_, ?_, ?_, ?_⟩
  · omega
  · have h2 : (μ.num : ℚ) ≤ μ.den := by rw [← e0]; nlinarith
    have : μ.num ≤ μ.den := by exact_mod_cast h2
    omega
  · by_cases h : ε ≤ 1
    · rw [hμ, min_eq_left h]
    · push_neg at h; rw [hμ, min_eq_right h.le]; simp; exact ε.den_pos
  · have e : ((μ.num.toNat : ℕ) : ℚ) = μ * μ.den := by
      rw [e0]; exact_mod_cast Int.toNat_of_nonneg hnum.le
    have hK0 : (K:ℚ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    unfold hOf deltaOf
    rw [← hμ, Nat.cast_pow, e]
    push_cast
    field_simp
    ring
theorem den_le (ε : ℚ) : ε.den ≤ 2 ^ (encodeRat ε).length := by
  have h1 := Nat.lt_base_pow_length_digits (b := 2) (m := ε.den - 1) (by norm_num)
  have h2 : (Nat.digits 2 (ε.den - 1)).length ≤ (encodeRat ε).length := by
    simp [encodeRat, pack, ratCode, encodeNat, natBits]; omega
  have h3 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h2
  have := ε.den_pos; omega
theorem M_le (ε : ℚ) (n K d : ℕ) (Hn Hd : ℕ) (hHn : 1 ≤ Hn) (hHd : 0 < Hd)
    (hh : hOf ε K = (Hn:ℚ)/Hd) :
    gridOf ε n K d ≤ (d+1)*(d*(2*(d+1)*(1+8*(n+2)*(K+1)^3*Hd)+2))*Hd + 1 := by
  unfold gridOf
  have hc : ⌈((d : ℚ) + 1) * ((d : ℚ) * (2 * ((d : ℚ) + 1) * (1 + lipOf ε n K) + 2)) / hOf ε K⌉₊ ≤
      (d+1)*(d*(2*(d+1)*(1+8*(n+2)*(K+1)^3*Hd)+2))*Hd := by
    rw [Nat.ceil_le]
    have hi : 1 / hOf ε K ≤ (Hd:ℚ) := by
      rw [hh, one_div_div]
      have : (1:ℚ) ≤ Hn := by exact_mod_cast hHn
      rw [div_le_iff₀ (by linarith)]; nlinarith [(by positivity : (0:ℚ) ≤ Hd)]
    have hi0 : 0 ≤ 1 / hOf ε K := by rw [hh]; positivity
    have hL : lipOf ε n K ≤ 8*((n:ℚ)+2)*((K:ℚ)+1)^3*Hd := by
      unfold lipOf
      rw [div_eq_mul_one_div]
      gcongr
    have hL0 : 0 ≤ lipOf ε n K := by unfold lipOf; rw [div_eq_mul_one_div]; positivity
    rw [div_eq_mul_one_div]
    push_cast
    gcongr
  omega
theorem pw {Λ a b i j k : ℕ} (hΛ : 1 ≤ Λ) (ha : a ≤ Λ^i) (hb : b ≤ Λ^j) (hk : i + j ≤ k) :
    a*b ≤ Λ^k := by
  calc a*b ≤ Λ^i*Λ^j := Nat.mul_le_mul ha hb
    _ = Λ^(i+j) := (pow_add _ _ _).symm
    _ ≤ Λ^k := Nat.pow_le_pow_right hΛ hk
theorem pw_add {Λ a b i k : ℕ} (hΛ : 2 ≤ Λ) (ha : a ≤ Λ^i) (hb : b ≤ Λ^i) (hk : i + 1 ≤ k) :
    a+b ≤ Λ^k := by
  calc a+b ≤ Λ^i*2 := by omega
    _ ≤ Λ^i*Λ := Nat.mul_le_mul_left _ hΛ
    _ = Λ^(i+1) := (pow_succ _ _).symm
    _ ≤ Λ^k := Nat.pow_le_pow_right (by omega) hk
theorem arithL (Λ K n d q Hn M : ℕ) (c128 : 128 ≤ Λ) (hq1 : q ≤ Λ) (hK1l : K+1 ≤ Λ) (hn2l : n+2 ≤ Λ)
    (hdl : d+1 ≤ Λ^2) (hHn : Hn ≤ q^2)
    (hM : M ≤ (d+1)*(d*(2*(d+1)*(1+8*(n+2)*(K+1)^3*(128*K^3*(K+1)*q^2)) + 2))*(128*K^3*(K+1)*q^2) + 1) :
    2*((K+1)*M*(128*K^3*(K+1)*q^2 + Hn)) < Λ^40 := by
  have hΛ1 : 1 ≤ Λ := by omega
  have hΛ2 : 2 ≤ Λ := by omega
  have p1 : ∀ a, a ≤ Λ → a ≤ Λ^1 := fun a h => by rw [pow_one]; exact h
  have c128' := p1 _ c128
  have c8 : 8 ≤ Λ^1 := p1 _ (by omega)
  have c2 : 2 ≤ Λ^1 := p1 _ (by omega)
  have hq2 : q^2 ≤ Λ^2 := Nat.pow_le_pow_left hq1 2
  have hK3 : K^3 ≤ Λ^3 := Nat.pow_le_pow_left (by omega) 3
  have hK13 : (K+1)^3 ≤ Λ^3 := Nat.pow_le_pow_left hK1l 3
  have hd2 : d ≤ Λ^2 := by omega
  have hHd : 128*K^3*(K+1)*q^2 ≤ Λ^7 :=
    pw hΛ1 (pw hΛ1 (pw hΛ1 c128' hK3 le_rfl) (p1 _ hK1l) le_rfl) hq2 (by norm_num)
  have hHnl : Hn ≤ Λ^7 := hHn.trans (hq2.trans (Nat.pow_le_pow_right hΛ1 (by norm_num)))
  have hHH : 128*K^3*(K+1)*q^2 + Hn ≤ Λ^8 := pw_add hΛ2 hHd hHnl (by norm_num)
  have hL : 8*(n+2)*(K+1)^3*(128*K^3*(K+1)*q^2) ≤ Λ^12 :=
    pw hΛ1 (pw hΛ1 (pw hΛ1 c8 (p1 _ hn2l) le_rfl) hK13 le_rfl) hHd (by norm_num)
  have h1L : 1+8*(n+2)*(K+1)^3*(128*K^3*(K+1)*q^2) ≤ Λ^13 :=
    pw_add hΛ2 (show 1 ≤ Λ^12 from Nat.one_le_pow _ _ (by omega)) hL (by norm_num)
  have hA : 2*(d+1)*(1+8*(n+2)*(K+1)^3*(128*K^3*(K+1)*q^2)) ≤ Λ^16 :=
    pw hΛ1 (pw hΛ1 c2 hdl le_rfl) h1L (by norm_num)
  have hB : 2*(d+1)*(1+8*(n+2)*(K+1)^3*(128*K^3*(K+1)*q^2)) + 2 ≤ Λ^17 :=
    pw_add hΛ2 hA (c2.trans (Nat.pow_le_pow_right hΛ1 (by norm_num))) (by norm_num)
  have hC := pw hΛ1 hd2 hB (le_refl 19)
  have hX := pw hΛ1 hdl hC (le_refl 21)
  have hXH := pw hΛ1 hX hHd (le_refl 28)
  have hMl : M ≤ Λ^29 := hM.trans (pw_add hΛ2 hXH (Nat.one_le_pow _ _ (by omega)) le_rfl)
  have hR := pw hΛ1 (pw hΛ1 (p1 _ hK1l) hMl (le_refl 30)) hHH (le_refl 38)
  have h2R := pw hΛ1 c2 hR (le_refl 39)
  have : Λ^39 < Λ^40 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  omega
theorem arith (S E N n K m d q Hn M n0 m0 k0 : ℕ)
    (hNS : N ≤ S) (hlen : N = 3 + 2*k0 + m0*(2*n0+2)) (hn0 : n ≤ n0) (hK0 : K ≤ k0) (hm0 : m ≤ m0)
    (hnN : n ≤ N) (hKN : K ≤ N) (hd : d ≤ n*m*K) (hd1 : 1 ≤ d) (hq : q ≤ 2^E) (hHn : Hn ≤ q^2)
    (hM : M ≤ (d+1)*(d*(2*(d+1)*(1+8*(n+2)*(K+1)^3*(128*K^3*(K+1)*q^2)) + 2))*(128*K^3*(K+1)*q^2) + 1) :
    2*((K+1)*M*(128*K^3*(K+1)*q^2 + Hn)) < 2^(40*(S+E+2)) ∧
      2*d*(2*(40*(S+E+2))+1) ≤ (S+E+2)^6 := by
  have hpos : 0 < n*m*K := by omega
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have h9 : 9 ≤ N := by
    have : 1 ≤ m0*(2*n0+2) := Nat.mul_pos (by omega) (by omega)
    have : 4 ≤ m0*(2*n0+2) := le_trans (by omega : 4 ≤ 1*(2*1+2)) (Nat.mul_le_mul (by omega) (by omega))
    omega
  have hdN : d ≤ N*N := by
    have h1 : 2*k0 ≤ N := by omega
    have h2' : 2*n0*m0 ≤ m0*(2*n0+2) := by
      have : m0*(2*n0+2) = 2*n0*m0 + 2*m0 := by ring
      omega
    have h2 : 2*(n0*m0) ≤ N := by
      have : 2*(n0*m0) = 2*n0*m0 := by ring
      omega
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : n*m*K ≤ n0*m0*k0 := Nat.mul_le_mul (Nat.mul_le_mul hn0 hm0) hK0
    have h5 : 2*k0*(2*(n0*m0)) = 4*(n0*m0*k0) := by ring
    omega
  generalize hu : S + E + 2 = u
  have hu11 : 11 ≤ u := by omega
  constructor
  · have hul : u < 2^u := Nat.lt_two_pow_self
    have c128 : 128 ≤ 2^u := by
      calc 128 = 2^7 := by norm_num
        _ ≤ 2^u := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hq1 : q ≤ 2^u := hq.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hdl : d+1 ≤ (2^u)^2 := by
      have e1 : (N+1)*(N+1) = N*N + 2*N + 1 := by ring
      have e2 : N+1 ≤ 2^u := by omega
      have := Nat.mul_le_mul e2 e2
      rw [pow_two]; omega
    rw [mul_comm 40, pow_mul]
    exact arithL (2^u) K n d q Hn M c128 hq1 (by omega) (by omega) hdl hHn hM
  · have h4 : 1331*u ≤ u^4 := by
      have := Nat.pow_le_pow_left hu11 3
      calc 1331*u = 11^3*u := by norm_num
        _ ≤ u^3*u := Nat.mul_le_mul_right _ this
        _ = u^4 := by ring
    have hdu : d ≤ u^2 := by
      have : N*N ≤ u*u := Nat.mul_le_mul (by omega) (by omega)
      rw [pow_two]; omega
    calc 2*d*(2*(40*u)+1) = d*(2*(2*(40*u)+1)) := by ring
      _ ≤ u^2*u^4 := Nat.mul_le_mul hdu (by omega)
      _ = u^6 := by ring
theorem grid_form (z : List ℚ) (d M : ℕ) (hM : 0 < M) (hz : z.length = d)
    (hgrid : ∀ i < d, ∃ l : ℕ, l ≤ M ∧ z.getD i 0 = min 1 (((d : ℚ) + 1) * (l : ℚ) / (M : ℚ))) :
    ∀ y, ∃ a : ℕ, a ≤ M ∧ z.getD y 0 = (a:ℚ)/M := by
  intro y
  have hM' : (0:ℚ) < M := by exact_mod_cast hM
  by_cases hy : y < d
  · obtain ⟨l, -, hl⟩ := hgrid y hy
    by_cases hc : (d+1)*l ≤ M
    · refine ⟨(d+1)*l, hc, ?_⟩
      rw [hl, min_eq_right]
      · push_cast; ring
      · rw [div_le_one hM']; exact_mod_cast hc
    · refine ⟨M, le_rfl, ?_⟩
      rw [hl, min_eq_left, div_self hM'.ne']
      rw [le_div_iff₀ hM', one_mul]
      have : M ≤ (d+1)*l := by omega
      exact_mod_cast this
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [List.getD_eq_default _ _ (by omega)]; simp
end CorrelatedAuctionComplexity.Main.MemL.WLAux
open CorrelatedAuctionComplexity.Main CorrelatedAuctionComplexity.Main.MemL
  CorrelatedAuctionComplexity.Main.MemL.WLAux in
theorem solution (ε : ℚ) (hε : 0 < ε) (s : List Bool) (n : ℕ) (A : DFPA (Fin n))
    (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (z : List ℚ)
    (hz : z.length = dimOf s)
    (hgrid : ∀ i < dimOf s, ∃ l : ℕ, l ≤ MOf ε s ∧
      z.getD i 0 = min 1 (((dimOf s : ℚ) + 1) * (l : ℚ) / (MOf ε s : ℚ))) :
    (ansOf ε s z).length ≤ witnessBound s ε := by
  obtain ⟨ns, hu, hlen⟩ := decode_len s n A hdec
  have hns : nsOf s = ns := by simp [nsOf, hu]
  have hNS : ns.length ≤ s.length := unpackAux_len _ _ _ hu
  have hrlen : (rhoL ns (clonesL ns) (hOf ε (kOf ns)) z).length = dimOf s := by
    simp [rhoL, dimOf, dimL, hns]
  have hans : ansOf ε s z = pack ((rhoL ns (clonesL ns) (hOf ε (kOf ns)) z).flatMap ratCode) := by
    simp only [ansOf, hns]
  rw [hans]
  by_cases hd0 : dimOf s = 0
  · have : rhoL ns (clonesL ns) (hOf ε (kOf ns)) z = [] :=
      List.eq_nil_of_length_eq_zero (hrlen.trans hd0)
    rw [this]; simp [pack]
  have hd1 : 1 ≤ dimOf s := Nat.pos_of_ne_zero hd0
  have hdim : dimOf s = (clonesL ns).length * kOf ns := by simp [dimOf, dimL, hns]
  have hK1 : 1 ≤ kOf ns := by
    rcases Nat.eq_zero_or_pos (kOf ns) with h | h
    · rw [hdim, h] at hd1; simp at hd1
    · exact h
  have hdle : dimOf s ≤ nOf ns * mOf ns * kOf ns := by
    rw [hdim]; exact Nat.mul_le_mul_right _ (clonesL_len ns)
  obtain ⟨p, q, hp1, hpq, hqd, hh⟩ := h_repr ε hε (kOf ns) hK1
  have hq1 : 1 ≤ q := by omega
  have hHd : 0 < 128*(kOf ns)^3*(kOf ns+1)*q^2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hK1 3)) (by omega)) (pow_pos hq1 2)
  have hMle : MOf ε s ≤ (dimOf s+1)*(dimOf s*(2*(dimOf s+1)*(1+8*(nOf ns+2)*(kOf ns+1)^3*
      (128*(kOf ns)^3*(kOf ns+1)*q^2)) + 2))*(128*(kOf ns)^3*(kOf ns+1)*q^2) + 1 := by
    unfold MOf; rw [hns]
    exact M_le ε (nOf ns) (kOf ns) (dimOf s) (p^2) _ (Nat.one_le_pow _ _ hp1) hHd hh
  have hMpos : 0 < MOf ε s := by unfold MOf gridOf; omega
  have hzf := grid_form z (dimOf s) (MOf ε s) hMpos hz hgrid
  have hent := entry_form ns (clonesL ns) (hOf ε (kOf ns)) z (MOf ε s) _ (p^2) hMpos hHd hh hzf
  obtain ⟨hA1, hA2⟩ := arith s.length (encodeRat ε).length ns.length (nOf ns) (kOf ns) (mOf ns)
    (dimOf s) q (p^2) (MOf ε s) (ns.getD 0 0) (ns.getD 2 0) (ns.getD 1 0) hNS hlen
    (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) (min_le_right _ _) (min_le_right _ _)
    hdle hd1 (hqd.trans (den_le ε)) (Nat.pow_le_pow_left hpq 2) hMle
  have hL : ∀ x ∈ (rhoL ns (clonesL ns) (hOf ε (kOf ns)) z).flatMap ratCode,
      x < 2^(40*(s.length + (encodeRat ε).length + 2)) := by
    intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨r, hr, hxr⟩ := hx
    obtain ⟨P, Q, hP, hQ, rfl⟩ := hent r hr
    exact lt_of_le_of_lt (ratCode_le P Q _ hP hQ x hxr) hA1
  have hLlen : ((rhoL ns (clonesL ns) (hOf ε (kOf ns)) z).flatMap ratCode).length = 2 * dimOf s := by
    rw [List.length_flatMap, ← hrlen]
    simp [ratCode, mul_comm]
  unfold witnessBound
  calc _ ≤ _ := len_pack_le _ _ hL
    _ = 2 * dimOf s * (2 * (40*(s.length + (encodeRat ε).length + 2)) + 1) := by rw [hLlen]
    _ ≤ _ := hA2
