-- Prove2me | solution 1 for LefebvreVariations.mub_exists_sixteen
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T21:05:00.23316+00:00
-- url     : https://prove2.me/submissions/86ef591d-49d5-45e8-80a3-d089a839b9f7

import Mathlib
import Definitions.hex_a7.hex_2f.Def_DesignTest_IsMUBFamily

/-! A complete set of 17 mutually unbiased bases of `ℂ¹⁶` (Wootters–Fields).
Basis `0` is the standard basis; basis `r + 1` is `{4⁻¹ • D_r H e_a}` with `H` the Sylvester
matrix, `(H e_a) x = (-1)^{popcount (a &&& x)}`, and `D_r = diag(i^{Q r x})`, `Q r x = xᵀ A_r x mod 4`
for 16 symmetric 0/1 matrices `A_r`. Inner products between the phase bases depend only on
`a xor b`, and each is a sum of powers of `i`; the kernel check counts the exponents in `ℕ`. -/

open GaussianInt

namespace MUBCert16

/-- Gaussian-integer Hermitian product `Σ conj(u j) * v j`. -/
def gip {d : ℕ} (u v : Fin d → GaussianInt) : GaussianInt := ∑ j, star (u j) * v j

noncomputable def mkVec {d : ℕ} (k : ℕ) (u : Fin d → GaussianInt) : EuclideanSpace ℂ (Fin d) :=
  (((Real.sqrt k)⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (fun j => (u j : ℂ))

lemma inner_mkVec {d : ℕ} (k k' : ℕ) (u v : Fin d → GaussianInt) :
    inner ℂ (mkVec k u) (mkVec k' v) =
      (((Real.sqrt k)⁻¹ * (Real.sqrt k')⁻¹ : ℝ) : ℂ) * ((gip u v : GaussianInt) : ℂ) := by
  rw [mkVec, mkVec, inner_smul_left, inner_smul_right, EuclideanSpace.inner_toLp_toLp, gip,
    map_sum]
  simp only [dotProduct, Pi.star_apply, map_mul, toComplex_star, Complex.conj_ofReal,
    Complex.ofReal_mul, RCLike.star_def]
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  congr 1
  funext j
  ring

lemma norm_mkVec {d : ℕ} (k : ℕ) (hk : 0 < k) (u : Fin d → GaussianInt) (h : gip u u = (k : GaussianInt)) :
    ‖mkVec k u‖ = 1 := by
  have h1 := inner_mkVec k k u u
  rw [h, map_natCast] at h1
  have hs : (Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹ * (k : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg k), inv_mul_cancel₀]
    exact_mod_cast hk.ne'
  have h3 : ‖mkVec k u‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, h1, ← hs, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      RCLike.re_to_complex, Complex.ofReal_re]
  have h4 := norm_nonneg (mkVec k u)
  nlinarith

lemma normsq_inner_mkVec {d : ℕ} (k k' : ℕ) (u v : Fin d → GaussianInt) :
    ‖inner ℂ (mkVec k u) (mkVec k' v)‖ ^ 2 = ((gip u v).norm : ℝ) / ((k : ℝ) * k') := by
  rw [inner_mkVec, norm_mul, mul_pow, Complex.norm_real, ← Complex.normSq_eq_norm_sq,
    ← intCast_real_norm, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

/-- From the integer identities to `IsMUBFamily`. -/
theorem isMUB_of {d n : ℕ} (W : Fin n → Fin d → Fin d → GaussianInt) (k : Fin n → ℕ)
    (hk : ∀ r, 0 < k r)
    (horth : ∀ r i j, gip (W r i) (W r j) = if i = j then ((k r : ℕ) : GaussianInt) else 0)
    (hunb : ∀ r s, r ≠ s → ∀ i j, (gip (W r i) (W s j)).norm * d = (k r : ℤ) * k s) :
    ∃ B : Fin n → Fin d → DesignTest.PureVec d, DesignTest.IsMUBFamily B := by
  refine ⟨fun r i => ⟨mkVec (k r) (W r i), ?_⟩, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm]
    exact norm_mkVec _ (hk r) _ (by simpa using horth r i i)
  · intro r
    rw [orthonormal_iff_ite]
    intro i j
    simp only
    rw [inner_mkVec, horth]
    split_ifs with hij
    · have hs : (Real.sqrt (k r))⁻¹ * (Real.sqrt (k r))⁻¹ * (k r : ℝ) = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), inv_mul_cancel₀]
        exact_mod_cast (hk r).ne'
      rw [map_natCast]
      exact_mod_cast hs
    · simp
  · intro r s hrs i j
    simp only
    rw [normsq_inner_mkVec]
    have h := hunb r s hrs i j
    have hd : (d : ℝ) ≠ 0 := by
      rintro h0
      have := hk r
      have h' : ((gip (W r i) (W s j)).norm : ℝ) * d = (k r : ℝ) * k s := by exact_mod_cast h
      rw [h0, mul_zero] at h'
      have : (0 : ℝ) < (k r : ℝ) * k s := by
        have := hk s; positivity
      linarith
    have h' : ((gip (W r i) (W s j)).norm : ℝ) * d = (k r : ℝ) * k s := by exact_mod_cast h
    have hkr : (k r : ℝ) * k s ≠ 0 := by have := hk r; have := hk s; positivity
    rw [div_eq_div_iff hkr hd]
    linarith

end MUBCert16


namespace MUBCert16

/-- `Qn r x = xᵀ A_r x mod 4`, two bits per entry at position `16 r + x` (from `gen.py`). -/
def BIG : ℕ := 8128190716591349471595534036194683953145141817527998549018422091629826351284919051963674217878742151381466056706181795473093233586304886604570185221275648

def Qn (r x : ℕ) : ℕ := (BIG >>> (2 * (16 * r + x))) % 4

/-- Parity of `popcount (c &&& x)` for `c, x < 16`. -/
def parn (c x : ℕ) : ℕ := ((c &&& x) + (c &&& x) / 2 + (c &&& x) / 4 + (c &&& x) / 8) % 2

/-- Exponent of `i` in `conj(u r x) * u s x * chi c x`. -/
def exn (r s c x : ℕ) : ℕ := 4 - Qn r x + Qn s x + 2 * parn c x

def reI (e : ℕ) : ℤ := if e % 4 = 0 then 1 else if e % 4 = 2 then -1 else 0
def imI (e : ℕ) : ℤ := if e % 4 = 1 then 1 else if e % 4 = 3 then -1 else 0

/-- `i ^ e`. -/
def ip (e : ℕ) : GaussianInt := ⟨reI e, imI e⟩

def u (r x : Fin 16) : GaussianInt := ip (Qn r x)

/-- Sylvester sign `(-1)^{popcount (c &&& x)}`. -/
def chi (c x : Fin 16) : GaussianInt := ip (2 * parn c x)

def xr (a b : Fin 16) : Fin 16 := ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩

def e (a x : Fin 16) : GaussianInt := if a = x then 1 else 0

def W : Fin 17 → Fin 16 → Fin 16 → GaussianInt :=
  fun r => Fin.cases (motive := fun _ => Fin 16 → Fin 16 → GaussianInt) e
    (fun r' a x => u r' x * chi a x) r

def k (r : Fin 17) : ℕ := if r = 0 then 1 else 16

/-- Inner product of phase bases `r` and `s`, as a function of `c = a xor b`. -/
def G (r s c : Fin 16) : GaussianInt := ∑ x : Fin 16, ip (exn r s c x)

theorem ip_mul (a b p : ℕ) (ha : a < 4) (hb : b < 4) (hp : p < 2) :
    star (ip a) * ip b * ip (2 * p) = ip (4 - a + b + 2 * p) := by
  interval_cases a <;> interval_cases b <;> interval_cases p <;> decide

theorem ip2_mul (p q : ℕ) (hp : p < 2) (hq : q < 2) : ip (2 * p) * ip (2 * q) = ip (2 * ((p + q) % 2)) := by
  interval_cases p <;> interval_cases q <;> decide

theorem ip2_star (p : ℕ) (hp : p < 2) : star (ip (2 * p)) = ip (2 * p) := by
  interval_cases p <;> decide

theorem norm_ip (n : ℕ) : (ip n).norm = 1 := by
  have h : n % 4 < 4 := Nat.mod_lt _ (by decide)
  simp only [ip, Zsqrtd.norm_def, reI, imI]
  interval_cases h' : n % 4 <;> simp

theorem parn_lt (c x : ℕ) : parn c x < 2 := Nat.mod_lt _ (by decide)
theorem Qn_lt (r x : ℕ) : Qn r x < 4 := Nat.mod_lt _ (by decide)

theorem parn_xor : ∀ a < 16, ∀ b < 16, ∀ x < 16, (parn a x + parn b x) % 2 = parn ((a ^^^ b) % 16) x := by
  decide +kernel

theorem chi_mul (a b x : Fin 16) : chi a x * chi b x = chi (xr a b) x := by
  rw [chi, chi, chi, ip2_mul _ _ (parn_lt _ _) (parn_lt _ _), parn_xor _ a.2 _ b.2 _ x.2]
  rfl

theorem gip_succ (r s a b : Fin 16) : gip (W r.succ a) (W s.succ b) = G r s (xr a b) := by
  simp only [gip, W, Fin.cases_succ, G]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : star (u r x) * star (chi a x) * (u s x * chi b x) =
      star (u r x) * u s x * (chi a x * chi b x) := by
    rw [chi, ip2_star _ (parn_lt _ _)]; ring
  rw [star_mul', h, chi_mul, u, u, chi, exn]
  exact ip_mul _ _ _ (Qn_lt _ _) (Qn_lt _ _) (parn_lt _ _)

/-! The kernel check. `ab e = (reI e + 1) + 64 * (imI e + 1)`, so the sum `Tk r s c` of
`ab` over the 16 exponents of `G r s c` stores `re G + 16` and `im G + 16` in base 64. -/

def abA (e : ℕ) : ℕ := if e % 4 = 0 then 2 else if e % 4 = 2 then 0 else 1
def abB (e : ℕ) : ℕ := if e % 4 = 1 then 2 else if e % 4 = 3 then 0 else 1

def ab (e : ℕ) : ℕ := (21004610 >>> (8 * (e % 4))) % 256

def Tk (r s c : ℕ) : ℕ :=
    ab (exn r s c 0) +
    ab (exn r s c 1) +
    ab (exn r s c 2) +
    ab (exn r s c 3) +
    ab (exn r s c 4) +
    ab (exn r s c 5) +
    ab (exn r s c 6) +
    ab (exn r s c 7) +
    ab (exn r s c 8) +
    ab (exn r s c 9) +
    ab (exn r s c 10) +
    ab (exn r s c 11) +
    ab (exn r s c 12) +
    ab (exn r s c 13) +
    ab (exn r s c 14) +
    ab (exn r s c 15)

def okk (r s c : ℕ) : Bool :=
  if r = s then Tk r s c == (if c = 0 then 1056 else 1040)
  else ((Tk r s c % 64 : ℕ) - 16 : ℤ) ^ 2 + ((Tk r s c / 64 : ℕ) - 16 : ℤ) ^ 2 == 16

def L16 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem check : (L16.all fun r => L16.all fun s => L16.all fun c => okk r s c) = true := by
  decide +kernel

theorem mem_L16 : ∀ n < 16, n ∈ L16 := by decide

theorem okk_true (r s c : Fin 16) : okk r s c = true := by
  have h := check
  simp only [List.all_eq_true] at h
  exact h _ (mem_L16 _ r.2) _ (mem_L16 _ s.2) _ (mem_L16 _ c.2)

theorem ab_eq (e : ℕ) : ab e = abA e + 64 * abB e := by
  have h : e % 4 < 4 := Nat.mod_lt _ (by decide)
  simp only [ab, abA, abB]
  interval_cases h' : e % 4 <;> simp

theorem reI_eq (e : ℕ) : reI e = (abA e : ℤ) - 1 := by
  simp only [reI, abA]; split_ifs <;> simp_all

theorem imI_eq (e : ℕ) : imI e = (abB e : ℤ) - 1 := by
  simp only [imI, abB]; split_ifs <;> simp_all

theorem abA_le (e : ℕ) : abA e ≤ 2 := by simp only [abA]; split_ifs <;> omega

theorem re_sum {ι : Type} (t : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem im_sum {ι : Type} (t : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ t, f i).im = ∑ i ∈ t, (f i).im := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem Tk_eq (r s c : ℕ) : Tk r s c = ∑ x : Fin 16, ab (exn r s c x) := by
  rw [Fin.sum_univ_eq_sum_range (fun x => ab (exn r s c x)) 16]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Tk]
  ring

theorem G_eq (r s c : Fin 16) :
    G r s c = ⟨((Tk r s c % 64 : ℕ) : ℤ) - 16, ((Tk r s c / 64 : ℕ) : ℤ) - 16⟩ := by
  set SA := ∑ x : Fin 16, abA (exn r s c x)
  set SB := ∑ x : Fin 16, abB (exn r s c x)
  have hT : Tk r s c = SA + 64 * SB := by
    rw [Tk_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => ab_eq _
  have hA : SA < 64 := by
    have : SA ≤ ∑ _x : Fin 16, 2 := Finset.sum_le_sum fun x _ => abA_le _
    simp at this; omega
  have h1 : Tk r s c % 64 = SA := by rw [hT, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hA]
  have h2 : Tk r s c / 64 = SB := by rw [hT]; omega
  rw [h1, h2]
  ext
  · simp only [G, re_sum, ip, reI_eq, SA]; push_cast; simp [Finset.sum_sub_distrib]
  · simp only [G, im_sum, ip, imI_eq, SB]; push_cast; simp [Finset.sum_sub_distrib]

theorem hG_orth (r a b : Fin 16) : G r r (xr a b) = if a = b then 16 else 0 := by
  have h := okk_true r r (xr a b)
  simp only [okk, if_true] at h
  rw [G_eq]
  have hx : ((xr a b : Fin 16) : ℕ) = 0 ↔ a = b := by
    constructor
    · intro h0
      have : ∀ a b : Fin 16, (a.val ^^^ b.val) % 16 = 0 → a = b := by decide
      exact this a b h0
    · rintro rfl; simp [xr]
  by_cases hab : a = b
  · rw [if_pos (hx.2 hab)] at h
    rw [if_pos hab, beq_iff_eq.mp h]; rfl
  · rw [if_neg (fun h0 => hab (hx.1 h0))] at h
    rw [if_neg hab, beq_iff_eq.mp h]; rfl

theorem hG_unb (r s c : Fin 16) (hrs : r ≠ s) : (G r s c).norm = 16 := by
  have h := okk_true r s c
  have hrs' : (r : ℕ) ≠ s := fun h' => hrs (Fin.ext h')
  simp only [okk, if_neg hrs', beq_iff_eq] at h
  rw [G_eq, Zsqrtd.norm_def]
  simp only
  nlinarith [h]

theorem gip_e_left (a : Fin 16) (v : Fin 16 → GaussianInt) : gip (e a) v = v a := by
  simp only [gip, e]
  rw [Finset.sum_eq_single a (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

theorem gip_e_right (b : Fin 16) (v : Fin 16 → GaussianInt) : gip v (e b) = star (v b) := by
  simp [gip, e]

theorem k_succ (r : Fin 16) : k r.succ = 16 := by simp [k]

theorem hk : ∀ r, 0 < k r := by decide

theorem horth : ∀ r i j, gip (W r i) (W r j) = if i = j then ((k r : ℕ) : GaussianInt) else 0 := by
  intro r
  refine Fin.cases (fun i j => ?_) (fun r' i j => ?_) r
  · simp only [W, Fin.cases_zero, gip_e_left, e, k, if_true, Nat.cast_one]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · rw [gip_succ, hG_orth, k_succ]
    rfl

theorem hunb : ∀ r s, r ≠ s → ∀ i j, (gip (W r i) (W s j)).norm * 16 = (k r : ℤ) * k s := by
  intro r s
  cases r using Fin.cases <;> cases s using Fin.cases <;> intro hrs i j
  · exact absurd rfl hrs
  · simp only [W, Fin.cases_zero, Fin.cases_succ, gip_e_left, Zsqrtd.norm_mul, u, chi, norm_ip, k]
    norm_num
  · simp only [W, Fin.cases_zero, Fin.cases_succ, gip_e_right, Zsqrtd.norm_conj, Zsqrtd.norm_mul,
      u, chi, norm_ip, k]
    norm_num
  · rw [gip_succ, hG_unb _ _ _ (fun h => hrs (congrArg Fin.succ h)), k_succ, k_succ]
    norm_num

end MUBCert16

theorem solution :
    ∃ B : Fin 17 → Fin 16 → DesignTest.PureVec 16, DesignTest.IsMUBFamily B :=
  MUBCert16.isMUB_of MUBCert16.W MUBCert16.k MUBCert16.hk MUBCert16.horth MUBCert16.hunb
