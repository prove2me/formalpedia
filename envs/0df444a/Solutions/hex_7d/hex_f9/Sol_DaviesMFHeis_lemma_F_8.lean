-- Prove2me | solution 1 for DaviesMFHeis.lemma_F_8
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T01:32:08.458877+00:00
-- url     : https://prove2.me/submissions/ec997b35-bd38-49fc-a722-da998e85fc68

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Definitions.hex_84.hex_4b.Def_DaviesMFHeis_Tensors
noncomputable section
set_option maxHeartbeats 3200000
section
section
namespace PaperLib.RepresentationTheory.SU2
noncomputable def racahCoefficient (m n k i j s : ℕ) : ℝ :=
  if k ≤ m ∧ k ≤ n ∧ i ≤ m ∧ j ≤ n ∧ s ≤ m + n - 2 * k ∧ i + j = k + s then
    let d := m + n - 2 * k
    let fac (t : ℕ) : ℝ := t.factorial
    Real.sqrt (((d + 1 : ℕ) : ℝ) * fac k * fac (m - k) * fac (n - k) / fac (m + n - k + 1) *
      (fac (m - i) * fac i * fac (n - j) * fac j * fac (d - s) * fac s)) *
      ∑ z ∈ Finset.range (k + 1),
        if z ≤ i ∧ z ≤ n - j ∧ k + i ≤ m + z ∧ k ≤ j + z then
          (-1 : ℝ) ^ z / (fac z * fac (k - z) * fac (i - z) * fac (n - j - z) *
            fac (m + z - (k + i)) * fac (j + z - k))
        else 0
  else 0
theorem racahCoefficient_eq_zero_of_weight {m n k i j s : ℕ} (h : i + j ≠ k + s) :
    racahCoefficient m n k i j s = 0 := by simp [racahCoefficient, h]
end PaperLib.RepresentationTheory.SU2
end
end
section
namespace DaviesPort.ExplicitTensors
open DaviesMFHeis PaperLib.RepresentationTheory.SU2
private theorem facZ_cast (z : ℤ) (n : ℕ) (h : z = n) :
    facZ z = (n.factorial : ℝ) := by subst z; simp [facZ]
private theorem invFacZ_cast (z : ℤ) (n : ℕ) (h : z = n) :
    invFacZ z = (n.factorial : ℝ)⁻¹ := by subst z; simp [invFacZ,one_div]
private theorem invFacZ_negative {z : ℤ} (h : z < 0) : invFacZ z = 0 := by
  simp [invFacZ,not_le.mpr h]
private theorem racahSummand (m n k i j r : ℕ) (hr : r ≤ k) :
    (-1 : ℝ)^r * invFacZ r * invFacZ ((k:ℤ)-r) * invFacZ ((i:ℤ)-r) *
      invFacZ ((n:ℤ)-j-r) * invFacZ ((m:ℤ)+r-(k+i)) * invFacZ ((j:ℤ)+r-k) =
    if r ≤ i ∧ r ≤ n-j ∧ k+i ≤ m+r ∧ k ≤ j+r ∧ j ≤ n then
      (-1 : ℝ)^r / ((r.factorial:ℝ) * (k-r).factorial * (i-r).factorial *
        (n-j-r).factorial * (m+r-(k+i)).factorial * (j+r-k).factorial) else 0 := by
  split_ifs with h
  · rw [invFacZ_cast _ r rfl, invFacZ_cast _ (k-r) (by omega),
      invFacZ_cast _ (i-r) (by omega), invFacZ_cast _ (n-j-r) (by omega),
      invFacZ_cast _ (m+r-(k+i)) (by omega),invFacZ_cast _ (j+r-k) (by omega)]
    simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  · push Not at h
    by_cases hi : i < r
    · rw [invFacZ_negative (show (i:ℤ)-r < 0 by omega)]; ring
    by_cases hn : (n:ℤ)-j-r < 0
    · rw [invFacZ_negative hn]; ring
    by_cases hm : (m:ℤ)+r-(k+i) < 0
    · rw [invFacZ_negative hm]; ring
    rw [invFacZ_negative (show (j:ℤ)+r-k < 0 by omega)]; ring
theorem cgD_eq_racah (m n k i j s : ℕ)
    (hk₁ : k ≤ m) (hk₂ : k ≤ n) (hi : i ≤ m) (hj : j ≤ n) (hs : s ≤ m+n-2*k) :
    let d := m+n-2*k
    cgD m ((m:ℤ)-2*i) n ((n:ℤ)-2*j) d ((d:ℤ)-2*s) = racahCoefficient m n k i j s := by
  intro d
  have hd : (d:ℤ) = (m:ℤ)+n-2*k := by dsimp [d]; omega
  by_cases hw : i+j=k+s
  · have hpar : Even ((m:ℤ)+n+d) ∧ Even ((m:ℤ)+((m:ℤ)-2*i)) ∧
       Even ((n:ℤ)+((n:ℤ)-2*j)) ∧ Even ((d:ℤ)+((d:ℤ)-2*s)) :=
      ⟨⟨(m:ℤ)+n-k,by omega⟩,⟨(m:ℤ)-i,by omega⟩,⟨(n:ℤ)-j,by omega⟩,⟨(d:ℤ)-s,by omega⟩⟩
    rw [cgD, if_pos ⟨by omega,hpar⟩, racahCoefficient,if_pos ⟨hk₁,hk₂,hi,hj,hs,hw⟩]
    dsimp only
    rw [facZ_cast _ (m-k) (by omega),facZ_cast _ (n-k) (by omega),facZ_cast _ k (by omega),
        invFacZ_cast _ (m+n-k+1) (by omega)]
    rw [facZ_cast _ (d-s) (by omega),facZ_cast _ s (by omega),
        facZ_cast _ i (by omega),facZ_cast _ (m-i) (by omega),
        facZ_cast _ j (by omega),facZ_cast _ (n-j) (by omega)]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    · congr 1
      dsimp [d]
      push_cast
      ring
    · have hex (r : ℕ) :
          ((↑m + ↑n - (d:ℤ)) / 2 - r) = (k:ℤ)-r ∧
          ((↑m - ((m:ℤ)-2*i)) / 2 - r) = (i:ℤ)-r ∧
          ((↑n + ((n:ℤ)-2*j)) / 2 - r) = (n:ℤ)-j-r ∧
          ((↑d - ↑n + ((m:ℤ)-2*i)) / 2 + r) = (m:ℤ)+r-(k+i) ∧
          ((↑d - ↑m - ((n:ℤ)-2*j)) / 2 + r) = (j:ℤ)+r-k := by omega
      simp only [(hex _).1,(hex _).2.1,(hex _).2.2.1,(hex _).2.2.2.1,(hex _).2.2.2.2]
      symm
      apply Finset.sum_subset_zero_on_sdiff (by intro a ha; simp only [Finset.mem_range] at *; omega)
      · intro r hr
        have hnot := (Finset.mem_sdiff.mp hr).2
        simp only [Finset.mem_range] at hnot
        rw [invFacZ_negative (show (k:ℤ)-r < 0 by omega)]
        ring
      · intro r hr
        have hh := racahSummand m n k i j r (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hr)
        simpa only [hj,and_true] using hh.symm
  · rw [cgD, if_neg (by rintro ⟨he,-⟩; omega), racahCoefficient_eq_zero_of_weight hw]
end DaviesPort.ExplicitTensors
end
section
section
namespace Papers.arxiv_2607_21798
namespace AngularSymbol
def phase (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1
def validMag (j : ℕ) (m : ℤ) : Prop :=
  -(j : ℤ) ≤ m ∧ m ≤ j ∧ ((j : ℤ)+m) % 2 = 0
instance (j : ℕ) (m : ℤ) : Decidable (validMag j m) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def triangle (x y z : ℕ) : Prop :=
  x ≤ y+z ∧ y ≤ z+x ∧ z ≤ x+y ∧ (x+y+z)%2 = 0
instance (x y z : ℕ) : Decidable (triangle x y z) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
def bond (x y z : ℕ) : ℕ := (x+y-z)/2
def occupation (j : ℕ) (m : ℤ) : ℕ := (((j : ℤ)+m)/2).toNat
def weightFactor (j : ℕ) (m : ℤ) : ℕ :=
  (occupation j m).factorial * (occupation j (-m)).factorial
noncomputable def weightScale (j : ℕ) (m : ℤ) : ℝ :=
  Real.sqrt (weightFactor j m)
noncomputable def triangleScale (x y z : ℕ) : ℝ :=
  let a := bond x y z
  let b := bond y z x
  let c := bond z x y
  Real.sqrt (a.factorial * b.factorial * c.factorial * (a+b+c+1).factorial : ℕ)
def bracketCoeff (a b c x y z : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (a+1), ∑ s ∈ Finset.range (b+1), ∑ t ∈ Finset.range (c+1),
    if a-r+t = x ∧ b-s+r = y ∧ c-t+s = z then
      (-1 : ℤ) ^ (r+s+t) * a.choose r * b.choose s * c.choose t
    else 0
def threeJNumerator (x y z : ℕ) (mx my mz : ℤ) : ℤ :=
  if triangle x y z ∧ validMag x mx ∧ validMag y my ∧ validMag z mz ∧ mx+my+mz = 0 then
    bracketCoeff (bond x y z) (bond y z x) (bond z x y)
      (occupation x mx) (occupation y my) (occupation z mz)
  else 0
noncomputable def threeJ (x y z : ℕ) (mx my mz : ℤ) : ℝ :=
  (threeJNumerator x y z mx my mz : ℝ) * weightScale x mx * weightScale y my *
    weightScale z mz / triangleScale x y z
noncomputable def clebschGordan (x y z : ℕ) (mx my mz : ℤ) : ℝ :=
  (phase (((x : ℤ)-y+mz)/2) : ℝ) * Real.sqrt (z+1 : ℝ) * threeJ x y z mx my (-mz)
def printedNumerator (x y z : ℕ) (mx my mz : ℤ) : ℤ :=
  phase (((x : ℤ)-y+mz)/2) * phase (((x : ℤ)-y-mz)/2) * threeJNumerator x y z mx my mz
noncomputable def printedThreeJ (x y z : ℕ) (mx my mz : ℤ) : ℝ :=
  (printedNumerator x y z mx my mz : ℝ) * weightScale x mx * weightScale y my *
    weightScale z mz / triangleScale x y z
theorem threeJ_eq_zero_of_sum_ne {x y z : ℕ} {mx my mz : ℤ} (h : mx + my + mz ≠ 0) :
    threeJ x y z mx my mz = 0 := by simp [threeJ, threeJNumerator, h]
theorem weightScale_neg (j : ℕ) (m : ℤ) : weightScale j (-m) = weightScale j m := by
  simp [weightScale, weightFactor, mul_comm]
theorem weightScale_sq (j : ℕ) (m : ℤ) : weightScale j m ^ 2 = weightFactor j m :=
  Real.sq_sqrt (Nat.cast_nonneg _)
theorem bracketCoeff_cycle (a b c x y z : ℕ) :
    bracketCoeff a b c x y z = bracketCoeff b c a y z x := by
  unfold bracketCoeff
  rw [Finset.sum_comm (s := Finset.range (a+1)) (t := Finset.range (b+1))]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm (s := Finset.range (a+1)) (t := Finset.range (c+1))]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : a-r+t = x ∧ b-s+r = y ∧ c-t+s = z
  · rw [if_pos h, if_pos ⟨h.2.1, h.2.2, h.1⟩, show r+s+t = s+t+r by omega]
    ring
  · rw [if_neg h, if_neg (fun h' ↦ h ⟨h'.2.2, h'.1, h'.2.1⟩)]
theorem triangleScale_cycle (x y z : ℕ) : triangleScale x y z = triangleScale y z x := by
  simp only [triangleScale, add_assoc, mul_assoc, add_comm, mul_comm]
theorem threeJ_cycle (x y z : ℕ) (mx my mz : ℤ) :
    threeJ x y z mx my mz = threeJ y z x my mz mx := by
  have hc : triangle x y z ∧ validMag x mx ∧ validMag y my ∧ validMag z mz ∧ mx+my+mz = 0 ↔
      triangle y z x ∧ validMag y my ∧ validMag z mz ∧ validMag x mx ∧ my+mz+mx = 0 := by
    simp only [triangle, validMag]
    omega
  have hr : threeJNumerator x y z mx my mz = threeJNumerator y z x my mz mx := by
    simp only [threeJNumerator, hc]
    split
    · exact bracketCoeff_cycle _ _ _ _ _ _
    · rfl
  rw [threeJ, threeJ, hr, triangleScale_cycle x y z]
  ring
theorem weightScale_pos (j : ℕ) (m : ℤ) : 0 < weightScale j m := by
  apply Real.sqrt_pos.mpr
  exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
theorem triangleScale_pos (x y z : ℕ) : 0 < triangleScale x y z := by
  apply Real.sqrt_pos.mpr
  exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _)
    (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)
end AngularSymbol
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798.AngularSymbol
theorem validMag_neg (j : ℕ) (m : ℤ) : validMag j (-m) ↔ validMag j m := by
  simp only [validMag]
  omega
theorem occupation_add_neg {j : ℕ} {m : ℤ} (h : validMag j m) :
    occupation j m + occupation j (-m) = j := by
  simp only [occupation, validMag] at h ⊢
  omega
private theorem bonds {x y z : ℕ} (h : triangle x y z) :
    bond x y z + bond z x y = x ∧ bond x y z + bond y z x = y ∧
      bond y z x + bond z x y = z ∧
      bond x y z + bond y z x + bond z x y = (x+y+z)/2 := by
  simp only [triangle, bond] at h ⊢
  omega
private theorem parity_reverse {r s t a b c : ℕ} (hr : r ≤ a) (hs : s ≤ b) (ht : t ≤ c) :
    (-1 : ℤ)^((a-r)+(b-s)+(c-t)) = (-1 : ℤ)^(a+b+c) * (-1 : ℤ)^(r+s+t) := by
  have h : a+b+c+(r+s+t) = ((a-r)+(b-s)+(c-t)) + 2*(r+s+t) := by omega
  rw [← pow_add, h, pow_add (-1 : ℤ) _ (2*(r+s+t)), pow_mul]
  norm_num
private theorem reflect_range {A : Type*} [AddCommMonoid A] (a : ℕ) (F : ℕ → A) :
    (∑ k ∈ Finset.range (a+1), F (a-k)) = ∑ k ∈ Finset.range (a+1), F k := by
  simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect F (a+1)
private theorem bracket_term {a b c x y z r s t : ℕ}
    (hx : x ≤ a + c) (hy : y ≤ a + b) (hz : z ≤ b + c)
    (hr : r ≤ a) (hs : s ≤ b) (ht : t ≤ c) :
    (if a-(a-r)+(c-t) = a+c-x ∧ b-(b-s)+(a-r) = a+b-y ∧ c-(c-t)+(b-s) = b+c-z then
      (-1 : ℤ)^((a-r)+(b-s)+(c-t)) * a.choose (a-r) * b.choose (b-s) * c.choose (c-t)
    else 0) = (-1 : ℤ)^(a+b+c) *
      (if a-r+t = x ∧ b-s+r = y ∧ c-t+s = z then
        (-1 : ℤ)^(r+s+t) * a.choose r * b.choose s * c.choose t else 0) := by
  have hiff : a-(a-r)+(c-t) = a+c-x ∧ b-(b-s)+(a-r) = a+b-y ∧ c-(c-t)+(b-s) = b+c-z ↔
      a-r+t = x ∧ b-s+r = y ∧ c-t+s = z := by omega
  by_cases h : a-r+t = x ∧ b-s+r = y ∧ c-t+s = z
  · rw [if_pos h, if_pos (hiff.mpr h), Nat.choose_symm hr, Nat.choose_symm hs,
      Nat.choose_symm ht, parity_reverse hr hs ht]
    ring
  · rw [if_neg h, if_neg (fun hh ↦ h (hiff.mp hh)), mul_zero]
private theorem bracket_complement (a b c x y z : ℕ)
    (hx : x ≤ a + c) (hy : y ≤ a + b) (hz : z ≤ b + c) :
    bracketCoeff a b c (a+c-x) (a+b-y) (b+c-z) = (-1 : ℤ)^(a+b+c) * bracketCoeff a b c x y z := by
  rw [bracketCoeff, bracketCoeff, Finset.mul_sum, ← reflect_range a]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mul_sum, ← reflect_range b]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum, ← reflect_range c]
  apply Finset.sum_congr rfl
  intro t ht
  exact bracket_term hx hy hz (by simpa using hr) (by simpa using hs) (by simpa using ht)
theorem numerator_neg (x y z : ℕ) (mx my mz : ℤ) :
    threeJNumerator x y z (-mx) (-my) (-mz) = (-1 : ℤ)^((x+y+z)/2) *
      threeJNumerator x y z mx my mz := by
  have hc : triangle x y z ∧ validMag x (-mx) ∧ validMag y (-my) ∧ validMag z (-mz) ∧
      -mx + -my + -mz = 0 ↔
      triangle x y z ∧ validMag x mx ∧ validMag y my ∧ validMag z mz ∧ mx+my+mz = 0 := by
    simp only [validMag_neg, ← neg_add, neg_eq_zero]
  simp only [threeJNumerator, hc]
  split
  · rename_i h
    obtain ⟨hx,hy,hz,hsum⟩ := bonds h.1
    have h₁ := occupation_add_neg h.2.1
    have h₂ := occupation_add_neg h.2.2.1
    have h₃ := occupation_add_neg h.2.2.2.1
    have ex : occupation x (-mx) = bond x y z + bond z x y - occupation x mx := by omega
    have ey : occupation y (-my) = bond x y z + bond y z x - occupation y my := by omega
    have ez : occupation z (-mz) = bond y z x + bond z x y - occupation z mz := by omega
    rw [ex, ey, ez]
    rw [bracket_complement _ _ _ _ _ _ (by omega) (by omega) (by omega), hsum]
  · simp
theorem threeJ_neg (x y z : ℕ) (mx my mz : ℤ) :
    threeJ x y z (-mx) (-my) (-mz) = (-1 : ℝ)^((x+y+z)/2) * threeJ x y z mx my mz := by
  rw [threeJ, threeJ, numerator_neg]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, weightScale_neg]
  ring
private theorem bracket_flip_swap (a b c x y z : ℕ)
    (hx : x ≤ a + c) (hy : y ≤ a + b) (hz : z ≤ b + c) :
    bracketCoeff a c b (a+b-y) (a+c-x) (b+c-z) = bracketCoeff a b c x y z := by
  unfold bracketCoeff
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_comm (s := Finset.range (c+1)) (t := Finset.range (b+1))]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Finset.mem_range] at hr hs ht
  by_cases h : a-r+t = x ∧ b-s+r = y ∧ c-t+s = z
  · rw [if_pos h, if_pos (by omega), show r+t+s=r+s+t by omega]
    ring
  · rw [if_neg h, if_neg (by omega)]
private theorem numerator_flip_swap (x y z : ℕ) (mx my mz : ℤ) :
    threeJNumerator y x z (-my) (-mx) (-mz) = threeJNumerator x y z mx my mz := by
  have hc : triangle y x z ∧ validMag y (-my) ∧ validMag x (-mx) ∧ validMag z (-mz) ∧
      -my + -mx + -mz = 0 ↔
      triangle x y z ∧ validMag x mx ∧ validMag y my ∧ validMag z mz ∧ mx+my+mz = 0 := by
    have tr : triangle y x z ↔ triangle x y z := by
      unfold triangle
      rw [Nat.add_comm y x]
      omega
    simp only [tr, validMag_neg]
    constructor <;> rintro ⟨h₁,h₂,h₃,h₄,h₅⟩ <;> exact ⟨h₁,h₃,h₂,h₄,by omega⟩
  simp only [threeJNumerator, hc]
  split
  · rename_i h
    obtain ⟨hx,hy,hz,_⟩ := bonds h.1
    have h₁ := occupation_add_neg h.2.1
    have h₂ := occupation_add_neg h.2.2.1
    have h₃ := occupation_add_neg h.2.2.2.1
    have ex : occupation x (-mx) = bond x y z + bond z x y - occupation x mx := by omega
    have ey : occupation y (-my) = bond x y z + bond y z x - occupation y my := by omega
    have ez : occupation z (-mz) = bond y z x + bond z x y - occupation z mz := by omega
    have hsym (i j k : ℕ) : bond i j k = bond j i k := by simp only [bond, Nat.add_comm i j]
    rw [hsym y x z, hsym x z y, hsym z y x, ex, ey, ez]
    exact bracket_flip_swap _ _ _ _ _ _ (by omega) (by omega) (by omega)
  · rfl
theorem threeJ_swap (x y z : ℕ) (mx my mz : ℤ) :
    threeJ x y z mx my mz = (-1 : ℝ)^((x+y+z)/2) * threeJ y x z my mx mz := by
  have hsym (i j k : ℕ) : bond i j k = bond j i k := by simp only [bond, Nat.add_comm i j]
  have hd : triangleScale y x z = triangleScale x y z := by
    simp only [triangleScale, hsym y x z, hsym x z y, hsym z y x, add_assoc, add_comm,
      mul_assoc, mul_comm, add_left_comm, mul_left_comm]
  calc
    _ = threeJ y x z (-my) (-mx) (-mz) := by
      simp only [threeJ, numerator_flip_swap, weightScale_neg, hd]
      ring
    _ = _ := by rw [threeJ_neg, Nat.add_comm y x]
theorem phase_add (a b : ℤ) : phase (a+b) = phase a * phase b := by
  unfold phase
  split_ifs <;> omega
theorem phase_nat (a : ℕ) : phase a = (-1 : ℤ)^a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.cast_succ, phase_add, ih, pow_succ]; rfl
end Papers.arxiv_2607_21798.AngularSymbol
end
end
section
section
namespace Papers.arxiv_2607_21798.AngularSymbol
open PaperLib.RepresentationTheory.SU2
private def inRange (m n k i j r : ℕ) : Prop :=
  r ≤ i ∧ r ≤ n-j ∧ k+i ≤ m+r ∧ k ≤ j+r
private instance (m n k i j r : ℕ) : Decidable (inRange m n k i j r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
private def binomialTerm (m n k i j r : ℕ) : ℤ :=
  if inRange m n k i j r then
    (-1 : ℤ)^r * k.choose r * (n-k).choose (j+r-k) * (m-k).choose (m+r-(k+i))
  else 0
private theorem signed_bracket (m n k i j s : ℕ) (hk₁ : k ≤ m) (hk₂ : k ≤ n)
    (hi : i ≤ m) (hj : j ≤ n) (hw : i + j = k + s) :
    phase ((m : ℤ)-k-s) * bracketCoeff k (n-k) (m-k) (m-i) (n-j) s =
      ∑ r ∈ Finset.range (k+1), binomialTerm m n k i j r := by
  simp only [bracketCoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [Finset.mem_range] at hr
  by_cases h : inRange m n k i j r
  · rw [binomialTerm, if_pos h]
    unfold inRange at h
    let v := j+r-k
    let w := m+r-(k+i)
    have hv : v ≤ n-k := by dsimp [v]; omega
    have hW : w ≤ m-k := by dsimp [w]; omega
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single w]
      · rw [if_pos (by dsimp [v, w]; omega)]
        have hp : phase ((m : ℤ)-k-s) * (-1 : ℤ)^(r+v+w) = (-1 : ℤ)^r := by
          rw [← phase_nat, ← phase_nat, ← phase_add]
          unfold phase
          dsimp [v, w]
          split <;> split <;> omega
        change _ = (-1 : ℤ)^r * k.choose r * (n-k).choose v * (m-k).choose w
        rw [← hp]
        ring
      · intro t ht hne
        simp only [Finset.mem_range] at ht
        rw [if_neg (by dsimp [v, w] at *; omega), mul_zero]
      · intro he
        simp only [Finset.mem_range] at he
        omega
    · intro u hu hne
      simp only [Finset.mem_range] at hu
      apply Finset.sum_eq_zero
      intro t ht
      simp only [Finset.mem_range] at ht
      rw [if_neg (by dsimp [v] at *; omega), mul_zero]
    · intro he
      simp only [Finset.mem_range] at he
      omega
  · rw [binomialTerm, if_neg h]
    unfold inRange at h
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro t ht
    simp only [Finset.mem_range] at hu ht
    rw [if_neg (by omega), mul_zero]
private def fac (t : ℕ) : ℝ := t.factorial
private theorem fac_pos (t : ℕ) : 0 < fac t := by
  unfold fac
  exact_mod_cast Nat.factorial_pos t
private theorem choose_as_quotient (a b : ℕ) (h : b ≤ a) :
    (a.choose b : ℝ) = fac a / (fac b * fac (a-b)) := by
  apply (eq_div_iff (mul_pos (fac_pos _) (fac_pos _)).ne').mpr
  rw [← mul_assoc]
  unfold fac
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
private noncomputable def racahTerm (m n k i j r : ℕ) : ℝ :=
  if inRange m n k i j r then
    (-1 : ℝ)^r / (fac r * fac (k-r) * fac (i-r) * fac (n-j-r) *
      fac (m+r-(k+i)) * fac (j+r-k))
  else 0
private theorem binomial_as_racah (m n k i j r : ℕ) (hk₁ : k ≤ m) (hk₂ : k ≤ n)
    (hj : j ≤ n) (hr : r ≤ k) :
    (binomialTerm m n k i j r : ℝ) =
      fac k * fac (m-k) * fac (n-k) * racahTerm m n k i j r := by
  by_cases h : inRange m n k i j r
  · simp only [binomialTerm, racahTerm, h, ite_true, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast]
    unfold inRange at h
    rw [choose_as_quotient _ _ hr, choose_as_quotient _ _ (by omega),
      choose_as_quotient _ _ (by omega), show (n-k)-(j+r-k)=n-j-r by omega,
      show (m-k)-(m+r-(k+i))=i-r by omega]
    ring
  · simp [binomialTerm, racahTerm, h]
private theorem mag_desc (x i : ℕ) (h : i ≤ x) :
    validMag x ((x : ℤ)-2*i) ∧ occupation x ((x : ℤ)-2*i) = x-i ∧
      occupation x (-((x : ℤ)-2*i)) = i := by
  simp only [validMag, occupation]
  omega
private theorem scale_desc (x i : ℕ) (h : i ≤ x) :
    weightScale x ((x : ℤ)-2*i)^2 = fac (x-i)*fac i := by
  rw [weightScale_sq, weightFactor, (mag_desc x i h).2.1, (mag_desc x i h).2.2, Nat.cast_mul]
  rfl
theorem clebschGordan_eq_racahCoefficient (m n k i j s : ℕ) (hk₁ : k ≤ m) (hk₂ : k ≤ n)
    (hi : i ≤ m) (hj : j ≤ n) (hs : s ≤ m + n - 2 * k) :
    let d := m + n - 2 * k
    clebschGordan m n d ((m : ℤ)-2*i) ((n : ℤ)-2*j) ((d : ℤ)-2*s) =
      racahCoefficient m n k i j s := by
  intro d
  have hd : (d : ℤ) = (m : ℤ)+n-2*k := by dsimp [d]; omega
  have hb₁ : bond m n d = k := by unfold bond; omega
  have hb₂ : bond n d m = n-k := by unfold bond; omega
  have hb₃ : bond d m n = m-k := by unfold bond; omega
  by_cases hw : i+j=k+s
  · have htri : triangle m n d := by unfold triangle; omega
    have hm₁ := mag_desc m i hi
    have hm₂ := mag_desc n j hj
    have hm₃ := mag_desc d s hs
    have hsum : ((m : ℤ)-2*i)+((n : ℤ)-2*j)+(-((d : ℤ)-2*s))=0 := by omega
    have hphase : ((m : ℤ)-n+((d : ℤ)-2*s))/2 = (m : ℤ)-k-s := by omega
    let A := fac k * fac (m-k) * fac (n-k)
    let B := fac (m-i) * fac i * fac (n-j) * fac j * fac (d-s) * fac s
    let D := fac (m+n-k+1)
    have hA : 0 < A := mul_pos (mul_pos (fac_pos _) (fac_pos _)) (fac_pos _)
    have hD : 0 < D := fac_pos _
    have hT : triangleScale m n d ^ 2 = A * D := by
      unfold triangleScale
      rw [hb₁, hb₂, hb₃, Real.sq_sqrt (by positivity),
        show k+(n-k)+(m-k)+1 = m+n-k+1 by omega]
      simp only [Nat.cast_mul]
      dsimp [A, D, fac]
      ring
    let W := weightScale m ((m : ℤ)-2*i) * weightScale n ((n : ℤ)-2*j) *
      weightScale d ((d : ℤ)-2*s)
    have hW : W ^ 2 = B := by
      simp only [W, mul_pow, scale_desc m i hi, scale_desc n j hj, scale_desc d s hs, B]
      ring
    have hS : Real.sqrt (d+1 : ℝ) * W / triangleScale m n d * A =
        Real.sqrt ((d+1 : ℝ)*A/D*B) := by
      apply (sq_eq_sq₀ (mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg (weightScale_pos _ _).le (weightScale_pos _ _).le)
          (weightScale_pos _ _).le)) (triangleScale_pos _ _ _).le) hA.le) (Real.sqrt_nonneg _)).mp
      have hB : 0 ≤ B := hW ▸ sq_nonneg W
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), hW, hT,
        Real.sq_sqrt (by positivity)]
      field_simp [hA.ne', hD.ne']
    have hnum := signed_bracket m n k i j s hk₁ hk₂ hi hj hw
    have hr : ((phase ((m : ℤ)-k-s) : ℤ) : ℝ) *
        (bracketCoeff k (n-k) (m-k) (m-i) (n-j) s : ℝ) =
        A * ∑ r ∈ Finset.range (k+1), racahTerm m n k i j r := by
      rw [← Int.cast_mul, hnum, Int.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      exact binomial_as_racah _ _ _ _ _ _ hk₁ hk₂ hj (by simpa only [Finset.mem_range,
        Nat.lt_succ_iff] using hr)
    rw [clebschGordan, hphase, threeJ, threeJNumerator, if_pos
      ⟨htri, hm₁.1, hm₂.1, (validMag_neg _ _).mpr hm₃.1, hsum⟩,
      hb₁, hb₂, hb₃, hm₁.2.1, hm₂.2.1, hm₃.2.2, weightScale_neg]
    calc
      _ = Real.sqrt (d+1 : ℝ) * W / triangleScale m n d *
          (((phase ((m : ℤ)-k-s) : ℤ) : ℝ) * (bracketCoeff k (n-k) (m-k) (m-i) (n-j) s : ℝ)) := by
        dsimp [W]
        ring
      _ = Real.sqrt ((d+1 : ℝ)*A/D*B) * ∑ r ∈ Finset.range (k+1), racahTerm m n k i j r := by
        rw [hr, ← mul_assoc, hS]
      _ = racahCoefficient m n k i j s := by
        rw [racahCoefficient, if_pos ⟨hk₁,hk₂,hi,hj,hs,hw⟩]
        simp only [A, B, D, d, fac, Nat.cast_succ, ← mul_assoc]
        rfl
  · rw [racahCoefficient_eq_zero_of_weight hw, clebschGordan,
      threeJ_eq_zero_of_sum_ne (by omega)]
    ring
end Papers.arxiv_2607_21798.AngularSymbol
end
end
section
section
namespace Papers.arxiv_2607_21798.AngularSymbol
open MvPolynomial
private abbrev Poly := MvPolynomial (Fin 3) ℤ
private noncomputable abbrev mon (i : Fin 3) (k : ℕ) := Finsupp.single i k
noncomputable def expo (x y z : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 x + Finsupp.single 1 y + Finsupp.single 2 z
noncomputable def bracketPolynomial (a b c : ℕ) : MvPolynomial (Fin 3) ℤ :=
  (X 0 - X 1)^a * (X 1 - X 2)^b * (X 2 - X 0)^c
private theorem factor_expansion (i j : Fin 3) (a : ℕ) :
    (X i - X j : Poly)^a =
      ∑ k ∈ Finset.range (a+1), monomial (mon i (a-k) + mon j k) ((-1 : ℤ)^k * a.choose k) := by
  rw [sub_eq_neg_add, add_pow]
  apply Finset.sum_congr rfl
  intro k _
  have hn : (-X j : Poly)^k = monomial (mon j k) ((-1 : ℤ)^k) := by
    rw [← neg_one_mul, mul_pow, X_pow_eq_monomial]
    rw [show ((-1 : Poly)^k) = C ((-1 : ℤ)^k) by simp]
    rw [C_mul_monomial, mul_one]
  rw [hn, X_pow_eq_monomial, monomial_mul]
  rw [show ((a.choose k : ℕ) : Poly) = C (a.choose k : ℤ) by simp]
  rw [mul_comm _ (C _), C_mul_monomial, mul_one, add_comm (mon j k), mul_comm]
private theorem exponent_eq (a b c r s t x y z : ℕ) :
    (mon 0 (a-r) + mon 1 r + (mon 1 (b-s) + mon 2 s) + (mon 2 (c-t) + mon 0 t) = expo x y z) ↔
      a-r+t = x ∧ b-s+r = y ∧ c-t+s = z := by
  constructor
  · intro h
    have h₀ := congrArg (fun k : Fin 3 →₀ ℕ ↦ k 0) h
    have h₁ := congrArg (fun k : Fin 3 →₀ ℕ ↦ k 1) h
    have h₂ := congrArg (fun k : Fin 3 →₀ ℕ ↦ k 2) h
    simp [expo, mon] at h₀ h₁ h₂
    omega
  · rintro ⟨h₀,h₁,h₂⟩
    ext i
    fin_cases i <;> simp [expo, mon] <;> omega
theorem bracketPolynomial_coeff (a b c x y z : ℕ) :
    (bracketPolynomial a b c).coeff (expo x y z) = bracketCoeff a b c x y z := by
  simp only [bracketPolynomial, factor_expansion, Finset.sum_mul, Finset.mul_sum, coeff_sum,
    monomial_mul, coeff_monomial, bracketCoeff]
  rw [Finset.sum_comm (s := Finset.range (c+1)) (t := Finset.range (b+1))]
  simp_rw [Finset.sum_comm (s := Finset.range (c+1)) (t := Finset.range (a+1))]
  rw [Finset.sum_comm (s := Finset.range (b+1)) (t := Finset.range (a+1))]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  simp only [exponent_eq]
  split <;> simp [pow_add]
  ring
private theorem translation_derivative (a b c : ℕ) :
    (∑ i : Fin 3, pderiv i (bracketPolynomial a b c)) = 0 := by
  let D : Derivation ℤ Poly Poly := pderiv 0 + pderiv 1 + pderiv 2
  have hX (j : Fin 3) : D (X j) = 1 := by
    fin_cases j <;> simp [D, pderiv_X]
  have hp : D (bracketPolynomial a b c) = 0 := by
    simp only [bracketPolynomial, Derivation.leibniz, Derivation.leibniz_pow, map_sub, hX,
      sub_self, smul_zero, add_zero]
  simpa only [D, Fin.sum_univ_three, Derivation.add_apply] using hp
theorem bracketCoeff_raise (a b c x y z : ℕ) :
    ((x : ℤ)+1) * bracketCoeff a b c (x+1) y z +
      ((y : ℤ)+1) * bracketCoeff a b c x (y+1) z +
      ((z : ℤ)+1) * bracketCoeff a b c x y (z+1) = 0 := by
  have hh := congrArg (fun p : Poly ↦ p.coeff (expo x y z)) (translation_derivative a b c)
  simp only [Fin.sum_univ_three, MvPolynomial.coeff_add, MvPolynomial.coeff_zero,
    Finsupp.add_apply, Finsupp.zero_apply, coeff_pderiv] at hh
  have h₀ : expo x y z + mon 0 1 = expo (x+1) y z := by
    simp only [expo, mon, Finsupp.single_add]
    abel
  have h₁ : expo x y z + mon 1 1 = expo x (y+1) z := by
    simp only [expo, mon, Finsupp.single_add]
    abel
  have h₂ : expo x y z + mon 2 1 = expo x y (z+1) := by
    simp only [expo, mon, Finsupp.single_add]
    abel
  rw [h₀, h₁, h₂, bracketPolynomial_coeff, bracketPolynomial_coeff, bracketPolynomial_coeff] at hh
  simpa [expo, mon, Finsupp.single_apply, mul_comm] using hh
end Papers.arxiv_2607_21798.AngularSymbol
end
end
section
section
namespace Papers.arxiv_2607_21798.AngularSymbol
noncomputable def raiseWeight (j : ℕ) (m : ℤ) : ℝ :=
  Real.sqrt ((occupation j (-m) : ℝ) * (occupation j m + 1 : ℝ))
private theorem shift_scale (j : ℕ) (m : ℤ) (hm : validMag j m) (hq : 0 < occupation j (-m)) :
    raiseWeight j m * weightScale j (m+2) = (occupation j m + 1 : ℝ) * weightScale j m := by
  let p := occupation j m
  let q := occupation j (-m)
  have hp' : occupation j (m+2) = p+1 := by dsimp [p, occupation]; unfold validMag at hm; omega
  have hq' : occupation j (-(m+2)) + 1 = q := by
    dsimp [q, occupation] at *
    unfold validMag at hm
    omega
  have hfac : (occupation j (-(m+2))).factorial * q = q.factorial := by
    rw [← hq', Nat.factorial_succ, mul_comm]
  have hfac' : ((occupation j (-(m+2))).factorial : ℝ) * q = q.factorial := by exact_mod_cast hfac
  apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (weightScale_pos _ _).le)
    (mul_nonneg (by positivity) (weightScale_pos _ _).le)).mp
  simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤
    (occupation j (-m) : ℝ) * (occupation j m + 1 : ℝ)), weightScale_sq, weightFactor,
    Nat.cast_mul, hp', Nat.factorial_succ, Nat.cast_succ]
  change _ = (p+1 : ℝ)^2 * ((p.factorial : ℝ) * q.factorial)
  rw [← hfac']
  change (q : ℝ)*(p+1)*((p+1)*p.factorial*_) = _
  ring
private theorem bracketCoeff_zero (a b c X Y Z : ℕ) (h : a + c < X) :
    bracketCoeff a b c X Y Z = 0 := by
  unfold bracketCoeff
  apply Finset.sum_eq_zero
  intro r _
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro t ht
  simp only [Finset.mem_range] at ht
  rw [if_neg (by omega)]
private theorem first_shift {x y z : ℕ} {mx my mz : ℤ} (h : triangle x y z)
    (hx : validMag x mx) (hy : validMag y my) (hz : validMag z mz) (hm : mx + my + mz + 2 = 0) :
    raiseWeight x mx * threeJ x y z (mx+2) my mz =
      ((occupation x mx + 1 : ℝ) * (bracketCoeff (bond x y z) (bond y z x) (bond z x y)
        (occupation x mx + 1) (occupation y my) (occupation z mz) : ℝ)) *
        (weightScale x mx * weightScale y my * weightScale z mz / triangleScale x y z) := by
  by_cases hq : 0 < occupation x (-mx)
  · have h₁ : validMag x (mx+2) := by unfold validMag at *; unfold occupation at hq; omega
    have h₂ : occupation x (mx+2) = occupation x mx + 1 := by
      unfold validMag at hx
      unfold occupation
      omega
    simp only [threeJ, threeJNumerator, h, h₁, hy, hz, show mx+2+my+mz=0 by omega,
      and_self, ite_true, h₂]
    linear_combination (norm := ring)
      (bracketCoeff (bond x y z) (bond y z x) (bond z x y) (occupation x mx + 1)
        (occupation y my) (occupation z mz) : ℝ) * weightScale y my * weightScale z mz /
        triangleScale x y z * shift_scale x mx hx hq
  · have h₁ : occupation x (-mx) = 0 := by omega
    have hp : occupation x mx = x := by have := occupation_add_neg hx; omega
    have hb : bond x y z + bond z x y = x := by unfold bond; unfold triangle at h; omega
    rw [bracketCoeff_zero _ _ _ _ _ _ (by omega), raiseWeight, h₁]
    simp
theorem threeJ_raise {x y z : ℕ} {mx my mz : ℤ} (h : triangle x y z)
    (hx : validMag x mx) (hy : validMag y my) (hz : validMag z mz) :
    raiseWeight x mx * threeJ x y z (mx+2) my mz +
      raiseWeight y my * threeJ x y z mx (my+2) mz +
      raiseWeight z mz * threeJ x y z mx my (mz+2) = 0 := by
  by_cases hm : mx+my+mz+2 = 0
  · have h' : triangle y z x := by unfold triangle at *; omega
    have h'' : triangle z x y := by unfold triangle at *; omega
    have h₁ := first_shift h hx hy hz hm
    have h₂ := first_shift h' hy hz hx (by omega : my+mz+mx+2=0)
    have h₃ := first_shift h'' hz hx hy (by omega : mz+mx+my+2=0)
    rw [← threeJ_cycle x y z mx (my+2) mz,
      ← bracketCoeff_cycle (bond x y z) (bond y z x) (bond z x y),
      ← triangleScale_cycle x y z] at h₂
    rw [threeJ_cycle z x y (mz+2) mx my,
      bracketCoeff_cycle (bond z x y) (bond x y z) (bond y z x),
      triangleScale_cycle z x y] at h₃
    rw [h₁, h₂, h₃]
    have hr := bracketCoeff_raise (bond x y z) (bond y z x) (bond z x y)
      (occupation x mx) (occupation y my) (occupation z mz)
    have hr' := congrArg (fun n : ℤ ↦ (n : ℝ)) hr
    push_cast at hr'
    linear_combination (norm := ring) weightScale x mx * weightScale y my * weightScale z mz /
      triangleScale x y z * hr'
  · rw [threeJ_eq_zero_of_sum_ne (by omega : mx+2+my+mz≠0),
      threeJ_eq_zero_of_sum_ne (by omega : mx+(my+2)+mz≠0),
      threeJ_eq_zero_of_sum_ne (by omega : mx+my+(mz+2)≠0)]
    ring
theorem threeJ_lower {x y z : ℕ} {mx my mz : ℤ} (h : triangle x y z)
    (hx : validMag x mx) (hy : validMag y my) (hz : validMag z mz) :
    raiseWeight x (-mx) * threeJ x y z (mx-2) my mz +
      raiseWeight y (-my) * threeJ x y z mx (my-2) mz +
      raiseWeight z (-mz) * threeJ x y z mx my (mz-2) = 0 := by
  have hr := threeJ_raise h ((validMag_neg x mx).mpr hx) ((validMag_neg y my).mpr hy)
    ((validMag_neg z mz).mpr hz)
  rw [show -mx+2 = -(mx-2) by omega, show -my+2 = -(my-2) by omega,
    show -mz+2 = -(mz-2) by omega, threeJ_neg, threeJ_neg, threeJ_neg] at hr
  apply mul_left_cancel₀ (pow_ne_zero ((x+y+z)/2) (by norm_num : (-1 : ℝ) ≠ 0))
  rw [mul_zero]
  linear_combination hr
private theorem phase_step (k m : ℤ) (d : ℤ) (hd : d = 2 ∨ d = -2) :
    phase ((k-(m+d))/2) = -(phase ((k-m)/2)) := by
  apply Int.eq_of_sub_eq_zero
  unfold phase
  rcases hd with rfl | rfl <;> split <;> split <;> omega
theorem clebschGordan_recursion {x y z : ℕ} {mx my mz : ℤ} (h : triangle x y z)
    (hx : validMag x mx) (hy : validMag y my) (hz : validMag z mz) (up : Bool) :
    let d : ℤ := if up then 2 else -2
    let w := fun j m ↦ raiseWeight j (if up then m else -m)
    w z mz * clebschGordan x y z mx my (-(mz+d)) =
      w x mx * clebschGordan x y z (mx+d) my (-mz) +
      w y my * clebschGordan x y z mx (my+d) (-mz) := by
  cases up
  · simp only [Bool.false_eq_true, ite_false, clebschGordan, neg_neg, ← sub_eq_add_neg]
    have hh := phase_step ((x : ℤ)-y) mz (-2) (Or.inr rfl)
    rw [← sub_eq_add_neg] at hh
    rw [hh]
    push_cast
    linear_combination (norm := ring) -((phase (((x : ℤ)-y-mz)/2) : ℤ) : ℝ) *
      Real.sqrt (z+1 : ℝ) * threeJ_lower h hx hy hz
  · simp only [ite_true, clebschGordan, neg_neg, ← sub_eq_add_neg]
    rw [phase_step ((x : ℤ)-y) mz 2 (Or.inl rfl)]
    push_cast
    linear_combination (norm := ring) -((phase (((x : ℤ)-y-mz)/2) : ℤ) : ℝ) *
      Real.sqrt (z+1 : ℝ) * threeJ_raise h hx hy hz
end Papers.arxiv_2607_21798.AngularSymbol
end
end
section
namespace DaviesPort.ExplicitTensors
open DaviesMFHeis PaperLib.RepresentationTheory.SU2
open Papers.arxiv_2607_21798.AngularSymbol
private theorem occupation_descent {x : ℕ} {mx : ℤ} (hx : validMag x mx) :
    ∃ i : ℕ, i ≤ x ∧ mx = (x:ℤ)-2*i := by
  refine ⟨(((x:ℤ)-mx)/2).toNat,?_,?_⟩ <;> unfold validMag at hx <;> omega
private theorem zero_fac_pair {x : ℕ} {mx : ℤ} (hp : Even ((x:ℤ)+mx))
    (invalid : ¬validMag x mx) :
    facZ (((x:ℤ)+mx)/2) = 0 ∨ facZ (((x:ℤ)-mx)/2) = 0 := by
  rcases hp with ⟨j,hj⟩
  unfold validMag at invalid
  by_cases h : 0 ≤ ((x:ℤ)+mx)/2
  · right
    exact if_neg (by omega)
  · left
    exact if_neg h
theorem cgD_eq_angular (x y z : ℕ) (mx my mz : ℤ) (ht : triangle x y z) :
    cgD x mx y my z mz = clebschGordan x y z mx my mz := by
  by_cases h : validMag x mx ∧ validMag y my ∧ validMag z mz
  · obtain ⟨i,hi,rfl⟩ := occupation_descent h.1
    obtain ⟨j,hj,rfl⟩ := occupation_descent h.2.1
    obtain ⟨s,hs,rfl⟩ := occupation_descent h.2.2
    let k := (x+y-z)/2
    have hk₁ : k ≤ x := by unfold triangle at ht; dsimp [k]; omega
    have hk₂ : k ≤ y := by unfold triangle at ht; dsimp [k]; omega
    have hd : x+y-2*k = z := by unfold triangle at ht; dsimp [k]; omega
    have hs' : s ≤ x+y-2*k := hd.symm ▸ hs
    have h₁ := cgD_eq_racah x y k i j s hk₁ hk₂ hi hj hs'
    have h₂ := clebschGordan_eq_racahCoefficient x y k i j s hk₁ hk₂ hi hj hs'
    simpa only [hd] using h₁.trans h₂.symm
  · have hz : clebschGordan x y z mx my mz = 0 := by
      unfold clebschGordan threeJ threeJNumerator
      rw [if_neg (by rintro ⟨_,hx,hy,hz,_⟩; exact h ⟨hx,hy,(validMag_neg _ _).mp hz⟩)]
      simp
    rw [hz,cgD]
    split_ifs with hpar
    · rcases hpar with ⟨_,_,px,py,pz⟩
      by_cases hx : validMag x mx
      · by_cases hy : validMag y my
        · have hh : ¬validMag z mz := fun hg ↦ h ⟨hx,hy,hg⟩
          rcases zero_fac_pair pz hh with hh|hh <;> simp [hh]
        · rcases zero_fac_pair py hy with hh|hh <;> simp [hh]
      · rcases zero_fac_pair px hx with hh|hh <;> simp [hh]
    · rfl
theorem cgD_ladder {x y z : ℕ} {mx my mz : ℤ} (ht : triangle x y z)
    (hx : validMag x mx) (hy : validMag y my) (hz : validMag z mz) (up : Bool) :
    let δ : ℤ := if up then 2 else -2
    let w := fun j m ↦ raiseWeight j (if up then m else -m)
    w z mz * cgD x mx y my z (-(mz+δ)) =
      w x mx * cgD x (mx+δ) y my z (-mz) + w y my * cgD x mx y (my+δ) z (-mz) := by
  simpa only [cgD_eq_angular _ _ _ _ _ _ ht] using clebschGordan_recursion ht hx hy hz up
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.ExplicitTensors
open DaviesMFHeis
open Papers.arxiv_2607_21798.AngularSymbol
noncomputable def tensorCG (d l : ℕ) (q a b : ℤ) : ℝ :=
  cgD d ((d:ℤ)-2*a) d (2*b-d) (2*l) (2*q)
private theorem raise_at_desc (d : ℕ) (a : ℤ) (ha : 0 ≤ a) (had : a ≤ d) :
    raiseWeight d ((d:ℤ)-2*a) = Real.sqrt ((a:ℝ)*((d:ℝ)-a+1)) := by
  have h1 : occupation d (-((d:ℤ)-2*a)) = a.toNat := by unfold occupation; omega
  have h2 : occupation d ((d:ℤ)-2*a) = ((d:ℤ)-a).toNat := by unfold occupation; omega
  rw [raiseWeight,h1,h2]
  congr 1
  have he : ((a.toNat:ℕ):ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg ha
  have he' : ((((d:ℤ)-a).toNat:ℕ):ℝ) = (d:ℝ)-a := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr had)
  rw [he,he']
theorem tensorCG_lower (d l : ℕ) (hl : l ≤ d) (q a b : ℤ)
    (hq : -(l:ℤ) ≤ q) (hql : q ≤ l)
    (ha : 0 ≤ a) (had : a ≤ d) (hb : 0 ≤ b) (hbd : b ≤ d) :
    Real.sqrt (((l:ℝ)+q)*((l:ℝ)-q+1)) * tensorCG d l (q-1) a b =
      Real.sqrt ((a:ℝ)*((d:ℝ)-a+1)) * tensorCG d l q (a-1) b +
      Real.sqrt (((d:ℝ)-b)*((b:ℝ)+1)) * tensorCG d l q a (b+1) := by
  have ht : triangle d d (2*l) := by unfold triangle; omega
  have ha' : validMag d ((d:ℤ)-2*a) := by unfold validMag; omega
  have hb' : validMag d (2*b-(d:ℤ)) := by unfold validMag; omega
  have hq' : validMag (2*l) (-2*q) := by unfold validMag; omega
  have he := cgD_ladder ht ha' hb' hq' true
  simp only [ite_true] at he
  rw [raise_at_desc _ _ ha had] at he
  rw [show 2*b-(d:ℤ) = (d:ℤ)-2*((d:ℤ)-b) by ring,
    raise_at_desc _ _ (by omega) (by omega)] at he
  rw [show -2*q = ((2*l:ℕ):ℤ) - 2*((l:ℤ)+q) by push_cast;ring,
    raise_at_desc _ _ (by omega) (by omega)] at he
  unfold tensorCG
  push_cast at he ⊢
  ring_nf at he ⊢
  exact he
noncomputable def csRow (d l : ℕ) (q : ℤ) (a b : ℕ) : ℝ :=
  (-1 : ℝ)^a * tensorCG d l q a b
noncomputable def rowStep (d a : ℕ) : ℝ :=
  Real.sqrt (((d:ℝ)-a)*((a:ℝ)+1))
noncomputable def magneticStep (l : ℕ) (q : ℤ) : ℝ :=
  Real.sqrt (((l:ℝ)+q)*((l:ℝ)-q+1))
theorem csRow_lower (d l : ℕ) (hl : l ≤ d) (q : ℤ) (hq : -(l:ℤ) ≤ q) (hql : q ≤ l)
    (a b : ℕ) (ha : a ≤ d) (hb : b ≤ d) :
    (if a = 0 then 0 else csRow d l q (a-1) b * rowStep d (a-1)) -
    (if b = d then 0 else csRow d l q a (b+1) * rowStep d b) =
      -magneticStep l q * csRow d l (q-1) a b := by
  have H := tensorCG_lower d l hl q a b hq hql (by positivity) (by exact_mod_cast ha)
    (by positivity) (by exact_mod_cast hb)
  cases a with
  | zero =>
    simp only [↓reduceIte,zero_sub,csRow,magneticStep,rowStep,pow_zero,one_mul,Nat.cast_zero]
    push_cast at H
    simp only [zero_mul,Real.sqrt_zero,zero_add] at H
    by_cases he : b = d
    · subst b
      rw [if_pos rfl]
      simp only [sub_self,zero_mul,Real.sqrt_zero] at H
      linear_combination H
    · rw [if_neg he]
      push_cast
      linear_combination H
  | succ a =>
    have hh : Real.sqrt (((a:ℝ)+1)*((d:ℝ)-((a:ℝ)+1)+1)) = rowStep d a := by
      unfold rowStep; congr 1; ring
    push_cast at H
    simp only [add_sub_cancel_right,hh] at H
    simp only [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,csRow,magneticStep,Nat.cast_succ,pow_succ]
    by_cases he : b=d
    · subst b
      rw [if_pos rfl]
      simp only [sub_self,zero_mul,Real.sqrt_zero,add_zero] at H
      linear_combination (-1:ℝ)^a * -H
    · rw [if_neg he]
      unfold rowStep at *
      linear_combination (-1:ℝ)^a * -H
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.ExplicitTensors
theorem sum_shift_up {V : Type*} [AddCommMonoid V] (d : ℕ)
    (x y : ℕ → V) (hx : x d = 0) (hy : y 0 = 0)
    (h : ∀ a < d, x a = y (a+1)) :
    ∑ a ∈ Finset.range (d+1), x a = ∑ a ∈ Finset.range (d+1), y a := by
  conv_lhs => rw [Finset.sum_range_succ,hx,add_zero]
  conv_rhs => rw [Finset.sum_range_succ',hy,add_zero]
  exact Finset.sum_congr rfl fun a ha ↦ h a (Finset.mem_range.mp ha)
theorem lower_synthesis {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : ℕ) (L : V →ₗ[ℂ] V) (E : ℕ → ℕ → V)
    (u v : ℕ → ℂ) (c c' : ℕ → ℕ → ℂ) (α : ℂ)
    (hu : u d = 0) (hv : v 0 = 0)
    (hL : ∀ a ≤ d, ∀ b ≤ d,
      L (E a b) = u a • E (a+1) b - v b • E a (b-1))
    (hc : ∀ a ≤ d, ∀ b ≤ d,
      (if a = 0 then 0 else c (a-1) b * u (a-1)) -
      (if b = d then 0 else c a (b+1) * v (b+1)) = α * c' a b) :
    L (∑ a ∈ Finset.range (d+1), ∑ b ∈ Finset.range (d+1), c a b • E a b) =
      α • ∑ a ∈ Finset.range (d+1), ∑ b ∈ Finset.range (d+1), c' a b • E a b := by
  simp only [map_sum,map_smul]
  simp_rw [Finset.sum_congr rfl (fun a (ha : a ∈ Finset.range (d+1)) ↦
    Finset.sum_congr rfl (fun b (hb : b ∈ Finset.range (d+1)) ↦
      congrArg (fun X ↦ c a b • X) (hL a (by simpa using ha) b (by simpa using hb))))]
  simp only [smul_sub,smul_smul,Finset.sum_sub_distrib]
  have left :
      ∑ a ∈ Finset.range (d+1), ∑ b ∈ Finset.range (d+1), (c a b*u a) • E (a+1) b =
      ∑ a ∈ Finset.range (d+1), ∑ b ∈ Finset.range (d+1),
        (if a=0 then 0 else c (a-1) b*u (a-1)) • E a b := by
    apply sum_shift_up d
    · simp [hu]
    · simp
    · intro a _
      simp
  have right (a : ℕ) :
      ∑ b ∈ Finset.range (d+1), (c a b*v b) • E a (b-1) =
      ∑ b ∈ Finset.range (d+1), (if b = d then 0 else c a (b+1)*v (b+1)) • E a b := by
    symm
    apply sum_shift_up d
    · simp
    · simp [hv]
    · intro b hb
      simp [hb.ne]
  rw [left]
  simp_rw [right]
  simp only [← Finset.sum_sub_distrib,Finset.smul_sum,smul_smul,← sub_smul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [hc a (by simpa using ha) b (by simpa using hb)]
end DaviesPort.ExplicitTensors
end
section
section
open scoped ComplexConjugate InnerProductSpace
namespace Sl2StarRep
section StarRepAndCasimir
attribute [local instance 100] LieRing.ofAssociativeRing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
structure IsSl2StarRep (Sz Sp Sm : V →ₗ[ℂ] V) : Prop where
  sz_isSymmetric : Sz.IsSymmetric
  sp_adjoint_sm : ∀ x y : V, ⟪Sp x, y⟫_ℂ = ⟪x, Sm y⟫_ℂ
  comm_sp_sm : Sp ∘ₗ Sm - Sm ∘ₗ Sp = (2 : ℂ) • Sz
  comm_sz_sp : Sz ∘ₗ Sp - Sp ∘ₗ Sz = Sp
  comm_sz_sm : Sz ∘ₗ Sm - Sm ∘ₗ Sz = -Sm
noncomputable def casimirOp {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) : W →ₗ[ℂ] W :=
  Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp)
theorem casimirOp_def {W : Type*} [AddCommMonoid W] [Module ℂ W] (Sz Sp Sm : W →ₗ[ℂ] W) :
    casimirOp Sz Sp Sm = Sz ^ 2 + (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp) := by
  rfl
@[simp, grind =]
theorem casimirOp_apply {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (Sz Sp Sm : W →ₗ[ℂ] W) (v : W) :
    casimirOp Sz Sp Sm v = Sz (Sz v) + (1 / 2 : ℂ) • (Sp (Sm v) + Sm (Sp v)) := by
  rw [casimirOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, sq,
    Module.End.mul_apply]
namespace IsSl2StarRep
variable {Sz Sp Sm : V →ₗ[ℂ] V}
theorem sm_adjoint_sp (h : IsSl2StarRep Sz Sp Sm) (x y : V) : ⟪Sm x, y⟫_ℂ = ⟪x, Sp y⟫_ℂ := by
  calc ⟪Sm x, y⟫_ℂ = (starRingEnd ℂ) ⟪y, Sm x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪Sp y, x⟫_ℂ := by rw [h.sp_adjoint_sm y x]
    _ = ⟪x, Sp y⟫_ℂ := inner_conj_symm _ _
theorem casimirOp_eq_add_comp_sm_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 + Sz + Sm ∘ₗ Sp := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply]
  have hsp : Sp (Sm v) = (2 : ℂ) • Sz v + Sm (Sp v) := eq_add_of_sub_eq hc
  rw [hsp]
  module
theorem casimirOp_eq_sub_comp_sp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm = Sz ^ 2 - Sz + Sp ∘ₗ Sm := by
  ext v
  have hc := LinearMap.congr_fun h.comm_sp_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hc
  simp only [casimirOp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply]
  have hsm : Sm (Sp v) = Sp (Sm v) - (2 : ℂ) • Sz v := by
    calc Sm (Sp v) = Sp (Sm v) - (Sp (Sm v) - Sm (Sp v)) := by abel
      _ = Sp (Sm v) - (2 : ℂ) • Sz v := by rw [hc]
  rw [hsm]
  module
theorem casimirOp_isSymmetric (h : IsSl2StarRep Sz Sp Sm) :
    (casimirOp Sz Sp Sm).IsSymmetric := by
  intro x y
  simp only [casimirOp_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [h.sz_isSymmetric (Sz x) y, h.sz_isSymmetric x (Sz y), h.sp_adjoint_sm (Sm x) y,
    h.sm_adjoint_sp x (Sm y), h.sm_adjoint_sp (Sp x) y, h.sp_adjoint_sm x (Sp y),
    map_div₀, map_one, map_ofNat]
theorem comm_casimirOp_sz (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sz = Sz ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sz v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 hc1 hc2 ⊢
  have hsp : Sp (Sz v) = Sz (Sp v) - Sp v := by
    calc Sp (Sz v) = Sz (Sp v) - (Sz (Sp v) - Sp (Sz v)) := by abel
      _ = Sz (Sp v) - Sp v := by rw [h1]
  have hsm : Sz (Sm (Sp v)) = Sm (Sz (Sp v)) - Sm (Sp v) := by
    rw [eq_add_of_sub_eq h2]
    abel
  rw [hc2, hc1, map_add, map_add, hsp, map_sub, hsm]
theorem comm_casimirOp_sp (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sp = Sp ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sp v
  have h2 := LinearMap.congr_fun h.comm_sz_sp (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sp v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp (Sp v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sp v)) = Sp (Sz (Sz v)) + Sp (Sz v) + Sz (Sp v) := by
    rw [hz1, map_add, eq_add_of_sub_eq h2, hz1]
    abel
  have hsm : Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by
    calc Sm (Sp (Sp v)) = Sp (Sm (Sp v)) - (Sp (Sm (Sp v)) - Sm (Sp (Sp v))) := by abel
      _ = Sp (Sm (Sp v)) - (2 : ℂ) • Sz (Sp v) := by rw [h3]
  rw [hc2, hc1, map_add, map_add, hz2, hsm]
  module
theorem comm_casimirOp_sm (h : IsSl2StarRep Sz Sp Sm) :
    casimirOp Sz Sp Sm ∘ₗ Sm = Sm ∘ₗ casimirOp Sz Sp Sm := by
  ext v
  have h1 := LinearMap.congr_fun h.comm_sz_sm v
  have h2 := LinearMap.congr_fun h.comm_sz_sm (Sz v)
  have h3 := LinearMap.congr_fun h.comm_sp_sm (Sm v)
  have hc1 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  have hc2 := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm (Sm v)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.add_apply, sq, Module.End.mul_apply] at h1 h2 h3 hc1 hc2 ⊢
  have hz1 : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq h1]; abel
  have hz2 : Sz (Sz (Sm v)) = Sm (Sz (Sz v)) - Sm (Sz v) - Sz (Sm v) := by
    rw [hz1, map_sub, eq_add_of_sub_eq h2, hz1]
    abel
  have hsp : Sp (Sm (Sm v)) = (2 : ℂ) • Sz (Sm v) + Sm (Sp (Sm v)) := eq_add_of_sub_eq h3
  rw [hc2, hc1, map_add, map_sub, hz2, hsp]
  module
end IsSl2StarRep
end StarRepAndCasimir
section SectorAndLadder
noncomputable def casimirEigenvalue (twoS : ℕ) : ℂ :=
  ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1)
theorem casimirEigenvalue_def (twoS : ℕ) :
    casimirEigenvalue twoS = ((twoS : ℂ) / 2) * ((twoS : ℂ) / 2 + 1) := by
  rfl
theorem casimirEigenvalue_inj : Function.Injective casimirEigenvalue := by
  intro a b hab
  rw [casimirEigenvalue_def, casimirEigenvalue_def] at hab
  rcases mul_eq_zero.mp (by linear_combination 4 * hab :
      ((a : ℂ) - b) * ((a : ℂ) + b + 2) = 0) with hsub | hsum
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact absurd (by push_cast; exact hsum : ((a + b + 2 : ℕ) : ℂ) = 0)
      (Nat.cast_ne_zero.mpr (by omega))
noncomputable def szEigenvalue (twoM : ℤ) : ℂ := (twoM : ℂ) / 2
theorem szEigenvalue_def (twoM : ℤ) : szEigenvalue twoM = (twoM : ℂ) / 2 := by
  rfl
theorem szEigenvalue_inj : Function.Injective szEigenvalue := by
  intro a b hab
  have hcast : (a : ℂ) = (b : ℂ) := by
    rw [szEigenvalue_def, szEigenvalue_def] at hab
    linear_combination 2 * hab
  exact Int.cast_injective hcast
noncomputable def sector {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
    Module.End.eigenspace Sz (szEigenvalue twoM)
theorem sector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) (twoM : ℤ) :
    sector Sz Sp Sm twoS twoM =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) ⊓
        Module.End.eigenspace Sz (szEigenvalue twoM) := by
  rfl
@[simp, grind =]
theorem mem_sector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {twoM : ℤ} {v : V} :
    v ∈ sector Sz Sp Sm twoS twoM ↔
      casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v ∧ Sz v = szEigenvalue twoM • v := by
  rw [sector_def, Submodule.mem_inf, Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
noncomputable def casimirSector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Sz Sp Sm : V →ₗ[ℂ] V) (twoS : ℕ) : Submodule ℂ V :=
  Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS)
theorem casimirSector_def {V : Type*} [AddCommGroup V] [Module ℂ V] (Sz Sp Sm : V →ₗ[ℂ] V)
    (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      Module.End.eigenspace (casimirOp Sz Sp Sm) (casimirEigenvalue twoS) := by
  rfl
@[simp, grind =]
theorem mem_casimirSector_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
    {twoS : ℕ} {v : V} :
    v ∈ casimirSector Sz Sp Sm twoS ↔ casimirOp Sz Sp Sm v = casimirEigenvalue twoS • v := by
  rw [casimirSector_def, Module.End.mem_eigenspace_iff]
noncomputable def raiseCoeff (twoS : ℕ) (twoM : ℤ) : ℝ :=
  ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4
theorem raiseCoeff_def (twoS : ℕ) (twoM : ℤ) :
    raiseCoeff twoS twoM = ((twoS : ℝ) - twoM) * ((twoS : ℝ) + twoM + 2) / 4 := by
  rfl
theorem raiseCoeff_pos {twoS : ℕ} {twoM : ℤ} (hlo : -(twoS : ℤ) ≤ twoM)
    (hhi : twoM < (twoS : ℤ)) : 0 < raiseCoeff twoS twoM := by
  rw [raiseCoeff_def]
  have h1 : 0 < (twoS : ℝ) - twoM := by
    have : (twoM : ℝ) < (twoS : ℝ) := by exact_mod_cast hhi
    linarith
  have h2 : 0 < (twoS : ℝ) + twoM + 2 := by
    have : -(twoS : ℝ) ≤ (twoM : ℝ) := by exact_mod_cast hlo
    linarith
  positivity
namespace IsSl2StarRep
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {Sz Sp Sm : V →ₗ[ℂ] V}
private theorem casimirCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS twoM : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 - szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring
private theorem lowerCoeff_eq (twoS : ℕ) (twoM : ℤ) :
    ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) =
      casimirEigenvalue twoS - (szEigenvalue twoM) ^ 2 + szEigenvalue twoM := by
  rw [raiseCoeff_def, casimirEigenvalue_def, szEigenvalue_def]
  push_cast
  ring
theorem sp_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sp v ∈ sector Sz Sp Sm twoS (twoM + 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sp v
  have hs := LinearMap.congr_fun h.comm_sz_sp v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsp, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module
theorem sm_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) : Sm v ∈ sector Sz Sp Sm twoS (twoM - 2) := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.comm_casimirOp_sm v
  have hs := LinearMap.congr_fun h.comm_sz_sm v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hc hs
  refine mem_sector_iff.mpr ⟨by rw [hc, hcas, map_smul], ?_⟩
  have hsm : Sz (Sm v) = Sm (Sz v) - Sm v := by rw [eq_add_of_sub_eq hs]; abel
  rw [hsm, hsz, map_smul, szEigenvalue_def, szEigenvalue_def]
  push_cast
  module
theorem sm_sp_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sm (Sp v) = ((raiseCoeff twoS twoM : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [casimirCoeff_eq]
  have hsm : Sm (Sp v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v + szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsm]
  module
theorem sp_sm_eq_smul_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    Sp (Sm v) = ((raiseCoeff twoS (twoM - 2) : ℝ) : ℂ) • v := by
  rcases mem_sector_iff.mp hv with ⟨hcas, hsz⟩
  have hc := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm v
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    sq, Module.End.mul_apply] at hc
  rw [hcas, hsz, map_smul, hsz, smul_smul] at hc
  rw [lowerCoeff_eq]
  have hsp : Sp (Sm v) = casimirEigenvalue twoS • v -
      ((szEigenvalue twoM * szEigenvalue twoM) • v - szEigenvalue twoM • v) := by
    rw [hc]; abel
  rw [hsp]
  module
theorem norm_sq_sp_of_mem_sector (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {twoM : ℤ} {v : V}
    (hv : v ∈ sector Sz Sp Sm twoS twoM) :
    ‖Sp v‖ ^ 2 = raiseCoeff twoS twoM * ‖v‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  calc ((‖Sp v‖ ^ 2 : ℝ) : ℂ) = ⟪Sp v, Sp v⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; simp
    _ = ⟪v, Sm (Sp v)⟫_ℂ := h.sp_adjoint_sm v (Sp v)
    _ = ((raiseCoeff twoS twoM * ‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [h.sm_sp_eq_smul_of_mem_sector hv, inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp
theorem mem_sector_top_iff_sp_eq_zero (h : IsSl2StarRep Sz Sp Sm) {twoS : ℕ} {v : V} :
    v ∈ sector Sz Sp Sm twoS (twoS : ℤ) ↔ Sp v = 0 ∧ (2 : ℂ) • Sz v = (twoS : ℂ) • v := by
  constructor
  · intro hv
    have hnorm := h.norm_sq_sp_of_mem_sector hv
    rw [raiseCoeff_def] at hnorm
    norm_num at hnorm
    refine ⟨hnorm, ?_⟩
    rw [(mem_sector_iff.mp hv).2, szEigenvalue_def, smul_smul]
    congr 1
    push_cast
    ring
  · rintro ⟨hsp0, hsz⟩
    have hsz' : Sz v = szEigenvalue (twoS : ℤ) • v := by
      calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
        _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
        _ = (2 : ℂ)⁻¹ • ((twoS : ℂ) • v) := by rw [hsz]
        _ = szEigenvalue (twoS : ℤ) • v := by
            rw [smul_smul, szEigenvalue_def]
            congr 1
            push_cast
            ring
    refine mem_sector_iff.mpr ⟨?_, hsz'⟩
    have hc := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp v
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hc
    rw [hc, hsp0, map_zero, add_zero, hsz', map_smul, hsz', smul_smul, casimirEigenvalue_def,
      szEigenvalue_def]
    push_cast
    module
noncomputable def stepRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2) :=
  let α : ℝ := Real.sqrt (raiseCoeff twoS twoM)
  { toFun := fun v ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sp v.1, Submodule.smul_mem _ _ (h.sp_mem_sector v.2)⟩
    map_add' := fun u v ↦ Subtype.ext (by simp [map_add, smul_add])
    map_smul' := fun c v ↦ Subtype.ext <| by
      simp only [Submodule.coe_smul, RingHom.id_apply, map_smul]
      rw [smul_comm]
    invFun := fun w ↦ ⟨((α⁻¹ : ℝ) : ℂ) • Sm w.1, by
      simpa using Submodule.smul_mem (sector Sz Sp Sm twoS (twoM + 2 - 2)) ((α⁻¹ : ℝ) : ℂ)
        (h.sm_mem_sector w.2)⟩
    left_inv := fun v ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      change ((α⁻¹ : ℝ) : ℂ) • Sm (((α⁻¹ : ℝ) : ℂ) • Sp v.1) = v.1
      rw [map_smul, h.sm_sp_eq_smul_of_mem_sector v.2, smul_smul, smul_smul, hcinv, one_smul]
    right_inv := fun w ↦ Subtype.ext <| by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      have hcinv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) * ((raiseCoeff twoS twoM : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, ← hαsq, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero 2 hαpos.ne'), Complex.ofReal_one]
      have hsp := h.sp_sm_eq_smul_of_mem_sector w.2
      rw [show twoM + 2 - 2 = twoM by ring] at hsp
      change ((α⁻¹ : ℝ) : ℂ) • Sp (((α⁻¹ : ℝ) : ℂ) • Sm w.1) = w.1
      rw [map_smul, hsp, smul_smul, smul_smul, hcinv, one_smul]
    norm_map' := fun v ↦ by
      have hαpos : 0 < α := Real.sqrt_pos.mpr (raiseCoeff_pos hlo hhi)
      have hαsq : α ^ 2 = raiseCoeff twoS twoM := Real.sq_sqrt (raiseCoeff_pos hlo hhi).le
      change ‖((α⁻¹ : ℝ) : ℂ) • Sp v.1‖ = ‖v.1‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hαpos.le)]
      have hsq : ‖Sp v.1‖ ^ 2 = (α * ‖v.1‖) ^ 2 := by
        rw [h.norm_sq_sp_of_mem_sector v.2, ← hαsq]
        ring
      have hnorm : ‖Sp v.1‖ = α * ‖v.1‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (Sp v.1)), hsq,
          Real.sqrt_sq (mul_nonneg hαpos.le (norm_nonneg v.1))]
      rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hαpos.ne', one_mul] }
@[simp, grind =]
theorem coe_stepRaiseIsometry_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ)) (v : sector Sz Sp Sm twoS twoM) :
    (h.stepRaiseIsometry twoS twoM hlo hhi v : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sp v.1 := by
  rfl
@[simp, grind =]
theorem coe_stepRaiseIsometry_symm_apply (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM < (twoS : ℤ))
    (w : sector Sz Sp Sm twoS (twoM + 2)) :
    ((h.stepRaiseIsometry twoS twoM hlo hhi).symm w : V) =
      (((Real.sqrt (raiseCoeff twoS twoM))⁻¹ : ℝ) : ℂ) • Sm w.1 := by
  rfl
private noncomputable def sectorCast {Sz Sp Sm : V →ₗ[ℂ] V} {twoS : ℕ} {m₁ m₂ : ℤ}
    (hm : m₁ = m₂) : sector Sz Sp Sm twoS m₁ ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS m₂ := by
  subst hm
  exact LinearIsometryEquiv.refl ℂ _
private noncomputable def iterateRaiseIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ)
    (twoM : ℤ) : ∀ (k : ℕ), -(twoS : ℤ) ≤ twoM → twoM + 2 * (k : ℤ) ≤ (twoS : ℤ) →
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoM + 2 * (k : ℤ))
  | 0, _, _ => sectorCast (by omega)
  | k + 1, hlo, hhi =>
      (h.stepRaiseIsometry twoS twoM hlo (by omega)).trans
        ((iterateRaiseIsometry h twoS (twoM + 2) k (by omega) (by omega)).trans
          (sectorCast (by omega)))
noncomputable def raiseToTopIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
  let k : ℕ := ((twoS : ℤ) - twoM).toNat / 2
  have hk : twoM + 2 * (k : ℤ) = (twoS : ℤ) := by rcases hpar with ⟨r, hr⟩; omega
  (iterateRaiseIsometry h twoS twoM k hlo (by omega)).trans (sectorCast hk)
noncomputable def ladderIsometry (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM twoM' : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ)) (hpar' : Even ((twoS : ℤ) - twoM')) :
    sector Sz Sp Sm twoS twoM ≃ₗᵢ[ℂ] sector Sz Sp Sm twoS twoM' :=
  (h.raiseToTopIsometry twoS twoM hlo hhi hpar).trans
    (h.raiseToTopIsometry twoS twoM' hlo' hhi' hpar').symm
@[simp]
theorem ladderIsometry_self (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) (twoM : ℤ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM)) :
    h.ladderIsometry twoS twoM twoM hlo hhi hpar hlo hhi hpar =
      LinearIsometryEquiv.refl ℂ _ := by
  ext v
  simp [ladderIsometry]
section InvariantOperator
variable {E : V →ₗ[ℂ] V}
end InvariantOperator
section FiniteDimensionalSpectrum
private theorem exists_twoS_twoM_of_hasJointEigenvector [FiniteDimensional ℂ V]
    (h : IsSl2StarRep Sz Sp Sm) {c μ : ℂ} {v : V} (hv0 : v ≠ 0)
    (hc : casimirOp Sz Sp Sm v = c • v) (hμ : Sz v = μ • v) :
    ∃ (twoS : ℕ) (twoM : ℤ),
      -(twoS : ℤ) ≤ twoM ∧ twoM ≤ (twoS : ℤ) ∧ Even ((twoS : ℤ) - twoM) ∧
        c = casimirEigenvalue twoS ∧ μ = szEigenvalue twoM := by
  let cR : ℝ := c.re
  let μR : ℝ := μ.re
  have hce : (cR : ℂ) = c :=
    Complex.conj_eq_iff_re.mp (h.casimirOp_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hc, hv0⟩))
  have hμe : (μR : ℂ) = μ :=
    Complex.conj_eq_iff_re.mp (h.sz_isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hμ, hv0⟩))
  have hcas_sp : ∀ k : ℕ, casimirOp Sz Sp Sm ((Sp ^ k) v) = c • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hc
    | succ k ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sp ((Sp ^ k) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sp : ∀ k : ℕ, Sz ((Sp ^ k) v) = (μ + k) • (Sp ^ k) v := fun k ↦ by
    induction k with
    | zero => simpa using hμ
    | succ k ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sp ((Sp ^ k) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
        have hsp : Sz (Sp ((Sp ^ k) v)) = Sp (Sz ((Sp ^ k) v)) + Sp ((Sp ^ k) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsp, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hcas_sm : ∀ l : ℕ, casimirOp Sz Sp Sm ((Sm ^ l) v) = c • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hc
    | succ l ih =>
        have hcs := LinearMap.congr_fun h.comm_casimirOp_sm ((Sm ^ l) v)
        simp only [LinearMap.comp_apply] at hcs
        rw [pow_succ', Module.End.mul_apply, hcs, ih, map_smul]
  have hsz_sm : ∀ l : ℕ, Sz ((Sm ^ l) v) = (μ - l) • (Sm ^ l) v := fun l ↦ by
    induction l with
    | zero => simpa using hμ
    | succ l ih =>
        have hs := LinearMap.congr_fun h.comm_sz_sm ((Sm ^ l) v)
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] at hs
        have hsm : Sz (Sm ((Sm ^ l) v)) = Sm (Sz ((Sm ^ l) v)) - Sm ((Sm ^ l) v) := by
          rw [eq_add_of_sub_eq hs]
          abel
        rw [pow_succ', Module.End.mul_apply, hsm, ih, map_smul, Nat.cast_add, Nat.cast_one]
        module
  have hex_sp : ∃ k : ℕ, (Sp ^ k) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (add_left_cancel hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ + i) hinj
      (fun i ↦ (Sp ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sp i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  have hex_sm : ∃ l : ℕ, (Sm ^ l) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - (i : ℂ)) :=
      fun i j hij ↦ Fin.ext <| Nat.cast_injective (sub_right_injective hij)
    have hcard := (Module.End.eigenvectors_linearIndependent' Sz
      (fun i : Fin (Module.finrank ℂ V + 1) ↦ μ - i) hinj
      (fun i ↦ (Sm ^ (i : ℕ)) v) fun i ↦ Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (hsz_sm i), hne i⟩).fintype_card_le_finrank
    simp at hcard
  obtain ⟨k, hk_ne, hk_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sp
  obtain ⟨l, hl_ne, hl_z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hex_sm
  let vtop := (Sp ^ k) v
  let vbot := (Sm ^ l) v
  have hsp_vtop : Sp vtop = 0 := by simpa [vtop, pow_succ', Module.End.mul_apply] using hk_z
  have hsm_vbot : Sm vbot = 0 := by simpa [vbot, pow_succ', Module.End.mul_apply] using hl_z
  have htop_c : cR = (μR + k) * (μR + k + 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_add_comp_sm_sp vtop
    simp only [LinearMap.add_apply, LinearMap.comp_apply, sq, Module.End.mul_apply] at hcas
    rw [hcas_sp k, hsp_vtop, map_zero, add_zero, hsz_sp k, map_smul, hsz_sp k, smul_smul] at hcas
    have h0 : (c - ((μ + k) * (μ + k) + (μ + k))) • vtop = 0 := by
      rw [sub_smul, add_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hk_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR + k) * (μR + k) + (μR + k)) : ℝ) : ℂ) = 0)]
  have hbot_c : cR = (μR - l) * (μR - l - 1) := by
    have hcas := LinearMap.congr_fun h.casimirOp_eq_sub_comp_sp_sm vbot
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      sq, Module.End.mul_apply] at hcas
    rw [hcas_sm l, hsm_vbot, map_zero, add_zero, hsz_sm l, map_smul, hsz_sm l, smul_smul] at hcas
    have h0 : (c - ((μ - l) * (μ - l) - (μ - l))) • vbot = 0 := by
      rw [sub_smul, sub_smul, ← hcas, sub_self]
    have hcf := (smul_eq_zero.mp h0).resolve_right hl_ne
    rw [← hce, ← hμe] at hcf
    linarith [Complex.ofReal_eq_zero.mp (by push_cast; exact hcf :
      ((cR - ((μR - l) * (μR - l) - (μR - l)) : ℝ) : ℂ) = 0)]
  have hs_nonneg : 0 ≤ μR + k := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vtop
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsp_vtop,
      map_zero, sub_zero] at hc
    have hnorm : ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sm vtop‖ ^ 2 : ℝ) : ℂ) = ⟪Sm vtop, Sm vtop⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vtop, (2 : ℂ) • Sz vtop⟫_ℂ := by rw [h.sm_adjoint_sp, hc]
        _ = ((2 * (μR + k) * ‖vtop‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sp k, smul_smul, inner_smul_right, ← hμe, inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vtop‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk_ne)
    nlinarith [sq_nonneg ‖Sm vtop‖]
  have hb_nonpos : μR - l ≤ 0 := by
    have hc := LinearMap.congr_fun h.comm_sp_sm vbot
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hsm_vbot,
      map_zero, zero_sub] at hc
    have hsmsp : Sm (Sp vbot) = -((2 : ℂ) • Sz vbot) := by
      rw [← neg_neg (Sm (Sp vbot)), hc]
    have hnorm : ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖Sp vbot‖ ^ 2 : ℝ) : ℂ) = ⟪Sp vbot, Sp vbot⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ⟪vbot, -((2 : ℂ) • Sz vbot)⟫_ℂ := by rw [h.sp_adjoint_sm, hsmsp]
        _ = ((-(2 * (μR - l)) * ‖vbot‖ ^ 2 : ℝ) : ℂ) := by
            rw [hsz_sm l, inner_neg_right, smul_smul, inner_smul_right, ← hμe,
              inner_self_eq_norm_sq_to_K]
            push_cast
            simp
    have hr := Complex.ofReal_injective hnorm
    have hpos : 0 < ‖vbot‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hl_ne)
    nlinarith [sq_nonneg ‖Sp vbot‖]
  have hs_eq_b : μR + k = -(μR - l) := by
    rcases mul_eq_zero.mp (by nlinarith [htop_c, hbot_c] :
      ((μR + k) - (-(μR - l))) * ((μR + k) + (-(μR - l)) + 1) = 0) with h0 | h1 <;> linarith
  refine ⟨k + l, (l : ℤ) - k, by omega, by omega, ⟨k, by omega⟩, ?_, ?_⟩
  · rw [← hce, htop_c, casimirEigenvalue_def,
      show μR + k = ((k + l : ℕ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    ring
  · rw [← hμe, szEigenvalue_def,
      show μR = (((l : ℤ) - k : ℤ) : ℝ) / 2 by push_cast; linarith]
    push_cast
    rfl
theorem orthogonalFamily_sector (h : IsSl2StarRep Sz Sp Sm) :
    OrthogonalFamily ℂ (fun p : ℕ × ℤ ↦ sector Sz Sp Sm p.1 p.2)
      (fun p ↦ (sector Sz Sp Sm p.1 p.2).subtypeₗᵢ) := by
  intro p q hpq x y
  rcases mem_sector_iff.mp x.2 with ⟨hxc, hxz⟩
  rcases mem_sector_iff.mp y.2 with ⟨hyc, hyz⟩
  by_cases hS : p.1 = q.1
  · exact h.sz_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hpq (Prod.ext hS (szEigenvalue_inj h')))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxz⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyz⟩
  · exact h.casimirOp_isSymmetric.orthogonalFamily_eigenspaces
      (fun h' ↦ hS (casimirEigenvalue_inj h'))
      ⟨x.1, Module.End.mem_eigenspace_iff.mpr hxc⟩ ⟨y.1, Module.End.mem_eigenspace_iff.mpr hyc⟩
variable [FiniteDimensional ℂ V]
theorem iSup_sector_eq_top (h : IsSl2StarRep Sz Sp Sm) :
    ⨆ p : ℕ × ℤ, sector Sz Sp Sm p.1 p.2 = ⊤ := by
  have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
    rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
  have htop := h.casimirOp_isSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
    h.sz_isSymmetric hcomm
  rw [eq_top_iff, ← htop]
  refine iSup₂_le fun c μ ↦ ?_
  intro w ⟨hwc, hwμ⟩
  by_cases hw0 : w = 0
  · subst hw0; exact zero_mem _
  obtain ⟨twoS, twoM, _, _, _, rfl, rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
    (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
  exact Submodule.mem_iSup_of_mem (twoS, twoM) (mem_sector_iff.mpr
    ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩)
theorem casimirSector_eq_iSup_sector (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    casimirSector Sz Sp Sm twoS =
      ⨆ k : Fin (twoS + 1), sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS) := by
  apply le_antisymm
  · have hcomm : Commute (casimirOp Sz Sp Sm) Sz := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, h.comm_casimirOp_sz]
    have hsp := h.sz_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute
      (α := casimirEigenvalue twoS) hcomm
    rw [casimirSector_def, ← hsp]
    refine iSup_le fun μ ↦ ?_
    intro w ⟨hwc, hwμ⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    obtain ⟨twoS', twoM, _, _, hpar, hcas', rfl⟩ := exists_twoS_twoM_of_hasJointEigenvector h hw0
      (Module.End.mem_eigenspace_iff.mp hwc) (Module.End.mem_eigenspace_iff.mp hwμ)
    obtain rfl := casimirEigenvalue_inj hcas'
    rcases hpar with ⟨r, hr⟩
    have hk_lt : ((twoS : ℤ) - r).toNat < twoS + 1 := by omega
    refine Submodule.mem_iSup_of_mem ⟨((twoS : ℤ) - r).toNat, hk_lt⟩ ?_
    rw [show 2 * (((⟨((twoS : ℤ) - r).toNat, hk_lt⟩ : Fin (twoS + 1)) : ℤ)) - twoS = twoM by
      simp only; omega]
    exact mem_sector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mp hwc, Module.End.mem_eigenspace_iff.mp hwμ⟩
  · exact iSup_le fun _ _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
theorem finrank_casimirSector_eq (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (casimirSector Sz Sp Sm twoS) =
      (twoS + 1) * Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) := by
  let S_fin : Fin (twoS + 1) → Submodule ℂ V := fun k ↦ sector Sz Sp Sm twoS (2 * (k : ℤ) - twoS)
  let U := casimirSector Sz Sp Sm twoS
  let S_sub : Fin (twoS + 1) → Submodule ℂ U := fun k ↦ (S_fin k).comap U.subtype
  have hle : ∀ k, S_fin k ≤ U := fun k _ hv ↦ mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
  have horth : OrthogonalFamily ℂ (fun k ↦ ↥(S_sub k)) (fun k ↦ (S_sub k).subtypeₗᵢ) :=
    fun i j hij x y ↦ h.orthogonalFamily_sector (i := (twoS, 2 * (i : ℤ) - twoS))
      (j := (twoS, 2 * (j : ℤ) - twoS))
      (fun heq ↦ hij (Fin.ext (by simp only [Prod.mk.injEq, true_and] at heq; omega)))
      ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩
  have hsup : ⨆ k, S_sub k = ⊤ := by
    rw [← (Submodule.map_injective_of_injective U.injective_subtype).eq_iff, Submodule.map_top,
      Submodule.range_subtype, Submodule.map_iSup]
    simp_rw [S_sub, Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right (hle _)]
    exact (h.casimirSector_eq_iSup_sector twoS).symm
  have hint : DirectSum.IsInternal S_sub :=
    horth.isInternal_iff.mpr (by rw [hsup, Submodule.top_orthogonal_eq_bot])
  rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap S_sub) hint).finrank_eq,
    (DirectSum.linearEquivFunOnFintype ℂ (Fin (twoS + 1)) fun k ↦ S_sub k).finrank_eq,
    Module.finrank_pi_fintype]
  have hterm : ∀ k : Fin (twoS + 1),
      Module.finrank ℂ (S_sub k) = Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) :=
    fun k ↦ by
      have heq : (S_sub k) ≃ₗ[ℂ] S_fin k := LinearEquiv.ofBijective
        ((U.subtype.comp (S_sub k).subtype).codRestrict (S_fin k) fun x ↦ x.2)
        ⟨fun a b hab ↦ by
           have hval := congrArg (Subtype.val : ↥(S_fin k) → V) hab
           exact Subtype.ext (Subtype.ext hval),
         fun y ↦ ⟨⟨⟨y.1, hle k y.2⟩, y.2⟩, Subtype.ext rfl⟩⟩
      rw [heq.finrank_eq]
      exact (h.raiseToTopIsometry twoS (2 * (k : ℤ) - twoS) (by omega) (by omega)
        ⟨(twoS : ℤ) - (k : ℤ), by omega⟩).toLinearEquiv.finrank_eq
  simp [hterm]
theorem finrank_sector_top_add_finrank_eigenspace (h : IsSl2StarRep Sz Sp Sm) (twoS : ℕ) :
    Module.finrank ℂ (sector Sz Sp Sm twoS (twoS : ℤ)) +
        Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)) =
      Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)) := by
  let W0 := Module.End.eigenspace ((2 : ℂ) • Sz) (twoS : ℂ)
  let W2 := Module.End.eigenspace ((2 : ℂ) • Sz) ((twoS : ℂ) + 2)
  have hW_iff : ∀ (m : ℤ) (v : V),
      v ∈ Module.End.eigenspace ((2 : ℂ) • Sz) (m : ℂ) ↔ Sz v = szEigenvalue m • v :=
    fun m v ↦ by
      rw [Module.End.mem_eigenspace_iff, LinearMap.smul_apply, szEigenvalue_def]
      constructor <;> intro hv
      · calc Sz v = ((2 : ℂ)⁻¹ * 2) • Sz v := by norm_num
          _ = (2 : ℂ)⁻¹ • ((2 : ℂ) • Sz v) := by rw [smul_smul]
          _ = (2 : ℂ)⁻¹ • ((m : ℂ) • v) := by rw [hv]
          _ = ((m : ℂ) / 2) • v := by rw [smul_smul]; congr 1; ring
      · rw [hv, smul_smul]
        congr 1
        ring
  have hW0_iff : ∀ v : V, v ∈ W0 ↔ Sz v = szEigenvalue (twoS : ℤ) • v := fun v ↦ by
    simpa [W0] using hW_iff (twoS : ℤ) v
  have hW2_iff : ∀ v : V, v ∈ W2 ↔ Sz v = szEigenvalue ((twoS : ℤ) + 2) • v := fun v ↦ by
    simpa [W2] using hW_iff ((twoS : ℤ) + 2) v
  have hsp_mem : ∀ v ∈ W0, Sp v ∈ W2 := fun v hv ↦ by
    rw [hW2_iff]
    have hs := LinearMap.congr_fun h.comm_sz_sp v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hs
    have hsp : Sz (Sp v) = Sp (Sz v) + Sp v := by rw [eq_add_of_sub_eq hs]; abel
    rw [hsp, (hW0_iff v).mp hv, map_smul, szEigenvalue_def, szEigenvalue_def]
    push_cast
    module
  let f : W0 →ₗ[ℂ] W2 := (Sp.comp W0.subtype).codRestrict W2 (fun v ↦ hsp_mem v.1 v.2)
  have hker : LinearMap.ker f ≃ₗ[ℂ] sector Sz Sp Sm twoS (twoS : ℤ) :=
    LinearEquiv.ofBijective
      { toFun := fun x ↦ ⟨x.1.1, (h.mem_sector_top_iff_sp_eq_zero).mpr
          ⟨congrArg Subtype.val (LinearMap.mem_ker.mp x.2),
            Module.End.mem_eigenspace_iff.mp x.1.2⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)),
       fun y ↦ by
         obtain ⟨hsp0, hsz⟩ := (h.mem_sector_top_iff_sp_eq_zero).mp y.2
         exact ⟨⟨⟨y.1, Module.End.mem_eigenspace_iff.mpr hsz⟩,
           LinearMap.mem_ker.mpr (Subtype.ext hsp0)⟩, Subtype.ext rfl⟩⟩
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw2⟩ _
    have hcomm : Commute Sz (casimirOp Sz Sp Sm) := by
      rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← h.comm_casimirOp_sz]
    have hspan : w ∈ ⨆ c : ℂ, Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
        Module.End.eigenspace (casimirOp Sz Sp Sm) c := by
      rw [h.casimirOp_isSymmetric.iSup_eigenspace_inf_eigenspace_of_commute hcomm]
      exact Module.End.mem_eigenspace_iff.mpr ((hW2_iff w).mp hw2)
    have hex : ∃ u0 ∈ W0, Sp u0 = w := by
      refine Submodule.iSup_induction
        (fun c : ℂ ↦ Module.End.eigenspace Sz (szEigenvalue ((twoS : ℤ) + 2)) ⊓
          Module.End.eigenspace (casimirOp Sz Sp Sm) c)
        (motive := fun z ↦ ∃ u0 ∈ W0, Sp u0 = z) hspan ?_ ⟨0, zero_mem _, map_zero _⟩
        fun a b ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩ ↦ ⟨u1 + u2, add_mem hu1 hu2, by rw [map_add, h1, h2]⟩
      rintro c z ⟨hzs, hzc⟩
      by_cases hz0 : z = 0
      · subst hz0; exact ⟨0, zero_mem _, map_zero _⟩
      obtain ⟨twoS', twoM', hlo', hhi', _, hcas', hμ'⟩ :=
        exists_twoS_twoM_of_hasJointEigenvector h hz0
          (Module.End.mem_eigenspace_iff.mp hzc) (Module.End.mem_eigenspace_iff.mp hzs)
      have hm : twoM' = (twoS : ℤ) + 2 := (szEigenvalue_inj hμ').symm
      subst hm
      have hz_sec : z ∈ sector Sz Sp Sm twoS' ((twoS : ℤ) + 2) := mem_sector_iff.mpr
        ⟨by rw [← hcas']; exact Module.End.mem_eigenspace_iff.mp hzc,
         Module.End.mem_eigenspace_iff.mp hzs⟩
      let x := (h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).symm ⟨z, hz_sec⟩
      have hx := congrArg Subtype.val
        ((h.stepRaiseIsometry twoS' (twoS : ℤ) (by omega) (by omega)).apply_symm_apply ⟨z, hz_sec⟩)
      rw [coe_stepRaiseIsometry_apply] at hx
      let α := Real.sqrt (raiseCoeff twoS' (twoS : ℤ))
      refine ⟨((α⁻¹ : ℝ) : ℂ) • x.1,
        Submodule.smul_mem _ _ ((hW0_iff _).mpr (mem_sector_iff.mp x.2).2), ?_⟩
      rw [map_smul, hx]
    obtain ⟨u0, hu0, rfl⟩ := hex
    exact ⟨⟨u0, hu0⟩, Subtype.ext rfl⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, hker.finrank_eq] at hrn
  dsimp only [W0, W2] at hrn
  omega
end FiniteDimensionalSpectrum
end IsSl2StarRep
end SectorAndLadder
section SpinHalfWitness
noncomputable def spinHalfSz :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1
  map_add' u v := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring
@[simp, grind =]
theorem spinHalfSz_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSz v i = if i = 0 then (1 / 2 : ℂ) * v 0 else -(1 / 2 : ℂ) * v 1 := by
  rfl
noncomputable def spinHalfSp :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v 1 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSp_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSp v i = if i = 0 then v 1 else 0 := by
  rfl
noncomputable def spinHalfSm :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ if i = 1 then v 0 else 0
  map_add' u v := by
    ext i
    fin_cases i <;> simp
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
@[simp, grind =]
theorem spinHalfSm_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    spinHalfSm v i = if i = 1 then v 0 else 0 := by
  rfl
@[simp]
theorem casimirOp_spinHalf :
    casimirOp spinHalfSz spinHalfSp spinHalfSm = (3 / 4 : ℂ) • LinearMap.id := by
  ext v i
  fin_cases i <;> simp <;> ring
end SpinHalfWitness
end Sl2StarRep
end
end
section
section
namespace TauCeti.SU2
def ballotMultiplicity (n k : ℕ) : ℕ :=
  if k = 0 then 1 else n.choose k - n.choose (k - 1)
theorem ballotMultiplicity_def (n k : ℕ) :
    ballotMultiplicity n k = if k = 0 then 1 else n.choose k - n.choose (k - 1) :=
  (rfl)
@[simp, grind =]
theorem ballotMultiplicity_zero (n : ℕ) : ballotMultiplicity n 0 = 1 :=
  (rfl)
theorem ballotMultiplicity_succ (n k : ℕ) :
    ballotMultiplicity n (k + 1) = n.choose (k + 1) - n.choose k := by
  simp [ballotMultiplicity]
@[simp, grind =]
theorem ballotMultiplicity_self_of_pos {n : ℕ} (hn : 1 ≤ n) :
    ballotMultiplicity n n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ballotMultiplicity_succ, Nat.choose_self]
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · have hge : 1 ≤ (r + 1).choose r := Nat.choose_pos (by omega)
    omega
@[simp, grind =]
theorem ballotMultiplicity_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    ballotMultiplicity n k = 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [ballotMultiplicity_succ, Nat.choose_eq_zero_of_lt h, Nat.zero_sub]
theorem choose_pred_lt_choose {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    n.choose (k - 1) < n.choose k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hpos : 0 < n.choose r := Nat.choose_pos (by omega)
  have habs := (Nat.choose_succ_right_eq n r).symm
  have hlt : n.choose r * (r + 1) < n.choose r * (n - r) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [habs] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt
theorem ballotMultiplicity_pos {n k : ℕ} (hkn : 2 * k ≤ n) :
    0 < ballotMultiplicity n k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ballotMultiplicity, if_neg hk]
    exact Nat.sub_pos_of_lt (choose_pred_lt_choose (Nat.pos_of_ne_zero hk) hkn)
end TauCeti.SU2
end
end
section
section
open scoped ComplexConjugate InnerProductSpace
namespace Sl2StarRep
section SpinHalfTensor
noncomputable def spinHalfSzWeight (n : ℕ) (σ : Fin n → Fin 2) : ℝ :=
  ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
@[simp, grind =]
theorem spinHalfSzWeight_apply (n : ℕ) (σ : Fin n → Fin 2) :
    spinHalfSzWeight n σ = ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rfl
private def countDown {n : ℕ} (σ : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card
private theorem two_mul_spinHalfSzWeight {n : ℕ} (σ : Fin n → Fin 2) :
    2 * spinHalfSzWeight n σ = ((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) := by
  have hterm : ∀ i : Fin n,
      (if σ i = 0 then (1 : ℝ) else -1) = 1 - 2 * (if σ i = 1 then (1 : ℝ) else 0) :=
    fun i ↦ by
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]; norm_num
  have hsum :
      2 * spinHalfSzWeight n σ = ∑ i : Fin n, (if σ i = 0 then (1 : ℝ) else -1) := by
    rw [spinHalfSzWeight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, countDown]
  push_cast
  ring
noncomputable def spinHalfTensorSz (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦ ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ
  map_add' u v := by ext σ; simp [mul_add]
  map_smul' c v := by ext σ; simp; ring
@[simp, grind =]
theorem spinHalfTensorSz_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSz n v σ = ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ := by
  rfl
noncomputable def spinHalfTensorSp (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
@[simp, grind =]
theorem spinHalfTensorSp_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSp n v σ =
      ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0 := by
  rfl
noncomputable def spinHalfTensorSm (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
@[simp, grind =]
theorem spinHalfTensorSm_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSm n v σ =
      ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0 := by
  rfl
private def flipAt {n : ℕ} (i : Fin n) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  invFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  left_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]
  right_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]
private theorem spinHalfSzWeight_update {n : ℕ} (σ : Fin n → Fin 2) {i : Fin n} (b c : Fin 2)
    (hb : σ i = b) :
    spinHalfSzWeight n (Function.update σ i c) =
      spinHalfSzWeight n σ - (if b = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) +
        (if c = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
  rw [spinHalfSzWeight_apply, spinHalfSzWeight_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hs : ∑ j ∈ Finset.univ.erase i,
      (if Function.update σ i c j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
      ∑ j ∈ Finset.univ.erase i, (if σ j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hs, Function.update_self, hb]
  ring
theorem spinHalfTensorStarRep (n : ℕ) :
    IsSl2StarRep (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) where
  sz_isSymmetric x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSz_apply,
      map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  sp_adjoint_sm x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSp_apply,
      spinHalfTensorSm_apply]
    simp_rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv (flipAt i) _ _ fun σ ↦ ?_
    rcases (by omega : σ i = 0 ∨ σ i = 1) with hσ | hσ
    · have hfl1 : flipAt i σ i = 1 := by simp [flipAt, hσ]
      have hfl2 : Function.update σ i 1 = flipAt i σ := by ext j; simp [flipAt, hσ]
      have hfl3 : Function.update (flipAt i σ) i 0 = σ := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hσ]
        · simp [flipAt, Function.update_of_ne hj]
      simp [hσ, hfl1, hfl2, hfl3]
    · simp [hσ, show flipAt i σ i = 0 by simp [flipAt, hσ]]
  comm_sp_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      PiLp.smul_apply, smul_eq_mul, spinHalfTensorSp_apply, spinHalfTensorSm_apply,
      spinHalfTensorSz_apply, spinHalfSzWeight_apply, Complex.ofReal_sum, Finset.sum_mul]
    let off : Fin n → Fin n → ℂ := fun i j ↦
      if i = j then 0 else if σ i = 0 ∧ σ j = 1 then
        v (Function.update (Function.update σ i 1) j 0) else 0
    have hsp : (∑ i : Fin n, if σ i = 0 then ∑ j : Fin n,
        if Function.update σ i 1 j = 1 then
          v (Function.update (Function.update σ i 1) j 0) else 0 else 0) =
        (∑ i : Fin n, if σ i = 0 then v σ else 0) +
          ∑ i : Fin n, ∑ j : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h0 : σ i = 0
      · have hsplit : ∀ f : Fin n → ℂ, ∑ j : Fin n, f j =
            f i + ∑ j : Fin n, if i = j then 0 else f j := fun f ↦ by
          rw [show f i = ∑ j : Fin n, if i = j then f i else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h0, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ i 1) i 0 = σ by
            ext k; by_cases hk : k = i <;> simp [hk, h0]]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h0, Function.update_of_ne (Ne.symm hij)]
      · simp [h0, off]
    have hsm : (∑ j : Fin n, if σ j = 1 then ∑ i : Fin n,
        if Function.update σ j 0 i = 0 then
          v (Function.update (Function.update σ j 0) i 1) else 0 else 0) =
        (∑ j : Fin n, if σ j = 1 then v σ else 0) +
          ∑ j : Fin n, ∑ i : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : σ j = 1
      · have hsplit : ∀ f : Fin n → ℂ, ∑ i : Fin n, f i =
            f j + ∑ i : Fin n, if i = j then 0 else f i := fun f ↦ by
          rw [show f j = ∑ i : Fin n, if i = j then f j else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h1, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ j 0) j 1 = σ by
            ext k; by_cases hk : k = j <;> simp [hk, h1]]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h1, Function.update_comm hij]
      · simp [h1, off]
    rw [hsp, hsm, Finset.sum_comm (f := off)]
    have hsub : (∑ i : Fin n, if σ i = 0 then v σ else 0) -
        (∑ i : Fin n, if σ i = 1 then v σ else 0) =
        (2 : ℂ) * ∑ i : Fin n,
          ((if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) : ℝ) : ℂ) * v σ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]
    rw [add_sub_add_comm, sub_self, add_zero, hsub]
  comm_sz_sp := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, spinHalfTensorSz_apply,
      spinHalfTensorSp_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : σ i = 0
    · simp only [h0, ↓reduceIte, spinHalfSzWeight_update σ 0 1 h0]
      push_cast
      ring
    · simp only [h0, ↓reduceIte, mul_zero, sub_self]
  comm_sz_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      PiLp.neg_apply, spinHalfTensorSz_apply, spinHalfTensorSm_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : σ i = 1
    · simp only [h1, ↓reduceIte, spinHalfSzWeight_update σ 1 0 h1]
      push_cast
      ring
    · simp only [h1, ↓reduceIte, mul_zero, sub_self, neg_zero]
theorem finrank_eigenspace_spinHalfTensorSz (n : ℕ) (twoM : ℤ) :
    Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ)) =
      if 0 ≤ (n : ℤ) - twoM ∧ Even ((n : ℤ) - twoM) then
        n.choose (((n : ℤ) - twoM).toNat / 2)
      else 0 := by
  let S := { σ : Fin n → Fin 2 // ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM }
  have hmem : ∀ v : EuclideanSpace ℂ (Fin n → Fin 2),
      v ∈ Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ↔
        ∀ σ : Fin n → Fin 2, ((n : ℤ) - 2 * (countDown σ : ℤ)) ≠ twoM → v σ = 0 := by
    intro v
    rw [Module.End.mem_eigenspace_iff, PiLp.ext_iff]
    refine forall_congr' fun σ ↦ ?_
    have hdiag : ((2 : ℂ) • spinHalfTensorSz n) v σ =
        (((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) : ℂ) * v σ := by
      simp only [LinearMap.smul_apply, PiLp.smul_apply, spinHalfTensorSz_apply, smul_eq_mul]
      rw [show (2 : ℂ) * (((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ) =
        (((2 * spinHalfSzWeight n σ : ℝ) : ℂ)) * v σ by push_cast; ring,
        two_mul_spinHalfSzWeight]
      push_cast
      rfl
    rw [hdiag, PiLp.smul_apply, smul_eq_mul]
    refine ⟨fun h heq ↦ ?_, fun h ↦ by
      by_cases heq : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
      · rw [heq]
      · simp [h heq]⟩
    have hdiff : ((((n : ℤ) - 2 * (countDown σ : ℤ) - twoM : ℤ) : ℂ)) * v σ = 0 := by
      rw [Int.cast_sub, sub_mul, h, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr heq))
  let e : Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun v σ ↦ v.1 σ.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨WithLp.toLp 2 fun σ ↦ if hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM then
          f ⟨σ, hs⟩ else 0, (hmem _).mpr fun σ hne ↦ by simp [hne]⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun σ ↦ by
        by_cases hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
        · simp [hs]
        · simp [hs, (hmem v.1).mp v.2 σ hs]
      right_inv := fun f ↦ funext fun ⟨σ, hs⟩ ↦ by simp [hs] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  split_ifs with hpar
  · let k := ((n : ℤ) - twoM).toNat / 2
    have hk : twoM = (n : ℤ) - 2 * (k : ℤ) := by rcases hpar.2 with ⟨r, hr⟩; omega
    let equiv : S ≃ (Finset.univ.powersetCard k : Finset (Finset (Fin n))) :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨Finset.univ.filter fun i ↦ σ i = 1,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by change countDown σ = k; omega⟩⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨fun i ↦ if i ∈ s then 1 else 0, by
          have hcd : countDown (fun i ↦ if i ∈ s then 1 else 0) = s.card := by
            simp only [countDown]
            congr 1
            ext i
            simp
          rw [hcd, (Finset.mem_powersetCard.mp hs).2, ← hk]⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h1
          · exact h1.symm
          · exact Fin.ext (by omega)
        right_inv := fun ⟨s, _⟩ ↦ Subtype.ext <| by ext i; simp }
    rw [Fintype.card_congr equiv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨σ, hσ⟩ ↦ hpar
      ⟨by have hcd_le : countDown σ ≤ n := by
            simpa [countDown] using
              Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ σ i = 1)
          omega, ⟨(countDown σ : ℤ), by omega⟩⟩⟩
theorem finrank_sector_top_spinHalfTensor (n twoS : ℕ) :
    Module.finrank ℂ
        (sector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n)
          twoS (twoS : ℤ)) =
      if twoS ≤ n ∧ Even (n - twoS) then
        TauCeti.SU2.ballotMultiplicity n ((n - twoS) / 2)
      else 0 := by
  have hrn := (spinHalfTensorStarRep n).finrank_sector_top_add_finrank_eigenspace twoS
  have hw0 := finrank_eigenspace_spinHalfTensorSz n (twoS : ℤ)
  have hw2 := finrank_eigenspace_spinHalfTensorSz n ((twoS : ℤ) + 2)
  rw [show (twoS : ℂ) + 2 = (((twoS : ℤ) + 2 : ℤ) : ℂ) by push_cast; rfl,
    show (twoS : ℂ) = ((twoS : ℤ) : ℂ) by norm_cast] at hrn
  rw [hw0, hw2] at hrn
  split_ifs with hpar
  · have hcond0 : 0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS) := by
      rcases hpar.2 with ⟨r, hr⟩
      exact ⟨by omega, ⟨r, by omega⟩⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond0 h),
      show ((n : ℤ) - twoS).toNat / 2 = (n - twoS) / 2 by omega] at hrn
    rcases eq_or_ne twoS n with hEq | hne
    · subst twoS
      have hcond2 : ¬ (0 ≤ (n : ℤ) - ((n : ℤ) + 2) ∧ Even ((n : ℤ) - ((n : ℤ) + 2))) := by
        intro h
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond2)] at hrn
      simp only [Nat.sub_self, Nat.zero_div, Nat.choose_zero_right, add_zero] at hrn
      rw [Nat.sub_self, Nat.zero_div, TauCeti.SU2.ballotMultiplicity_zero]
      omega
    · have hlt : twoS < n := lt_of_le_of_ne hpar.1 hne
      have hcond2 :
          0 ≤ (n : ℤ) - ((twoS : ℤ) + 2) ∧ Even ((n : ℤ) - ((twoS : ℤ) + 2)) := by
        rcases hpar.2 with ⟨r, hr⟩
        exact ⟨by omega, ⟨r - 1, by omega⟩⟩
      have hkpos : 1 ≤ (n - twoS) / 2 := by rcases hpar.2 with ⟨r, hr⟩; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hkpos
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond2 h),
        show ((n : ℤ) - ((twoS : ℤ) + 2)).toNat / 2 = (n - twoS) / 2 - 1 by omega,
        hk, Nat.add_sub_cancel, ← hk] at hrn
      rw [hk, TauCeti.SU2.ballotMultiplicity_succ, ← hk]
      omega
  · have hcond0 : ¬ (0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS)) := by
      rintro ⟨h0, ⟨r, hr⟩⟩
      exact hpar ⟨by omega, ⟨r.toNat, by omega⟩⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond0)] at hrn
    omega
end SpinHalfTensor
open TauCeti.SU2
theorem ballotMultiplicity_tensor_spin (n twoS : ℕ) (hle : twoS ≤ n) (heven : Even (n - twoS)) :
    0 < ballotMultiplicity n ((n - twoS) / 2) ∧
      ballotMultiplicity n ((n - twoS) / 2) =
        if twoS = n then 1
        else n.choose ((n - twoS) / 2) - n.choose ((n - twoS) / 2 - 1) := by
  refine ⟨ballotMultiplicity_pos (by omega), ?_⟩
  rw [ballotMultiplicity_def]
  rcases heven with ⟨r, hr⟩
  split_ifs <;> first | rfl | omega
end Sl2StarRep
end
end
section
section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]
theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl
end Matrix
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq
theorem commute_eigenspaceProj_of_commute {A X : Matrix d d 𝕜} (hX : Commute A X) (μ : ℝ) :
    Commute (eigenspaceProj A μ) X :=
  hX.cfc_real _
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.mul_cfc, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
end PaperLib.Matrix
end
end
section
section
open Polynomial RCLike
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (hA : A.IsHermitian) (f : ℝ → ℝ)
    {μ : ℝ} {x : EuclideanSpace 𝕜 n} (hx : toEuclideanLin A x = (μ : 𝕜) • x) :
    toEuclideanLin (cfc f A) x = (f μ : 𝕜) • x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  classical
  set s : Finset ℝ := (finite_real_spectrum (A := A)).toFinset ∪ {μ}
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hcfc : cfc f A = aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have haeval : toEuclideanLin (aeval A (q.map (algebraMap ℝ 𝕜))) =
      aeval (toEuclideanLin A) (q.map (algebraMap ℝ 𝕜)) :=
    (aeval_algHom_apply (toLinAlgEquiv (EuclideanSpace.basisFun n 𝕜).toBasis) A _).symm
  rw [hcfc, haeval,
    Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩]
  rw [← hq μ (by simp [s]), ofReal_eval, eval_map_algebraMap]
end Matrix
end
end
section
section
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
theorem spectral_projectors_orthogonal (A : Matrix d d 𝕜) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj A μ * eigenspaceProj A ν = 0 := by
  rw [eigenspaceProj_def, eigenspaceProj_def,
    ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _),
    ← cfc_zero ℝ A]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx, h]
theorem eigenspaceProj_eq_zero_of_notMem_spectrum {A : Matrix d d 𝕜} {μ : ℝ}
    (hμ : μ ∉ spectrum ℝ A) : eigenspaceProj A μ = 0 := by
  rw [eigenspaceProj_def, ← cfc_zero ℝ A]
  exact cfc_congr fun x hx ↦ Set.indicator_of_notMem (by simp [ne_of_mem_of_not_mem hx hμ]) 1
theorem eigenspaceProj_mul_self (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ * eigenspaceProj A μ = eigenspaceProj A μ := by
  rw [eigenspaceProj_def, ← _root_.cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]
theorem isStarProjection_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    IsStarProjection (eigenspaceProj A μ) :=
  ⟨eigenspaceProj_mul_self A μ, (isHermitian_eigenspaceProj A μ).isSelfAdjoint⟩
set_option maxHeartbeats 1500000 in
theorem IsHermitian.toEuclideanLin_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (μ : ℝ) :
    toEuclideanLin (eigenspaceProj A μ) =
      (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection := by
  apply hA.eigenvectorBasis.toBasis.ext
  intro i
  let v := hA.eigenvectorBasis i
  have he : toEuclideanLin A v = ((hA.eigenvalues i : ℝ) : 𝕜) • v := by
    ext j
    simpa [v, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
      congrFun (hA.mulVec_eigenvectorBasis i) j
  change toEuclideanLin (eigenspaceProj A μ) v = (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v
  rw [eigenspaceProj_def]
  rw [hA.toEuclideanLin_cfc_apply_of_apply_eq_smul _ he]
  by_cases h : hA.eigenvalues i = μ
  · have hv : v ∈ Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜) :=
      Module.End.mem_eigenspace_iff.mpr (h ▸ he)
    simpa [h, v] using (Submodule.starProjection_eq_self_iff.mpr hv).symm
  · have hv : v ∈ (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜))ᗮ := by
      intro w hw
      exact (isSymmetric_toEuclideanLin_iff.mpr hA).orthogonalFamily_eigenspaces
        (show (μ : 𝕜) ≠ (hA.eigenvalues i : 𝕜) from fun heq ↦ h (RCLike.ofReal_injective heq.symm)) ⟨w, hw⟩ ⟨v, Module.End.mem_eigenspace_iff.mpr he⟩
    simpa [h, v] using ((Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection_apply_eq_zero_iff.mpr hv).symm
end PaperLib.Matrix
end
end
section
section
namespace TauCeti
abbrev SU2 : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ
namespace SU2
noncomputable def torusMatrix (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(z : ℂ), ((z : ℂ))⁻¹]
@[simp]
theorem torusMatrix_one : torusMatrix 1 = 1 := by
  rw [torusMatrix, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp
@[simp]
theorem torusMatrix_mul (z w : Circle) :
    torusMatrix (z * w) = torusMatrix z * torusMatrix w := by
  rw [torusMatrix, torusMatrix, torusMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [mul_comm]
@[simp]
theorem star_torusMatrix (z : Circle) : star (torusMatrix z) = torusMatrix z⁻¹ := by
  have hz : star (z : ℂ) = ((z : ℂ))⁻¹ := by simpa using (Circle.coe_inv_eq_conj z).symm
  rw [Matrix.star_eq_conjTranspose, torusMatrix, torusMatrix, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  fin_cases i <;> simp [hz]
@[simp]
theorem det_torusMatrix (z : Circle) : (torusMatrix z).det = 1 := by
  rw [torusMatrix, Matrix.det_diagonal]
  simp [Fin.prod_univ_two]
theorem torusMatrix_mem (z : Circle) :
    torusMatrix z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, det_torusMatrix z⟩
  rw [Matrix.mem_unitaryGroup_iff, star_torusMatrix, ← torusMatrix_mul, mul_inv_cancel,
    torusMatrix_one]
noncomputable def torusHom : Circle →* SU2 where
  toFun z := ⟨torusMatrix z, torusMatrix_mem z⟩
  map_one' := Subtype.ext torusMatrix_one
  map_mul' z w := Subtype.ext (torusMatrix_mul z w)
@[simp]
theorem coe_torusHom (z : Circle) : (torusHom z : Matrix (Fin 2) (Fin 2) ℂ) = torusMatrix z := (rfl)
noncomputable def torusExp (θ : ℝ) : SU2 := torusHom (Circle.exp θ)
@[simp]
theorem coe_torusExp (θ : ℝ) :
    (torusExp θ : Matrix (Fin 2) (Fin 2) ℂ)
      = Matrix.diagonal ![Complex.exp (θ * Complex.I), Complex.exp (-(θ * Complex.I))] := by
  rw [torusExp, coe_torusHom, torusMatrix]
  congr 1
  ext i
  fin_cases i <;> simp [← Complex.exp_neg]
@[simp]
theorem torusExp_add (θ φ : ℝ) : torusExp (θ + φ) = torusExp θ * torusExp φ := by
  rw [torusExp, torusExp, torusExp, Circle.exp_add, map_mul]
@[simp]
theorem torusExp_zero : torusExp 0 = 1 := by rw [torusExp, Circle.exp_zero, map_one]
@[simp]
theorem torusExp_neg (θ : ℝ) : torusExp (-θ) = (torusExp θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← torusExp_add, neg_add_cancel, torusExp_zero])
end SU2
end TauCeti
end
end
section
section
section NormalizedStates
open scoped InnerProductSpace
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H]
variable [InnerProductSpace ℂ H]
def expectationValue (A : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  (⟪ψ, A ψ⟫_ℂ).re
end QuantumInformation
end NormalizedStates
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl
def anticommutatorOp [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B + B ∘ₗ A
end QuantumInformation
end OperatorCommutators
section QuantumCovarianceDefs
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable def covariance (A B : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  (1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
    expectationValue A ψ * expectationValue B ψ
end QuantumInformation
end QuantumCovarianceDefs
section PauliOperators
open scoped InnerProductSpace
namespace QuantumInformation
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl
end QuantumInformation
end PauliOperators
end
end
section
section
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]
end QuantumInformation
end CommutatorRingAlgebra
end
end
section
section
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]
lemma bitFlip_ne_self (i : Fin n) (x : Fin n → Bool) : bitFlip i x ≠ x := by
  intro h; have hi := congrFun h i; rw [bitFlip_same] at hi; cases x i <;> simp at hi
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring
end QuantumInformation
end
end
section
section
open scoped Matrix Pointwise Kronecker MatrixGroups
namespace QuantumInformation
section SingleQubitPauliGroup
private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : ZMod 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val
lemma pauliPhase_def (k : ZMod 4) : pauliPhase k = Complex.I ^ k.val :=
  rfl
@[simp, grind =]
lemma pauliPhase_zero : pauliPhase 0 = 1 := by
  simp [pauliPhase_def]
@[simp, grind =]
lemma pauliPhase_one : pauliPhase 1 = Complex.I := by
  rw [pauliPhase_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
@[simp, grind =]
lemma pauliPhase_two : pauliPhase 2 = -1 := by
  rw [pauliPhase_def, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
@[simp, grind =]
lemma pauliPhase_three : pauliPhase 3 = -Complex.I := by
  rw [pauliPhase_def, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, Complex.I_sq, neg_one_mul]
private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl
private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
noncomputable def pauliBitMat (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliXMatC
  | false, true => pauliZMatC
  | true, true => pauliYMat
@[simp] lemma pauliBitMat_false_false : pauliBitMat false false = 1 := rfl
@[simp] lemma pauliBitMat_true_false : pauliBitMat true false = pauliXMatC := rfl
@[simp] lemma pauliBitMat_false_true : pauliBitMat false true = pauliZMatC := rfl
@[simp] lemma pauliBitMat_true_true : pauliBitMat true true = pauliYMat := rfl
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian
def pauliMulPhase (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | false, false, _, _ => 0
  | _, _, false, false => 0
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | true, false, true, false => 0
  | false, true, false, true => 0
  | true, true, true, true => 0
@[simp]
lemma pauliMulPhase_self (x z : Bool) : pauliMulPhase x z x z = 0 := by
  cases x <;> cases z <;> rfl
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]
end SingleQubitPauliGroup
end QuantumInformation
end
end
section
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section MultiQubitPauliGroup
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))
lemma pauliNMat_def {n : ℕ} (k : ZMod 4) (x z a b : Fin n → Bool) :
    pauliNMat k x z a b = pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) :=
  rfl
@[simp]
lemma pauliNMat_zero_false_false {n : ℕ} :
    pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext a b
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    simp [Matrix.one_apply_ne hne]
lemma pauliNMat_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      pauliNMat (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := by
  classical
  ext a c
  rw [Matrix.mul_apply, pauliNMat_def]
  have hsum :
      (∑ b : Fin n → Bool, pauliNMat k₁ x₁ z₁ a b * pauliNMat k₂ x₂ z₂ b c) =
        (pauliPhase k₁ * pauliPhase k₂) *
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
              pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pauliNMat_def, pauliNMat_def, Finset.prod_mul_distrib]
    ring
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  have hfactor : ∀ i : Fin n,
      (∑ b' : Bool,
        pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))) =
        pauliPhase (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) *
          pauliBitMat (xor (x₁ i) (x₂ i)) (xor (z₁ i) (z₂ i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (c i)) := by
    intro i
    rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i)))
        (fun b'' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) b'' *
          pauliBitMat (x₂ i) (z₂ i) b'' (finTwoEquiv.symm (c i)))
        (fun _ ↦ rfl),
      ← Matrix.mul_apply, pauliBitMat_mul]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, prod_pauliPhase, pauliPhase_add, pauliPhase_add]
  ring
@[simp]
lemma pauliNMat_conjTranspose {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z)ᴴ = pauliNMat (-k) x z := by
  ext b a
  rw [Matrix.conjTranspose_apply, pauliNMat_def, pauliNMat_def, star_mul, star_pauliPhase,
    mul_comm _ (pauliPhase (-k))]
  congr 1
  change (starRingEnd ℂ)
      (∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) =
    ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (a i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hH := congrFun (congrFun (pauliBitMat_isHermitian (x i) (z i)).eq
    (finTwoEquiv.symm (b i))) (finTwoEquiv.symm (a i))
  simpa [Matrix.conjTranspose_apply] using hH
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩
@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)
lemma pauliSiteX_def {n : ℕ} (i : Fin n) :
    pauliSiteX i = pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) :=
  rfl
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)
lemma pauliSiteY_def {n : ℕ} (i : Fin n) :
    pauliSiteY i =
      pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true) :=
  rfl
noncomputable def pauliSiteZ {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true)
lemma pauliSiteZ_def {n : ℕ} (i : Fin n) :
    pauliSiteZ i = pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true) :=
  rfl
private lemma pauliBitMat_mul_eq_apply {n : ℕ} (i : Fin n) (x z : Fin n → Bool)
    (hother : ∀ j ≠ i, x j = false ∧ z j = false) (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat (n := n) 0 x z) ψ).ofLp a =
      (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (a i)) * ψ.ofLp a) +
        (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (!(a i))) *
          ψ.ofLp (bitFlip i a)) := by
  classical
  change (pauliNMat (n := n) 0 x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec]
  simp only [dotProduct, pauliNMat_def, pauliPhase_zero, one_mul]
  have hprod_vanish : ∀ b : Fin n → Bool, (∃ j ≠ i, b j ≠ a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        0 := by
    intro b ⟨j, hji, hba⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    obtain ⟨hxj, hzj⟩ := hother j hji
    rw [hxj, hzj, pauliBitMat_false_false,
      Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hba.symm)]
  have hrest_one : ∀ b : Fin n → Bool, (∀ j ≠ i, b j = a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
    intro b hb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : (∏ j ∈ Finset.univ.erase i,
        pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji := (Finset.mem_erase.mp hj).1
      obtain ⟨hxj, hzj⟩ := hother j hji
      rw [hxj, hzj, hb j hji, pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [h1, mul_one]
  have hsub : ∀ b : Fin n → Bool, b ≠ a → b ≠ bitFlip i a →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b = 0 := by
    intro b hba hbfa
    suffices h : ∃ j ≠ i, b j ≠ a j by rw [hprod_vanish b h, zero_mul]
    by_contra hnone
    push Not at hnone
    by_cases hbi : b i = a i
    · exact hba (funext fun j ↦ if hj : j = i then hj ▸ hbi else hnone j hj)
    · have hbni : b i = !(a i) := by cases hb' : b i <;> cases ha' : a i <;> simp_all
      exact hbfa (funext fun j ↦ if hj : j = i then by simp [hj, hbni]
        else by simp [bitFlip_ne a hj, hnone j hj])
  have hmem : bitFlip i a ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨bitFlip_ne_self i a, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hmem]
  have hzero : (∑ b ∈ (Finset.univ.erase a).erase (bitFlip i a),
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ hsub b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      (Finset.mem_erase.mp hb).1
  rw [hzero, add_zero, hrest_one a (fun _ _ ↦ rfl),
    hrest_one (bitFlip i a) (fun j hji ↦ bitFlip_ne a hji), bitFlip_same]
theorem toEuclideanLin_pauliSiteZ {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteZ i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZOp i := by
  ext ψ a
  rw [pauliSiteZ_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliZOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteX {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteX i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliXOp i := by
  ext ψ a
  rw [pauliSiteX_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliXOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteY {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteY i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliYOp i := by
  ext ψ a
  rw [pauliSiteY_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliYOp_apply]
  cases a i <;> simp [finTwoEquiv]
end MultiQubitPauliGroup
end QuantumInformation
end
end
section
namespace Papers.arxiv_2607_21798
section
noncomputable def pairEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  3 / 8 - s * (s + 1) / (2 * (n : ℕ))
noncomputable def workingEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  -(s * (s + 1)) / (n : ℕ)
theorem workingEnergy_def (n : ℕ+) (s : ℝ) :
    workingEnergy n s = -(s * (s + 1)) / (n : ℕ) := rfl
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0
noncomputable def sectorDavies (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ ω ∈ sectorFrequencies energy, (min 1 (Real.exp (-β * ω)) : ℝ) •
    ∑ k, let B := sectorComponent energy P (J k) ω
         Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B))
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
private abbrev Papers_arxiv_2607_21798_DaviesSymmetry_Mat (d : Type*) := Matrix d d ℂ
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]
noncomputable def hamiltonianDavies (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorDavies (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H (μ : ℝ)) J β X
noncomputable def daviesLinearMap (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun := hamiltonianDavies H hH J β
  map_add' X Y := by
    unfold hamiltonianDavies sectorDavies
    simp only [mul_add, add_mul, smul_add, add_add_add_comm, add_sub_add_comm,
      Finset.sum_add_distrib]
  map_smul' c X := by
    unfold hamiltonianDavies sectorDavies
    simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm _ c,
      ← smul_sub, Finset.smul_sum]
theorem daviesLinearMap_apply (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    daviesLinearMap H hH J β X = hamiltonianDavies H hH J β X := by
  unfold daviesLinearMap
  rfl
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re
noncomputable def thermalDensity (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  (thermalPartition H β)⁻¹ • thermalWeight H β
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β
theorem thermalPartition_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < thermalPartition H β := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change 0 < (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)
theorem thermalWeight_mul (H : Matrix d d ℂ) (β γ : ℝ) :
    thermalWeight H β * thermalWeight H γ = thermalWeight H (β + γ) := by
  unfold thermalWeight
  rw [← cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring
omit [DecidableEq d] in
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
private abbrev Papers_arxiv_2607_21798_DaviesDivergence_Mat (d : Type*) := Matrix d d ℂ
private def sandwichTrace (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (R * Xᴴ * R * Y).trace
private noncomputable def rate (β ω : ℝ) : ℝ := min 1 (Real.exp (-β * ω))
private noncomputable def evenRate (β ω : ℝ) : ℝ := Real.exp (-β * |ω| / 2)
private def forwardTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := Bᴴ * (B * Y - Y * B)
private def reverseTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (Y * B - B * Y) * Bᴴ
variable {ι a : Type*} [Fintype ι] [Fintype a]
variable [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
theorem thermalWeight_mul_neg {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalWeight H β * thermalWeight H (-β) = 1 := by
  rw [thermalWeight_mul, add_neg_cancel, thermalWeight]
  simpa only [neg_zero, zero_mul, Real.exp_zero] using cfc_const_one ℝ H hH.isSelfAdjoint
theorem gibbsKMS_self_eq_hilbertSchmidt (H : Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    let Q := thermalWeight H (β / 4)
    gibbsKMS H β X X = ((Q * X * Q)ᴴ * (Q * X * Q)).trace / thermalPartition H β := by
  intro Q
  have hQQ : Q * Q = thermalWeight H (β / 2) := by
    rw [thermalWeight_mul, show β / 4 + β / 4 = β / 2 by ring]
  have hQ : Qᴴ = Q := (thermalWeight_isHermitian H _).eq
  rw [gibbsKMS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, ← hQQ]
  congr 1
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [mul_assoc]
theorem gibbsKMS_self_nonneg [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : 0 ≤ (gibbsKMS H β X X).re := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re]
  apply div_nonneg _ (thermalPartition_pos hH β).le
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
theorem gibbsKMS_self_eq_zero_iff [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : gibbsKMS H β X X = 0 ↔ X = 0 := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, div_eq_zero_iff, or_iff_left
    (Complex.ofReal_ne_zero.mpr (thermalPartition_pos hH β).ne'),
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro h
    let Q := thermalWeight H (β / 4)
    let V := thermalWeight H (-(β / 4))
    have h₁ : Q * V = 1 := thermalWeight_mul_neg hH _
    have h₂ : V * Q = 1 := by simpa only [neg_neg] using thermalWeight_mul_neg hH (-(β / 4))
    have hh := congrArg (fun A : Matrix d d ℂ ↦ V * A * V) h
    change V * (Q * X * Q) * V = V * 0 * V at hh
    simpa only [← mul_assoc, h₂, one_mul, mul_zero, zero_mul, mul_assoc X Q V, h₁,
      mul_one] using hh
  · rintro rfl
    simp
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix ComplexConjugate
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
theorem gibbsKMS_conj (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) :
    conj (gibbsKMS H β X Y) = gibbsKMS H β Y X := by
  simp only [gibbsKMS, map_div₀, Complex.conj_ofReal]
  congr 1
  change star _ = _
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H _).eq,
    Matrix.conjTranspose_conjTranspose, mul_assoc]
  let R := thermalWeight H (β / 2)
  change (Yᴴ * (R * (X * R))).trace = (R * (Yᴴ * (R * X))).trace
  rw [← mul_assoc R X R, Matrix.trace_mul_cycle']
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open QuantumInformation Matrix
noncomputable def sitePauli {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ![(pauliSiteX i).val, (pauliSiteY i).val, (pauliSiteZ i).val] axis
@[simp] theorem sitePauli_x {n : ℕ} (i : Fin n) :
    sitePauli 0 i = (pauliSiteX i).val := rfl
@[simp] theorem sitePauli_y {n : ℕ} (i : Fin n) :
    sitePauli 1 i = (pauliSiteY i).val := rfl
@[simp] theorem sitePauli_z {n : ℕ} (i : Fin n) :
    sitePauli 2 i = (pauliSiteZ i).val := rfl
noncomputable def siteSpin {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • sitePauli axis i
noncomputable def collectiveSpin (n : ℕ) (axis : Fin 3) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i, siteSpin axis i
noncomputable def totalSpinSquared (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis, (collectiveSpin n axis) ^ 2
noncomputable def pairInteraction (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
    if i < j then siteSpin axis i * siteSpin axis j else 0
noncomputable def pairHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • pairInteraction n
noncomputable def workingHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n
theorem workingHamiltonian_def (n : ℕ+) :
    workingHamiltonian n = (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n := by
  simp [workingHamiltonian]
private theorem sitePauli_mul_self {n : ℕ} (a : Fin 3) (i : Fin n) :
    sitePauli a i * sitePauli a i = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using pauliXOp_comp_self i
  · rw [sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using pauliYOp_comp_self i
  · rw [sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using pauliZOp_comp_self i
private theorem sitePauli_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (sitePauli a i) (sitePauli a j) := by
  change sitePauli a i * sitePauli a j = sitePauli a j * sitePauli a i
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using sub_eq_zero.mp (commutatorOp_pauliXOp i j)
  · rw [sitePauli_y, sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using sub_eq_zero.mp (commutatorOp_pauliYOp i j)
  · rw [sitePauli_z, sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using sub_eq_zero.mp (commutatorOp_pauliZOp i j)
theorem siteSpin_isHermitian {n : ℕ} (a : Fin 3) (i : Fin n) : (siteSpin a i).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (by norm_num [IsSelfAdjoint] : IsSelfAdjoint (1 / 2 : ℂ))
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, toEuclideanLin_pauliSiteX]
    exact isSymmetric_pauliXOp i
  · rw [sitePauli_y, toEuclideanLin_pauliSiteY]
    exact isSymmetric_pauliYOp i
  · rw [sitePauli_z, toEuclideanLin_pauliSiteZ]
    exact isSymmetric_pauliZOp i
theorem collectiveSpin_isHermitian (n : ℕ) (a : Fin 3) : (collectiveSpin n a).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun i _ ↦ siteSpin_isHermitian a i
theorem totalSpinSquared_isHermitian (n : ℕ) : (totalSpinSquared n).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun a _ ↦ (collectiveSpin_isHermitian n a).pow 2
theorem siteSpin_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (siteSpin a i) (siteSpin a j) := by
  change siteSpin a i * siteSpin a j = siteSpin a j * siteSpin a i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, (sitePauli_commute a i j).eq]
theorem siteSpin_sq {n : ℕ} (a : Fin 3) (i : Fin n) :
    (siteSpin a i)^2 = (1 / 4 : ℂ) • 1 := by
  rw [siteSpin, pow_two, Matrix.smul_mul, Matrix.mul_smul, sitePauli_mul_self, smul_smul]
  norm_num
theorem site_casimir {n : ℕ} (i : Fin n) :
    (∑ a, (siteSpin a i)^2) = (3 / 4 : ℂ) • 1 := by
  simp only [siteSpin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module
private theorem sum_sq_expand {n : ℕ} {R : Type*} [Ring R]
    (f : Fin n → R) (hc : ∀ i j, Commute (f i) (f j)) :
    (∑ i, f i)^2 = (∑ i, f i ^ 2) +
      ((∑ i, ∑ j, if i < j then f i * f j else 0) +
       (∑ i, ∑ j, if i < j then f i * f j else 0)) := by
  classical
  let g (i j : Fin n) := if i < j then f i * f j else 0
  have h (i j : Fin n) :
      f i * f j = (if i = j then f i ^ 2 else 0) + (g i j + g j i) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [g, hij, ne_of_lt hij, not_lt_of_gt hij]
    · simp [g, pow_two]
    · simp [g, hji, ne_of_gt hji, not_lt_of_gt hji, (hc i j).eq]
  rw [pow_two, Fintype.sum_mul_sum]
  have hsum :
      (∑ i, ∑ j, f i * f j) =
        ∑ i, ∑ j, ((if i = j then f i ^ 2 else 0) + (g i j + g j i)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ g j i)]
  simp [g]
theorem totalSpinSquared_eq (n : ℕ) :
    totalSpinSquared n = (3 * n / 4 : ℂ) • 1 + (2 : ℂ) • pairInteraction n := by
  unfold totalSpinSquared collectiveSpin pairInteraction
  have hex (a : Fin 3) := sum_sq_expand (siteSpin (n := n) a) (siteSpin_commute a)
  simp_rw [hex, siteSpin_sq, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
theorem pairHamiltonian_eq_casimir (n : ℕ+) :
    pairHamiltonian n =
      (3 / 8 : ℂ) • 1 - (1 / (2 * (n : ℕ)) : ℂ) • totalSpinSquared n := by
  rw [pairHamiltonian, totalSpinSquared_eq]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  match_scalars <;> field_simp
  ring
theorem hamiltonians_isHermitian (n : ℕ+) :
    (pairHamiltonian n).IsHermitian ∧ (workingHamiltonian n).IsHermitian := by
  rw [pairHamiltonian_eq_casimir, workingHamiltonian]
  have h := totalSpinSquared_isHermitian (n : ℕ)
  exact ⟨(Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      (h.smul (by simp [IsSelfAdjoint])), h.smul (by simp [IsSelfAdjoint])⟩
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Filter Asymptotics
noncomputable def pairDavies (n : ℕ+) (β : ℝ) :=
  daviesLinearMap (pairHamiltonian n) (hamiltonians_isHermitian n).1
    (fun j : Fin 3 × Fin (n : ℕ) ↦ siteSpin j.1 j.2) β
noncomputable def workingDavies (n : ℕ+) (β : ℝ) :=
  daviesLinearMap (workingHamiltonian n) (hamiltonians_isHermitian n).2
    (fun j : Fin 3 × Fin (n : ℕ) ↦ siteSpin j.1 j.2) β
def IsDaviesGap {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) : Prop :=
  IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g
theorem isDaviesGap_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) :
    IsDaviesGap L g ↔ IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g := Iff.rfl
theorem IsDaviesGap.unique {M : Type*} [AddCommGroup M] [Module ℂ M]
    {L : M →ₗ[ℂ] M} {g h : ℝ} (hg : IsDaviesGap L g) (hh : IsDaviesGap L h) : g = h :=
  IsLeast.unique hg hh
def GapRegimes (β : ℝ) (gap : ℕ+ → ℝ) : Prop :=
  (β < 2 → gap =Θ[atTop] (fun _ ↦ (1 : ℝ))) ∧
  (2 < β → gap =Θ[atTop] (fun n ↦ (((n : ℕ) : ℝ))⁻¹)) ∧
  (β = 2 → (fun n : ℕ+ ↦ (((n : ℕ) : ℝ))⁻¹) =O[atTop] gap ∧
    gap =O[atTop] (fun n ↦ (Real.sqrt (n : ℕ))⁻¹))
def PrintedGapStatement : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∃ gap : ℕ+ → ℝ, (∀ n, IsDaviesGap (pairDavies n β) (gap n)) ∧
    GapRegimes β gap
def WorkingGapStatement : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∃ gap : ℕ+ → ℝ, (∀ n, IsDaviesGap (workingDavies n β) (gap n)) ∧
    GapRegimes β gap
end Papers.arxiv_2607_21798
end
end
section
section
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
lemma anticommutatorOp_def [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) :
    anticommutatorOp A B = A ∘ₗ B + B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma anticommutatorOp_apply [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    anticommutatorOp A B v = A (B v) + B (A v) :=
  rfl
end QuantumInformation
end OperatorCommutators
section CommutatorSemiringAlgebra
namespace QuantumInformation
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
lemma anticommutatorOp_comm (A B : V →ₗ[R] V) :
    anticommutatorOp A B = anticommutatorOp B A := by
  rw [anticommutatorOp_def, anticommutatorOp_def, add_comm]
end QuantumInformation
end CommutatorSemiringAlgebra
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
end QuantumInformation
end CommutatorRingAlgebra
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliZOp_comp_pauliXOp_same (i : Fin n) :
    pauliZOp i ∘ₗ pauliXOp i = Complex.I • pauliYOp i := by
  ext ψ x; cases h : x i <;> simp [h, ← mul_assoc]
lemma pauliXOp_comp_pauliYOp_same (i : Fin n) :
    pauliXOp i ∘ₗ pauliYOp i = Complex.I • pauliZOp i := by ext ψ x; cases h : x i <;> simp [h]
lemma pauliYOp_comp_pauliZOp_same (i : Fin n) :
    pauliYOp i ∘ₗ pauliZOp i = Complex.I • pauliXOp i := by ext ψ x; cases h : x i <;> simp [h]
@[simp] lemma anticommutatorOp_pauliXOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliZOp i) = 0 := by
  ext ψ x; simp [anticommutatorOp_apply, neg_mul]
@[simp] lemma anticommutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    anticommutatorOp (pauliZOp i) (pauliXOp i) = 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_pauliXOp_pauliZOp_same]
@[simp] lemma anticommutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliYOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
@[simp] lemma anticommutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliYOp i) (pauliZOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
private lemma commutatorOp_eq_two_mul_I_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} (hanti : anticommutatorOp A B = 0) (hcomp : A ∘ₗ B = Complex.I • C) :
    commutatorOp A B = ((2 : ℂ) * Complex.I) • C := by
  rw [commutatorOp_def, eq_neg_of_add_eq_zero_right hanti, sub_neg_eq_add, hcomp, ← two_smul ℂ,
    smul_smul]
lemma commutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    commutatorOp (pauliZOp i) (pauliXOp i) = ((2 : ℂ) * Complex.I) • pauliYOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliZOp_pauliXOp_same i)
    (pauliZOp_comp_pauliXOp_same i)
lemma commutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    commutatorOp (pauliXOp i) (pauliYOp i) = ((2 : ℂ) * Complex.I) • pauliZOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliXOp_pauliYOp_same i)
    (pauliXOp_comp_pauliYOp_same i)
lemma commutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    commutatorOp (pauliYOp i) (pauliZOp i) = ((2 : ℂ) * Complex.I) • pauliXOp i :=
  commutatorOp_eq_two_mul_I_smul (anticommutatorOp_pauliYOp_pauliZOp_same i)
    (pauliYOp_comp_pauliZOp_same i)
lemma commutatorOp_pauliZOp_pauliXOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliZOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliZOp_apply, bitFlip_ne x hij]
lemma commutatorOp_pauliXOp_pauliYOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliXOp i) (pauliYOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, pauliYOp_apply, bitFlip_ne x hij.symm,
    bitFlip_comm j i x]
lemma commutatorOp_pauliYOp_pauliZOp_of_ne {i j : Fin n} (hij : i ≠ j) :
    commutatorOp (pauliYOp i) (pauliZOp j) = 0 := by
  ext ψ x; simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, pauliZOp_apply, bitFlip_ne x hij.symm]; ring
end QuantumInformation
end
end
section
section
namespace XXXSpinChain
open QuantumInformation
open scoped BigOperators InnerProductSpace
section SiteSwap
def bitSwap {N : ℕ} (i j : Fin N) (x : Fin N → Bool) : Fin N → Bool := fun k ↦ x (Equiv.swap i j k)
@[simp, grind =] lemma bitSwap_apply {N : ℕ} (i j : Fin N) (x : Fin N → Bool) (k : Fin N) :
    bitSwap i j x k = x (Equiv.swap i j k) := by rfl
private lemma bitSwap_of_eq {N : ℕ} {i j : Fin N} {x : Fin N → Bool} (h : x i = x j) :
    bitSwap i j x = x := by
  ext k; simp only [bitSwap_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
def siteSwapOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitSwap i j x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =] lemma siteSwapOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (siteSwapOp i j ψ).ofLp x = ψ.ofLp (bitSwap i j x) := by rfl
end SiteSwap
section SpinLadderAndDot
noncomputable def pauliDotOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) :=
  pauliXOp i * pauliXOp j + pauliYOp i * pauliYOp j + pauliZOp i * pauliZOp j
@[simp, grind =] lemma pauliDotOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N) :
    pauliDotOp i j ψ =
      pauliXOp i (pauliXOp j ψ) + pauliYOp i (pauliYOp j ψ) + pauliZOp i (pauliZOp j ψ) := by rfl
private lemma bitFlip_bitFlip_eq_bitSwap {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {x : Fin N → Bool} (hneq : x i ≠ x j) : bitFlip j (bitFlip i x) = bitSwap i j x := by
  ext m; by_cases hmi : m = i
  · rw [hmi]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
  · by_cases hmj : m = j
    · rw [hmj]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
    · simp [bitFlip_apply, bitSwap_apply, Equiv.swap_apply_of_ne_of_ne hmi hmj, hmi, hmj]
end SpinLadderAndDot
section Symmetries
noncomputable def totalSpinX (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i
lemma totalSpinX_def (N : ℕ) : totalSpinX N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i := by rfl
noncomputable def totalSpinY (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i
lemma totalSpinY_def (N : ℕ) : totalSpinY N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i := by rfl
noncomputable def totalSpinZ (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliZOp i
lemma totalSpinZ_def (N : ℕ) : totalSpinZ N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliZOp i := by rfl
private lemma commutatorOp_sum_pauli {N : ℕ} (A B C : Fin N → Module.End ℂ (QubitSpace N))
    (hsame : ∀ i, commutatorOp (A i) (B i) = ((2 : ℂ) * Complex.I) • C i)
    (hne : ∀ i j, i ≠ j → commutatorOp (A i) (B j) = 0) :
    commutatorOp ((1 / 2 : ℂ) • ∑ i : Fin N, A i) ((1 / 2 : ℂ) • ∑ j : Fin N, B j) =
      Complex.I • ((1 / 2 : ℂ) • ∑ i : Fin N, C i) := by
  apply LinearMap.ext; intro ψ
  have hsum : (∑ i : Fin N, ((∑ j : Fin N, A i (B j ψ)) - ∑ j : Fin N, B j (A i ψ))) =
      ∑ i : Fin N, ((2 : ℂ) * Complex.I) • C i ψ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simpa [commutatorOp_apply] using DFunLike.congr_fun (hsame i) ψ
    · intro j _ hji; simpa [commutatorOp_apply] using DFunLike.congr_fun (hne i j hji.symm) ψ
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp only [commutatorOp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    ← Finset.smul_sum]
  rw [← smul_sub, ← smul_sub, smul_smul, Finset.sum_comm (f := fun x d ↦ A d (B x ψ)),
    ← Finset.sum_sub_distrib, hsum, ← Finset.smul_sum, smul_smul, smul_smul]; congr 1; ring
theorem commutatorOp_totalSpinX_totalSpinY (N : ℕ) :
    commutatorOp (totalSpinX N) (totalSpinY N) = Complex.I • totalSpinZ N :=
  commutatorOp_sum_pauli pauliXOp pauliYOp pauliZOp commutatorOp_pauliXOp_pauliYOp_same
    fun _ _ hij ↦ commutatorOp_pauliXOp_pauliYOp_of_ne hij
theorem commutatorOp_totalSpinY_totalSpinZ (N : ℕ) :
    commutatorOp (totalSpinY N) (totalSpinZ N) = Complex.I • totalSpinX N :=
  commutatorOp_sum_pauli pauliYOp pauliZOp pauliXOp commutatorOp_pauliYOp_pauliZOp_same
    fun _ _ hij ↦ commutatorOp_pauliYOp_pauliZOp_of_ne hij
theorem commutatorOp_totalSpinZ_totalSpinX (N : ℕ) :
    commutatorOp (totalSpinZ N) (totalSpinX N) = Complex.I • totalSpinY N :=
  commutatorOp_sum_pauli pauliZOp pauliXOp pauliYOp commutatorOp_pauliZOp_pauliXOp_same
    fun _ _ hij ↦ commutatorOp_pauliZOp_pauliXOp_of_ne hij
end Symmetries
end XXXSpinChain
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation XXXSpinChain
private theorem totalSpin_components (n : ℕ) :
    toEuclideanLin (collectiveSpin n 0) = totalSpinX n ∧
    toEuclideanLin (collectiveSpin n 1) = totalSpinY n ∧
    toEuclideanLin (collectiveSpin n 2) = totalSpinZ n := by
  simp [collectiveSpin, siteSpin, totalSpinX_def, totalSpinY_def, totalSpinZ_def,
    Finset.smul_sum, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
    toEuclideanLin_pauliSiteZ]
theorem collectiveSpin_commutators (n : ℕ) :
    let X := collectiveSpin n 0
    let Y := collectiveSpin n 1
    let Z := collectiveSpin n 2
    X * Y - Y * X = Complex.I • Z ∧
    Y * Z - Z * Y = Complex.I • X ∧
    Z * X - X * Z = Complex.I • Y := by
  dsimp only
  obtain ⟨hx, hy, hz⟩ := totalSpin_components n
  refine ⟨toEuclideanLin.injective ?_, toEuclideanLin.injective ?_, toEuclideanLin.injective ?_⟩
  all_goals simp only [map_sub, map_smul, Matrix.toLpLin_mul_same, hx, hy, hz]
  · exact commutatorOp_totalSpinX_totalSpinY n
  · exact commutatorOp_totalSpinY_totalSpinZ n
  · exact commutatorOp_totalSpinZ_totalSpinX n
private theorem Papers_arxiv_2607_21798_SpinIsotropy_casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel
theorem totalSpinSquared_commute_collectiveSpin (n : ℕ) (a : Fin 3) :
    Commute (totalSpinSquared n) (collectiveSpin n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := collectiveSpin_commutators n
  rw [totalSpinSquared, Fin.sum_univ_three]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact Papers_arxiv_2607_21798_SpinIsotropy_casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((collectiveSpin n 0) ^ 2)]
    exact Papers_arxiv_2607_21798_SpinIsotropy_casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((collectiveSpin n 2) ^ 2), ← add_assoc]
    exact Papers_arxiv_2607_21798_SpinIsotropy_casimir_commutes_first _ _ _ hzx hyz
theorem workingHamiltonian_commute_collectiveSpin (n : ℕ+) (a : Fin 3) :
    Commute (workingHamiltonian n) (collectiveSpin n a) := by
  rw [workingHamiltonian_def]
  exact (totalSpinSquared_commute_collectiveSpin _ a).smul_left _
theorem cfc_workingHamiltonian_commute_collectiveSpin (n : ℕ+) (a : Fin 3) (f : ℝ → ℝ) :
    Commute (cfc f (workingHamiltonian n)) (collectiveSpin n a) :=
  (workingHamiltonian_commute_collectiveSpin n a).cfc_real f
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
open scoped InnerProductSpace
private noncomputable def jumpMap {d : Type*} [Fintype d] [DecidableEq d]
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ) (X B : Matrix d d ℂ) :=
  hamiltonianDavies H hH (fun _ : Unit ↦ B) β X
noncomputable def collectiveDavies (n : ℕ+) (β : ℝ) :
    Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  daviesLinearMap (workingHamiltonian n) (hamiltonians_isHermitian n).2 (collectiveSpin n) β
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
def spinMultiplicity : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, j =>
    (2 * (k + 1) + j).choose (k + 1) - (2 * (k + 1) + j).choose k
theorem spinMultiplicity_eq_binomialDifference (k j : ℕ) :
    spinMultiplicity k j = (2 * k + j).choose k -
      (if k = 0 then 0 else (2 * k + j).choose (k - 1)) := by
  cases k <;> simp [spinMultiplicity]
def spinSectorDimension (k j : ℕ) : ℕ :=
  (j + 1) * spinMultiplicity k j
theorem spinSectorDimension_def (k j : ℕ) :
    spinSectorDimension k j = (j + 1) * spinMultiplicity k j := by
  simp [spinSectorDimension]
theorem spinSectorDimension_mul (k j : ℕ) :
    spinSectorDimension k j * (k + j + 1) = (j + 1) ^ 2 * (2 * k + j).choose k := by
  cases k with
  | zero => simp [spinSectorDimension, spinMultiplicity, sq]
  | succ k =>
    let n := 2 * (k + 1) + j
    have hle : n.choose k ≤ n.choose (k + 1) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [n]; omega)
    have hratio := Nat.choose_succ_right_eq n k
    have hn : n - k = k + 1 + j + 1 := by dsimp [n]; omega
    rw [hn] at hratio
    change ((j + 1) * (n.choose (k + 1) - n.choose k)) * _ = _ * n.choose (k + 1)
    have hd := Nat.sub_add_cancel hle
    have h : (n.choose (k + 1) - n.choose k) * (k + 1 + j + 1) =
        (j + 1) * n.choose (k + 1) := by
      let d := n.choose (k + 1) - n.choose k
      change d * _ = _
      have he : d * (k + 1 + j + 1) + n.choose k * (k + 1 + j + 1) =
          n.choose (k + 1) * (k + 1 + j + 1) := by
        rw [← Nat.add_mul, hd]
      nlinarith only [he, hratio]
    calc
      _ = (j + 1) * ((n.choose (k + 1) - n.choose k) * (k + 1 + j + 1)) := by ring
      _ = _ := by rw [h]; ring
theorem spinSectorDimension_eq (k j : ℕ) :
    (spinSectorDimension k j : ℝ) =
      ((j : ℝ) + 1) ^ 2 / ((k : ℝ) + j + 1) * (2 * k + j).choose k := by
  have h : (spinSectorDimension k j : ℝ) * (k + j + 1 : ℝ) =
      ((j : ℝ) + 1) ^ 2 * (2 * k + j).choose k := by
    exact_mod_cast spinSectorDimension_mul k j
  have hpos : (0 : ℝ) < k + j + 1 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']
  exact h
theorem spinSectorDimension_pos (k j : ℕ) : 0 < spinSectorDimension k j := by
  have h := spinSectorDimension_mul k j
  have hb : 0 < (2 * k + j).choose k := Nat.choose_pos (by omega)
  by_contra! hzero
  rw [Nat.eq_zero_of_le_zero hzero, Nat.zero_mul] at h
  have : 0 < (j + 1) ^ 2 * (2 * k + j).choose k := by positivity
  omega
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation Sl2StarRep
def spinBits {n : ℕ} (σ : Fin n → Fin 2) : Fin n → Bool := fun i ↦ finTwoEquiv (σ i)
theorem spinBits_apply {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) :
    spinBits σ i = finTwoEquiv (σ i) := by rfl
noncomputable def spinBasis (n : ℕ) :
    QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight fun _ : Fin n ↦ finTwoEquiv.symm)
theorem spinBasis_apply {n : ℕ} (v : QubitSpace n) (σ : Fin n → Fin 2) :
    (spinBasis n v).ofLp σ = v.ofLp (spinBits σ) := by rfl
private theorem update_flip {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) (c : Fin 2)
    (h : finTwoEquiv c = !(finTwoEquiv (σ i))) :
    spinBits (Function.update σ i c) = bitFlip i (spinBits σ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa [spinBits, bitFlip] using h
  · simp [spinBits, bitFlip, hj]
private theorem cartesian_apply {n : ℕ} (a : Fin 3) (v : QubitSpace n) (b : Fin n → Bool) :
    (toEuclideanLin (collectiveSpin n a) v).ofLp b =
      ∑ i : Fin n, (1 / 2 : ℂ) * (toEuclideanLin (sitePauli a i) v).ofLp b := by
  simp [collectiveSpin, siteSpin, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
private theorem cartesian_z {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 2) v) = spinHalfTensorSz n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, cartesian_apply, spinHalfTensorSz_apply, spinHalfSzWeight_apply]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [sitePauli_z, toEuclideanLin_pauliSiteZ, pauliZOp_apply, spinBasis_apply, spinBits, h,
      bitSpin, finTwoEquiv]
private theorem Papers_arxiv_2607_21798_TensorSpectrum_cartesian_raise {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 0) v +
      Complex.I • toEuclideanLin (collectiveSpin n 1) v) =
      spinHalfTensorSp n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.add_apply, PiLp.smul_apply, cartesian_apply, cartesian_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, spinHalfTensorSp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · have hf := update_flip σ i 1 (by simp [h, finTwoEquiv])
    simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, spinBasis_apply, h, hf, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
    ring
  · simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, h, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
private theorem Papers_arxiv_2607_21798_TensorSpectrum_cartesian_lower {n : ℕ} (v : QubitSpace n) :
    spinBasis n (toEuclideanLin (collectiveSpin n 0) v -
      Complex.I • toEuclideanLin (collectiveSpin n 1) v) =
      spinHalfTensorSm n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.sub_apply, PiLp.smul_apply, cartesian_apply, cartesian_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, spinHalfTensorSm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, h, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
  · have hf := update_flip σ i 0 (by simp [h, finTwoEquiv])
    simp [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY,
      pauliXOp_apply, pauliYOp_apply, spinBasis_apply, h, hf, spinBits, bitSpin, finTwoEquiv]
    ring_nf
    simp [Complex.I_sq]
    ring
noncomputable def inSpinBasis (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ ≃ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2)) :=
  (Matrix.toLpLinAlgEquiv 2).trans ((spinBasis n).toLinearEquiv.conjAlgEquiv ℂ)
theorem inSpinBasis_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (v : QubitSpace n) :
    inSpinBasis n A (spinBasis n v) = spinBasis n (toEuclideanLin A v) := by
  change spinBasis n (toEuclideanLin A ((spinBasis n).symm (spinBasis n v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
private theorem Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {T : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2))}
    (h : ∀ v, spinBasis n (toEuclideanLin A v) = T (spinBasis n v)) : inSpinBasis n A = T := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
  exact (inSpinBasis_apply A v).trans (h v)
private theorem Papers_arxiv_2607_21798_TensorSpectrum_cartesian_casimir (n : ℕ) :
    let X := collectiveSpin n 0
    let Y := collectiveSpin n 1
    let Z := collectiveSpin n 2
    totalSpinSquared n = Z ^ 2 +
      (1 / 2 : ℂ) • ((X + Complex.I • Y) * (X - Complex.I • Y) +
        (X - Complex.I • Y) * (X + Complex.I • Y)) := by
  intro X Y Z
  change (∑ a : Fin 3, collectiveSpin n a ^ 2) = _
  rw [Fin.sum_univ_three]
  change X ^ 2 + Y ^ 2 + Z ^ 2 = _
  simp only [pow_two, add_mul, sub_mul, mul_sub, mul_add, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  match_scalars <;> norm_num [← pow_two, Complex.I_sq]
theorem inSpinBasis_raise (n : ℕ) :
    inSpinBasis n (collectiveSpin n 0 + Complex.I • collectiveSpin n 1) = spinHalfTensorSp n := by
  apply Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext
  simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using
    (Papers_arxiv_2607_21798_TensorSpectrum_cartesian_raise (n := n))
theorem inSpinBasis_totalSpinSquared (n : ℕ) :
    inSpinBasis n (totalSpinSquared n) =
      casimirOp (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) := by
  have hz : inSpinBasis n (collectiveSpin n 2) = spinHalfTensorSz n := Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext cartesian_z
  have hp := inSpinBasis_raise n
  have hm : inSpinBasis n (collectiveSpin n 0 - Complex.I • collectiveSpin n 1) =
      spinHalfTensorSm n := by
    apply Papers_arxiv_2607_21798_TensorSpectrum_inSpinBasis_ext
    simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] using
      (Papers_arxiv_2607_21798_TensorSpectrum_cartesian_lower (n := n))
  rw [Papers_arxiv_2607_21798_TensorSpectrum_cartesian_casimir, map_add, map_pow, map_smul, map_add, map_mul, map_mul, hz, hp, hm]
  exact (casimirOp_def _ _ _).symm
noncomputable def physicalSpinSector (n j : ℕ) : Submodule ℂ (QubitSpace n) :=
  Module.End.eigenspace (toEuclideanLin (totalSpinSquared n)) (casimirEigenvalue j)
theorem map_physicalSpinSector (n j : ℕ) :
    (physicalSpinSector n j).map (spinBasis n).toLinearEquiv.toLinearMap =
      casimirSector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) j := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have he := Module.End.mem_eigenspace_iff.mp hv
    apply mem_casimirSector_iff.mpr
    change casimirOp _ _ _ (spinBasis n v) = _ • spinBasis n v
    rw [← inSpinBasis_totalSpinSquared, inSpinBasis_apply, he, map_smul]
  · intro hw
    obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
    refine ⟨v, ?_, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    apply (spinBasis n).injective
    rw [map_smul, ← inSpinBasis_apply, inSpinBasis_totalSpinSquared]
    exact mem_casimirSector_iff.mp hw
theorem finrank_physicalSpinSector (n j : ℕ) :
    Module.finrank ℂ (physicalSpinSector n j) =
      (j + 1) * (if j ≤ n ∧ Even (n - j) then TauCeti.SU2.ballotMultiplicity n ((n - j) / 2)
        else 0) := by
  rw [((spinBasis n).toLinearEquiv.ofSubmodules _ _ (map_physicalSpinSector n j)).finrank_eq,
    (spinHalfTensorStarRep n).finrank_casimirSector_eq, finrank_sector_top_spinHalfTensor]
theorem finrank_physicalSpinSector_admissible (k j : ℕ) :
    Module.finrank ℂ (physicalSpinSector (2 * k + j) j) = spinSectorDimension k j := by
  have hj : j ≤ 2 * k + j := by omega
  have hpar : Even (2 * k + j - j) := ⟨k, by omega⟩
  have hballot := (ballotMultiplicity_tensor_spin (2 * k + j) j hj hpar).2
  rw [finrank_physicalSpinSector, if_pos ⟨hj, hpar⟩, hballot, spinSectorDimension_def]
  rw [spinMultiplicity_eq_binomialDifference]
  cases k <;> simp
theorem iSup_physicalSpinSector (n : ℕ) : ⨆ j, physicalSpinSector n j = ⊤ := by
  apply (Submodule.map_injective_of_injective (spinBasis n).injective)
  rw [Submodule.map_iSup, Submodule.map_top, LinearMap.range_eq_top.mpr (spinBasis n).surjective]
  simp_rw [map_physicalSpinSector]
  apply top_unique
  rw [← (spinHalfTensorStarRep n).iSup_sector_eq_top]
  refine iSup_le fun p ↦ le_iSup_of_le p.1 ?_
  intro v hv
  exact mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation Sl2StarRep
def doubledSpins (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter fun j ↦ Even (n - j)
theorem mem_doubledSpins {n j : ℕ} : j ∈ doubledSpins n ↔ j ≤ n ∧ Even (n - j) := by
  simp [doubledSpins]
noncomputable def spinProjector (n j : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  PaperLib.Matrix.eigenspaceProj (totalSpinSquared n) ((j / 2 : ℝ) * (j / 2 + 1))
theorem spinProjector_isStarProjection (n j : ℕ) : IsStarProjection (spinProjector n j) :=
  PaperLib.Matrix.isStarProjection_eigenspaceProj _ _
theorem spinProjector_toEuclideanLin (n j : ℕ) :
    toEuclideanLin (spinProjector n j) = (physicalSpinSector n j).starProjection := by
  rw [spinProjector, PaperLib.Matrix.IsHermitian.toEuclideanLin_eigenspaceProj
    (totalSpinSquared_isHermitian n)]
  simp [physicalSpinSector, casimirEigenvalue_def]
theorem spinProjector_on_spinSector {n j k : ℕ} {v : QubitSpace n}
    (hv : v ∈ physicalSpinSector n k) :
    toEuclideanLin (spinProjector n j) v = if j = k then v else 0 := by
  rw [spinProjector_toEuclideanLin]
  by_cases hj : j = k
  · subst k
    simpa using (Submodule.starProjection_eq_self_iff.mpr hv)
  · rw [if_neg hj]
    apply (physicalSpinSector n j).starProjection_apply_eq_zero_iff.mpr
    intro w hw
    have h := Matrix.isSymmetric_toEuclideanLin_iff.mpr (totalSpinSquared_isHermitian n)
    exact h.orthogonalFamily_eigenspaces (casimirEigenvalue_inj.ne hj) ⟨w, hw⟩ ⟨v, hv⟩
private theorem ext_spinSectors {n : ℕ} {A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : ∀ j (v : QubitSpace n), v ∈ physicalSpinSector n j →
      toEuclideanLin A v = toEuclideanLin B v) : A = B := by
  apply Matrix.toEuclideanLin.injective
  have hker : ⊤ ≤ LinearMap.ker (toEuclideanLin A - toEuclideanLin B) := by
    rw [← iSup_physicalSpinSector n]
    exact iSup_le fun j v hv ↦ sub_eq_zero.mpr (h j v hv)
  apply LinearMap.ext
  intro v
  exact sub_eq_zero.mp (hker (Submodule.mem_top (x := v)))
private theorem zero_in_missing_sector {n k : ℕ} (hk : k ∉ doubledSpins n)
    {v : QubitSpace n} (hv : v ∈ physicalSpinSector n k) : v = 0 := by
  have hdim : Module.finrank ℂ (physicalSpinSector n k) = 0 := by
    rw [finrank_physicalSpinSector, if_neg (fun h ↦ hk (mem_doubledSpins.mpr h)), mul_zero]
  simpa [Submodule.finrank_eq_zero.mp hdim] using hv
theorem sum_spinProjectors (n : ℕ) : ∑ j ∈ doubledSpins n, spinProjector n j = 1 := by
  apply ext_spinSectors
  intro k v hv
  rw [map_sum, LinearMap.sum_apply, Matrix.toLpLin_one, LinearMap.id_apply]
  simp_rw [spinProjector_on_spinSector hv]
  by_cases hk : k ∈ doubledSpins n
  · simp [hk]
  · simp [zero_in_missing_sector hk hv]
theorem workingHamiltonian_on_spinSector (n : ℕ+) (j : ℕ) {v : QubitSpace n}
    (hv : v ∈ physicalSpinSector n j) :
    toEuclideanLin (workingHamiltonian n) v = (workingEnergy n (j / 2) : ℂ) • v := by
  have he := Module.End.mem_eigenspace_iff.mp hv
  rw [workingHamiltonian_def, map_smul, LinearMap.smul_apply, he, smul_smul, workingEnergy_def,
    casimirEigenvalue_def]
  push_cast
  congr 1
  ring
theorem workingHamiltonian_cfc_resolution (n : ℕ+) (f : ℝ → ℝ) :
    cfc f (workingHamiltonian n) =
      ∑ j ∈ doubledSpins n, (f (workingEnergy n (j / 2)) : ℂ) • spinProjector n j := by
  apply ext_spinSectors
  intro k v hv
  rw [Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul
    (hamiltonians_isHermitian n).2 f (μ := workingEnergy n (k / 2))
    (workingHamiltonian_on_spinSector n k hv), map_sum, LinearMap.sum_apply]
  simp_rw [map_smul, LinearMap.smul_apply, spinProjector_on_spinSector hv]
  by_cases hk : k ∈ doubledSpins n
  · simp [smul_ite, hk]
  · simp [zero_in_missing_sector hk hv]
theorem trace_spinProjector (n j : ℕ) :
    (spinProjector n j).trace = (Module.finrank ℂ (physicalSpinSector n j) : ℂ) := by
  have h : LinearMap.IsProj (physicalSpinSector n j)
      (toEuclideanLin (spinProjector n j)) := by
    rw [spinProjector_toEuclideanLin]
    exact ⟨(physicalSpinSector n j).starProjection_apply_mem,
      fun _ hv ↦ Submodule.starProjection_eq_self_iff.mpr hv⟩
  rw [← h.trace, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
theorem spinProjector_mul_casimir (n j : ℕ) :
    spinProjector n j * totalSpinSquared n =
      (((j / 2 : ℝ) * (j / 2 + 1) : ℝ) : ℂ) • spinProjector n j :=
  PaperLib.Matrix.IsHermitian.eigenspaceProj_mul (totalSpinSquared_isHermitian n) _
theorem spinProjector_mul (n j k : ℕ) :
    spinProjector n j * spinProjector n k = if j = k then spinProjector n j else 0 := by
  by_cases h : j = k
  · subst k
    rw [if_pos rfl]
    exact PaperLib.Matrix.eigenspaceProj_mul_self _ _
  · rw [if_neg h]
    apply PaperLib.Matrix.spectral_projectors_orthogonal
    intro he
    apply h
    apply Sl2StarRep.casimirEigenvalue_inj
    simpa [Sl2StarRep.casimirEigenvalue_def] using congrArg Complex.ofReal he
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
abbrev SpinLevel (n : ℕ+) := Fin ((n : ℕ) / 2 + 1)
def twiceSectorSpin (n : ℕ+) (k : SpinLevel n) : ℕ := (n : ℕ) - 2 * (k : ℕ)
theorem twiceSectorSpin_add (n : ℕ+) (k : SpinLevel n) :
    2 * (k : ℕ) + twiceSectorSpin n k = (n : ℕ) := by
  have := k.isLt
  unfold twiceSectorSpin
  omega
noncomputable def spinAcceptance (β ω : ℝ) := min 1 (Real.exp (-β * ω))
noncomputable def spinUpProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) + 3) / (j + 1) * k / 2
noncomputable def spinDownProposal (k j : ℕ) : ℝ :=
  ((j : ℝ) - 1) / (j + 1) * (k + j + 1) / 2
noncomputable def spinGibbsWeight (n : ℕ+) (β : ℝ) (k : SpinLevel n) : ℝ :=
  spinSectorDimension k (twiceSectorSpin n k) *
    Real.exp (-β * workingEnergy n ((twiceSectorSpin n k : ℝ) / 2))
noncomputable def spinJumpRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  let j := twiceSectorSpin n u
  let proposal := if u.val = v.val + 1 then spinUpProposal u j
    else if v.val = u.val + 1 then spinDownProposal u j else 0
  proposal * spinAcceptance β
    (workingEnergy n ((twiceSectorSpin n v : ℝ) / 2) - workingEnergy n ((j : ℝ) / 2))
noncomputable def spinRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  spinJumpRate n β v u - if v = u then ∑ w, spinJumpRate n β w u else 0
theorem spinRate_column_sum (n : ℕ+) (β : ℝ) (u : SpinLevel n) :
    ∑ v, spinRate n β v u = 0 := by
  simp [spinRate, Finset.sum_sub_distrib]
theorem spinProposal_balance (k j : ℕ) :
    (spinSectorDimension (k + 1) j : ℝ) * spinUpProposal (k + 1) j =
      (spinSectorDimension k (j + 2) : ℝ) * spinDownProposal k (j + 2) := by
  let n := 2 * (k + 1) + j
  have hn : 2 * k + (j + 2) = n := by dsimp [n]; omega
  have hk : n - k = k + j + 2 := by dsimp [n]; omega
  have h := Nat.choose_succ_right_eq n k
  rw [hk] at h
  have hr : (n.choose (k + 1) : ℝ) * (k + 1) = (n.choose k : ℝ) * (k + j + 2) := by
    exact_mod_cast h
  rw [spinSectorDimension_eq, spinSectorDimension_eq, hn]
  change _ * (n.choose (k + 1) : ℝ) * _ = _
  simp only [spinUpProposal, spinDownProposal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hc : (0 : ℝ) < k + j + 2 := by positivity
  calc
    _ = ((j : ℝ) + 1) * (j + 3) / 2 * ((n.choose (k + 1) : ℝ) * (k + 1) / (k + j + 2)) := by
      field_simp
      ring
    _ = _ := by
      rw [hr]
      field_simp
      ring
private theorem boltzmann_acceptance (β a b : ℝ) :
    Real.exp (-β * a) * spinAcceptance β (b - a) =
      Real.exp (-β * b) * spinAcceptance β (a - b) := by
  simp only [spinAcceptance, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]
  rw [show -β * a + -β * (b - a) = -β * b by ring,
    show -β * b + -β * (a - b) = -β * a by ring, min_comm]
private theorem spinJumpRate_balance_up (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (hu : u.val = v.val + 1) :
    spinGibbsWeight n β u * spinJumpRate n β v u =
      spinGibbsWeight n β v * spinJumpRate n β u v := by
  have hv : v.val ≠ u.val + 1 := by omega
  have hju := twiceSectorSpin_add n u
  have hjv := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
  let a := workingEnergy n ((twiceSectorSpin n u : ℝ) / 2)
  let b := workingEnergy n ((twiceSectorSpin n v : ℝ) / 2)
  simp only [spinGibbsWeight, spinJumpRate, if_pos hu, if_neg hv]
  have hp : (spinSectorDimension u (twiceSectorSpin n u) : ℝ) *
      spinUpProposal u (twiceSectorSpin n u) =
      (spinSectorDimension v (twiceSectorSpin n v) : ℝ) *
        spinDownProposal v (twiceSectorSpin n v) :=
    by rw [hj, hu]; exact spinProposal_balance _ _
  change _ * Real.exp (-β * a) * (_ * spinAcceptance β (b - a)) =
    _ * Real.exp (-β * b) * (_ * spinAcceptance β (a - b))
  simpa only [mul_mul_mul_comm] using congrArg₂ (· * ·) hp (boltzmann_acceptance β a b)
theorem spinRate_detailed_balance (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinGibbsWeight n β u * spinRate n β v u = spinGibbsWeight n β v * spinRate n β u v := by
  by_cases heq : v = u
  · subst v; rfl
  simp only [spinRate, if_neg heq, if_neg (Ne.symm heq), sub_zero]
  by_cases hup : u.val = v.val + 1
  · exact spinJumpRate_balance_up n β v u hup
  by_cases hdown : v.val = u.val + 1
  · exact (spinJumpRate_balance_up n β u v hdown).symm
  simp [spinJumpRate, hup, hdown]
theorem workingEnergy_spin_step (n : ℕ+) (j : ℕ) :
    workingEnergy n (((j : ℝ) + 2) / 2) - workingEnergy n (j / 2) = -(j + 2) / (n : ℕ) := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  rw [workingEnergy_def, workingEnergy_def]
  field_simp
  ring
theorem spinJumpRate_up (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hu : u.val = v.val + 1) :
    spinJumpRate n β v u = spinUpProposal u (twiceSectorSpin n u) *
      spinAcceptance β (-((twiceSectorSpin n u : ℝ) + 2) / (n : ℕ)) := by
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
  simp only [spinJumpRate, if_pos hu, hj, Nat.cast_add, Nat.cast_ofNat,
    workingEnergy_spin_step]
theorem spinJumpRate_down (n : ℕ+) (β : ℝ) (v u : SpinLevel n) (hv : v.val = u.val + 1) :
    spinJumpRate n β v u = spinDownProposal u (twiceSectorSpin n u) *
      spinAcceptance β ((twiceSectorSpin n u : ℝ) / (n : ℕ)) := by
  have hu : u.val ≠ v.val + 1 := by omega
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n u = twiceSectorSpin n v + 2 := by omega
  simp only [spinJumpRate, if_neg hu, if_pos hv, hj, Nat.cast_add, Nat.cast_ofNat]
  congr 2
  linear_combination -(workingEnergy_spin_step n (twiceSectorSpin n v))
theorem spinGibbsWeight_pos (n : ℕ+) (β : ℝ) (u : SpinLevel n) : 0 < spinGibbsWeight n β u :=
  mul_pos (Nat.cast_pos.mpr (spinSectorDimension_pos _ _)) (Real.exp_pos _)
noncomputable def spinProbability (n : ℕ+) (β : ℝ) (u : SpinLevel n) : ℝ :=
  spinGibbsWeight n β u / ∑ w, spinGibbsWeight n β w
theorem spinProbability_sum (n : ℕ+) (β : ℝ) : ∑ u, spinProbability n β u = 1 := by
  have hz : 0 < ∑ u, spinGibbsWeight n β u :=
    Finset.sum_pos (fun i _ ↦ spinGibbsWeight_pos n β i) Finset.univ_nonempty
  simp only [spinProbability, div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hz.ne']
theorem spinJumpRate_nonneg (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : 0 ≤ spinJumpRate n β v u := by
  have hacc (ω : ℝ) : 0 ≤ spinAcceptance β ω := le_min zero_le_one (Real.exp_pos _).le
  apply mul_nonneg _ (hacc _)
  split_ifs with hup hdown
  · unfold spinUpProposal
    positivity
  · have hju := twiceSectorSpin_add n u
    have hjv := twiceSectorSpin_add n v
    have hj : 1 ≤ twiceSectorSpin n u := by omega
    have hj' : (1 : ℝ) ≤ twiceSectorSpin n u := by exact_mod_cast hj
    unfold spinDownProposal
    have := sub_nonneg.mpr hj'
    positivity
  · exact le_rfl
theorem spinRate_down_lower (n : ℕ+) {β : ℝ} (hβ : 0 ≤ β) (v u : SpinLevel n)
    (hv : v.val = u.val + 1) :
    (n : ℕ) * Real.exp (-β) / 12 ≤ spinRate n β v u := by
  have hne : v ≠ u := by intro he; subst v; omega
  rw [spinRate, if_neg hne, sub_zero, spinJumpRate_down n β v u hv]
  let j := twiceSectorSpin n u
  have h₁ := twiceSectorSpin_add n u
  have h₂ := twiceSectorSpin_add n v
  have hjNat : 2 ≤ j := by dsimp [j]; omega
  have hj : (2 : ℝ) ≤ j := by exact_mod_cast hjNat
  have hnr : 2 * (u.val : ℝ) + j = (n : ℕ) := by exact_mod_cast h₁
  have hnp : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hq : (j : ℝ) / (n : ℕ) ≤ 1 :=
    (div_le_one hnp).mpr (by linarith [show (0 : ℝ) ≤ u.val by positivity])
  have hacc : Real.exp (-β) ≤ spinAcceptance β (j / (n : ℕ)) := by
    apply le_min (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_le_exp.mpr _)
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr hq)]
  have hfrac : (1/3 : ℝ) ≤ ((j : ℝ) - 1) / (j + 1) := by
    rw [le_div_iff₀ (show (0 : ℝ) < j + 1 by positivity)]
    linarith
  have hprop : (n : ℕ) / 12 ≤ spinDownProposal u j := by
    unfold spinDownProposal
    calc
      ((n : ℕ) : ℝ) / 12 ≤ (1 / 3) * (u.val + (j : ℝ) + 1) / 2 := by linarith
      _ ≤ _ := by gcongr
  calc
    _ = (((n : ℕ) : ℝ) / 12) * Real.exp (-β) := by ring
    _ ≤ _ := mul_le_mul hprop hacc (Real.exp_pos _).le
      (le_trans (by positivity : (0 : ℝ) ≤ (n : ℕ) / 12) hprop)
theorem spinJumpRate_eq_zero_of_nonadjacent (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (h₁ : u.val ≠ v.val + 1) (h₂ : v.val ≠ u.val + 1) :
    spinJumpRate n β v u = 0 := by simp [spinJumpRate, h₁, h₂]
theorem spinJumpRate_le_size (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    spinJumpRate n β v u ≤ (n : ℝ) := by
  let j := twiceSectorSpin n u
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hcount : (2 : ℝ) * u.val + j = n := by exact_mod_cast twiceSectorSpin_add n u
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hk : (0 : ℝ) ≤ u.val := by positivity
  have hacc (ω : ℝ) : spinAcceptance β ω ≤ 1 := min_le_left ..
  by_cases h₁ : u.val = v.val + 1
  · rw [spinJumpRate_up n β v u h₁]
    have hprop : spinUpProposal u j ≤ n := by
      have hq : ((j : ℝ) + 3) / (j + 1) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      unfold spinUpProposal
      linarith only [mul_le_mul_of_nonneg_right hq hk, hcount, hj, hk]
    exact (mul_le_of_le_one_right (by unfold spinUpProposal; positivity) (hacc _)).trans hprop
  by_cases h₂ : v.val = u.val + 1
  · rw [spinJumpRate_down n β v u h₂]
    have hju := twiceSectorSpin_add n u
    have hjv := twiceSectorSpin_add n v
    have hjp : 1 ≤ j := by dsimp [j]; omega
    have hpos : (0 : ℝ) ≤ j - 1 := sub_nonneg.mpr (by exact_mod_cast hjp)
    have hprop : spinDownProposal u j ≤ n := by
      have hq : ((j : ℝ) - 1) / (j + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      unfold spinDownProposal
      linarith only [mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ u.val + j + 1),
        hcount, hk, hn]
    exact (mul_le_of_le_one_right (by unfold spinDownProposal; positivity) (hacc _)).trans hprop
  rw [spinJumpRate_eq_zero_of_nonadjacent n β v u h₁ h₂]
  positivity
noncomputable def printedSpinRate (n : ℕ+) (β : ℝ) (v u : SpinLevel n) : ℝ :=
  spinJumpRate n β u v - if v = u then ∑ w, spinJumpRate n β u w else 0
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
noncomputable def spinCasimirMoment (n : ℕ+) (β : ℝ) : ℝ :=
  ∑ u : SpinLevel n, spinProbability n β u *
    ((twiceSectorSpin n u : ℝ) / 2 * ((twiceSectorSpin n u : ℝ) / 2 + 1))
private def raiseBy (n : ℕ+) (u : SpinLevel n) (d : ℕ) : SpinLevel n :=
  ⟨u.val - d, (Nat.sub_le _ _).trans_lt u.isLt⟩
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
theorem sum_doubledSpins_eq_sum_levels {M : Type*} [AddCommMonoid M] (n : ℕ+) (f : ℕ → M) :
    ∑ j ∈ doubledSpins n, f j = ∑ u : SpinLevel n, f (twiceSectorSpin n u) := by
  symm
  apply Finset.sum_bij (fun u _ ↦ twiceSectorSpin n u)
  · intro u _
    have hu := twiceSectorSpin_add n u
    exact mem_doubledSpins.mpr ⟨by omega, ⟨u.val, by omega⟩⟩
  · intro a _ b _ hab
    have ha := twiceSectorSpin_add n a
    have hb := twiceSectorSpin_add n b
    apply Fin.ext
    omega
  · intro j hj
    obtain ⟨hj, k, hk⟩ := mem_doubledSpins.mp hj
    let u : SpinLevel n := ⟨k, by omega⟩
    refine ⟨u, Finset.mem_univ _, ?_⟩
    have hu := twiceSectorSpin_add n u
    change 2 * k + twiceSectorSpin n u = _ at hu
    omega
  · intro _ _
    rfl
theorem trace_spinProjector_level (n : ℕ+) (u : SpinLevel n) :
    (spinProjector n (twiceSectorSpin n u)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ) := by
  rw [trace_spinProjector]
  congr 1
  exact (congrArg (fun m ↦ Module.finrank ℂ (physicalSpinSector m (twiceSectorSpin n u)))
    (twiceSectorSpin_add n u).symm).trans (finrank_physicalSpinSector_admissible _ _)
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
noncomputable def magnetizationVariance (n : ℕ+) (β : ℝ) : ℝ :=
  let H := workingHamiltonian n
  let Z := collectiveSpin n 2
  let centered := Z - (thermalDensity H β * Z).trace • 1
  (gibbsKMS H β centered centered).re
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
noncomputable def spinAdjoint {d : Type*} [Fintype d] (A : Matrix d d ℂ) :
    Module.End ℂ (Matrix d d ℂ) :=
  LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A
@[simp] theorem spinAdjoint_apply {d : Type*} [Fintype d] (A X : Matrix d d ℂ) :
    spinAdjoint A X = A * X - X * A := rfl
noncomputable def observableCasimir (n : ℕ) :
    Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  ∑ a, (spinAdjoint (collectiveSpin n a)) ^ 2
noncomputable def rotationalRankSpace (n l : ℕ) :
    Submodule ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Module.End.eigenspace (observableCasimir n) ((l : ℂ) * (l + 1))
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix ComplexConjugate
open scoped InnerProductSpace
private theorem rayleigh_of_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} {r : ℝ} {x : E} (hx : x ≠ 0) (he : T x = (r : ℂ) • x) :
    (inner ℂ (T x) x).re / ‖x‖ ^ 2 = r := by
  rw [he, inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, show (inner ℂ x x).re = ‖x‖ ^ 2
    from inner_self_eq_norm_sq (𝕜 := ℂ) x]
  simp [hx]
private theorem rayleigh_on_complement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric)
    (hp : ∀ x, 0 ≤ (inner ℂ (T x) x).re) {x : E} (hx : x ≠ 0)
    (hxK : x ∈ (LinearMap.ker T)ᗮ) :
    ∃ g : ℝ, IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue T (r : ℂ)} g ∧
      IsLeast {r : ℝ | ∃ y : E, y ≠ 0 ∧ y ∈ (LinearMap.ker T)ᗮ ∧
        r = (inner ℂ (T y) y).re / ‖y‖ ^ 2} g := by
  let K := (LinearMap.ker T)ᗮ
  have hinv : ∀ ⦃y : E⦄, y ∈ K → T y ∈ K := by
    intro y _ v hv
    rw [← hT, LinearMap.mem_ker.mp hv, inner_zero_left]
  let S := T.restrict hinv
  have hs : S.IsSymmetric := hT.restrict_invariant hinv
  let : Nontrivial K := ⟨⟨⟨x, hxK⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let q := fun y : {y : K // y ≠ 0} ↦ (inner ℂ (S y) y).re / ‖(y : K)‖ ^ 2
  have : Nonempty {y : K // y ≠ 0} := ⟨⟨⟨x, hxK⟩, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let g := ⨅ y, q y
  have hq : ∀ y, 0 ≤ q y := fun y ↦ div_nonneg (hp (y : K)) (sq_nonneg _)
  have hle (y : K) (hy : y ≠ 0) : g ≤ (inner ℂ (S y) y).re / ‖y‖ ^ 2 :=
    ciInf_le (f := q) ⟨(0 : ℝ), by rintro _ ⟨z, rfl⟩; exact hq z⟩ ⟨y, hy⟩
  have hEig : Module.End.HasEigenvalue S (g : ℂ) := hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨v, hv, hv₀⟩ := hEig.exists_hasEigenvector
  have hev : S v = (g : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
  have hev' : T v = (g : ℂ) • (v : E) := congrArg Subtype.val hev
  have hvne : (v : E) ≠ 0 := fun h ↦ hv₀ (Subtype.ext h)
  have hg₀ : g ≠ 0 := by
    intro heq
    have hvK : (v : E) ∈ LinearMap.ker T := by simpa [heq, LinearMap.mem_ker] using hev'
    exact hvne (inner_self_eq_zero.mp (v.property v hvK))
  have hpos : 0 < g := lt_of_le_of_ne (le_ciInf hq) hg₀.symm
  have hval : Module.End.HasEigenvalue T (g : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hev', hvne⟩
  refine ⟨g, ⟨⟨hpos, hval⟩, ?_⟩, ⟨⟨v, hvne, v.property,
    (rayleigh_of_eigen hvne hev').symm⟩, ?_⟩⟩
  · rintro r ⟨hr, he⟩
    obtain ⟨y, hy, hy₀⟩ := he.exists_hasEigenvector
    have hyK : y ∈ K := by
      intro z hz
      apply hT.orthogonalFamily_eigenspaces (show (0 : ℂ) ≠ r from
        Ne.symm (Complex.ofReal_ne_zero.mpr hr.ne')) ⟨z, ?_⟩ ⟨y, hy⟩
      simpa only [Module.End.eigenspace_zero] using hz
    calc g ≤ (inner ℂ (T y) y).re / ‖y‖ ^ 2 :=
            hle ⟨y, hyK⟩ (fun h ↦ hy₀ (congrArg Subtype.val h))
         _ = r := rayleigh_of_eigen hy₀ (Module.End.mem_eigenspace_iff.mp hy)
  · rintro _ ⟨y, hy, hyK, rfl⟩
    exact hle ⟨y, hyK⟩ (fun h ↦ hy (congrArg Subtype.val h))
@[expose, instance_reducible] noncomputable def kmsCore {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    InnerProductSpace.Core ℂ (Matrix d d ℂ) where
  inner := gibbsKMS H β
  conj_inner_symm x y := gibbsKMS_conj H β y x
  re_inner_nonneg := gibbsKMS_self_nonneg hH β
  add_left x y z := by
    simp [gibbsKMS, Matrix.mul_add, Matrix.add_mul, add_div]
  smul_left x y r := by
    simp [gibbsKMS, mul_div_assoc]
  definite x h := (gibbsKMS_self_eq_zero_iff hH β x).mp h
theorem exists_isDaviesGap_kms_rayleigh {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ)
    (L : Module.End ℂ (Matrix d d ℂ))
    (hs : ∀ X Y, gibbsKMS H β ((-L) X) Y = gibbsKMS H β X ((-L) Y))
    (hp : ∀ X, 0 ≤ (gibbsKMS H β X ((-L) X)).re)
    {X : Matrix d d ℂ} (hx : X ≠ 0)
    (horth : ∀ Y, L Y = 0 → gibbsKMS H β Y X = 0) :
    ∃ g, IsDaviesGap L g ∧ IsLeast {r : ℝ | ∃ Y : Matrix d d ℂ, Y ≠ 0 ∧
      (∀ A, L A = 0 → gibbsKMS H β A Y = 0) ∧
      r = (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re} g := by
  let C : InnerProductSpace.Core ℂ (Matrix d d ℂ) := kmsCore hH β
  let : NormedAddCommGroup (Matrix d d ℂ) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Matrix d d ℂ) := InnerProductSpace.ofCore (inferInstance :
    PreInnerProductSpace.Core ℂ (Matrix d d ℂ))
  have hs' : (-L).IsSymmetric := hs
  have hp' : ∀ Y, 0 ≤ (inner ℂ ((-L) Y) Y).re :=
    fun Y ↦ by change 0 ≤ (gibbsKMS H β ((-L) Y) Y).re; rw [hs]; exact hp _
  have hmem (Y : Matrix d d ℂ) : Y ∈ (LinearMap.ker (-L))ᗮ ↔
      ∀ A, L A = 0 → gibbsKMS H β A Y = 0 := by
    simp only [Submodule.mem_orthogonal, LinearMap.mem_ker, LinearMap.neg_apply, neg_eq_zero]
    rfl
  obtain ⟨g, hg, hmin⟩ := rayleigh_on_complement hs' hp' hx ((hmem X).mpr horth)
  refine ⟨g, (isDaviesGap_iff L g).mpr hg, ?_⟩
  have hquot (Y : Matrix d d ℂ) : (inner ℂ ((-L) Y) Y).re / ‖Y‖ ^ 2 =
      (gibbsKMS H β Y ((-L) Y)).re / (gibbsKMS H β Y Y).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (gibbsKMS H β ((-L) Y) Y).re / _ = _
    rw [hs]
    rfl
  simpa only [hmem, hquot] using hmin
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep QuantumInformation
open scoped InnerProductSpace ComplexConjugate ComplexOrder
private theorem Papers_arxiv_2607_21798_AdjointSpin_adjoint_commutator {d : Type*} [Fintype d]
    (A B : Matrix d d ℂ) :
    spinAdjoint A ∘ₗ spinAdjoint B - spinAdjoint B ∘ₗ spinAdjoint A =
      spinAdjoint (A * B - B * A) := by
  ext1 X
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, spinAdjoint_apply]
  noncomm_ring
private theorem Papers_arxiv_2607_21798_AdjointSpin_adjoint_smul {d : Type*} [Fintype d] (c : ℂ) (A : Matrix d d ℂ) :
    spinAdjoint (c • A) = c • spinAdjoint A := by
  ext1 X
  simp only [LinearMap.smul_apply, spinAdjoint_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
private theorem Papers_arxiv_2607_21798_AdjointSpin_cartesian_starRep (X Y Z : Module.End ℂ E)
    (hx : X.IsSymmetric) (hy : Y.IsSymmetric) (hz : Z.IsSymmetric)
    (hxy : X ∘ₗ Y - Y ∘ₗ X = Complex.I • Z)
    (hyz : Y ∘ₗ Z - Z ∘ₗ Y = Complex.I • X)
    (hzx : Z ∘ₗ X - X ∘ₗ Z = Complex.I • Y) :
    IsSl2StarRep Z (X + Complex.I • Y) (X - Complex.I • Y) where
  sz_isSymmetric := hz
  sp_adjoint_sm u v := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, inner_add_left,
      inner_smul_left, inner_sub_right, inner_smul_right, Complex.conj_I, hx u v, hy u v]
    ring
  comm_sp_sm := by
    calc
      _ = (-2 * Complex.I) • (X ∘ₗ Y - Y ∘ₗ X) := by
        simp only [LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_sub,
          LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hxy, smul_smul]; simp [mul_assoc]
  comm_sz_sp := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) - Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module
  comm_sz_sm := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) + Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module
private theorem Papers_arxiv_2607_21798_AdjointSpin_cartesian_casimir (X Y Z : Module.End ℂ E) :
    casimirOp Z (X + Complex.I • Y) (X - Complex.I • Y) = X ^ 2 + Y ^ 2 + Z ^ 2 := by
  rw [casimirOp_def]
  simp only [sq, Module.End.mul_eq_comp, LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add,
    LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
  match_scalars <;> ring_nf
  simp
end
def downCount {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ b i = true).card
private theorem site_z_diagonal {n : ℕ} (i : Fin n) :
    siteSpin 2 i = diagonal (fun b ↦ (1 / 2 : ℂ) * (bitSpin (b i) : ℂ)) := by
  apply Matrix.toEuclideanLin.injective
  ext1 v
  ext b
  rw [siteSpin, map_smul, LinearMap.smul_apply, sitePauli_z, toEuclideanLin_pauliSiteZ]
  change (1 / 2 : ℂ) * ((pauliZOp i v).ofLp b) = (_ *ᵥ v.ofLp) b
  rw [pauliZOp_apply, Matrix.mulVec_diagonal]
  ring
theorem magnetization_diagonal (n : ℕ) :
    collectiveSpin n 2 = diagonal (fun b ↦ (n : ℂ) / 2 - (downCount b : ℂ)) := by
  classical
  have hs (b : Fin n → Bool) (i : Fin n) :
      (1 / 2 : ℂ) * (bitSpin (b i) : ℂ) = 1 / 2 - (if b i = true then 1 else 0) := by
    cases b i <;> norm_num [bitSpin]
  ext b t
  by_cases he : b = t
  · subst t
    simp only [collectiveSpin, Matrix.sum_apply, site_z_diagonal, diagonal_apply_eq, hs,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_boole, downCount]
    ring
  · simp [collectiveSpin, Matrix.sum_apply, site_z_diagonal, he, diagonal_apply_ne]
namespace ObservableHilbert
noncomputable scoped instance instObservableNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) Matrix.PosDef.one
noncomputable scoped instance instObservableInnerProductSpace (n : ℕ) :
    InnerProductSpace ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixInnerProductSpace (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) Matrix.PosSemidef.one
end ObservableHilbert
open scoped ObservableHilbert
noncomputable abbrev adjointAxis (n : ℕ) (a : Fin 3) := spinAdjoint (collectiveSpin n a)
noncomputable def raisingSpin (n : ℕ) :=
  collectiveSpin n 0 + Complex.I • collectiveSpin n 1
theorem observableSl2StarRep (n : ℕ) :
    IsSl2StarRep (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) := by
  let J := fun a ↦ spinAdjoint (collectiveSpin n a)
  have sym (a) : (J a).IsSymmetric := by
    intro A B
    change (B * 1 * (spinAdjoint (collectiveSpin n a) A)ᴴ).trace =
      (spinAdjoint (collectiveSpin n a) B * 1 * Aᴴ).trace
    simp only [spinAdjoint_apply, mul_one, conjTranspose_sub, conjTranspose_mul,
      (collectiveSpin_isHermitian n a).eq, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
    rw [← Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  obtain ⟨hxy, hyz, hzx⟩ := collectiveSpin_commutators n
  exact Papers_arxiv_2607_21798_AdjointSpin_cartesian_starRep (J 0) (J 1) (J 2) (sym 0) (sym 1) (sym 2)
    (by dsimp only [J]; rw [Papers_arxiv_2607_21798_AdjointSpin_adjoint_commutator, hxy, Papers_arxiv_2607_21798_AdjointSpin_adjoint_smul])
    (by dsimp only [J]; rw [Papers_arxiv_2607_21798_AdjointSpin_adjoint_commutator, hyz, Papers_arxiv_2607_21798_AdjointSpin_adjoint_smul])
    (by dsimp only [J]; rw [Papers_arxiv_2607_21798_AdjointSpin_adjoint_commutator, hzx, Papers_arxiv_2607_21798_AdjointSpin_adjoint_smul])
theorem adjoint_ladder_casimir (n : ℕ) :
    casimirOp (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) = observableCasimir n := by
  rw [Papers_arxiv_2607_21798_AdjointSpin_cartesian_casimir, observableCasimir, Fin.sum_univ_three]
end Papers.arxiv_2607_21798
end
end
section
section
open scoped Kronecker
namespace Matrix
def kroneckerSum {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) : Matrix (m × n) (m × n) R :=
  A ⊗ₖ 1 + 1 ⊗ₖ B
section KroneckerSum
variable {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
theorem kroneckerSum_def (A : Matrix m m R) (B : Matrix n n R) :
    kroneckerSum A B = A ⊗ₖ 1 + 1 ⊗ₖ B := by rfl
end KroneckerSum
section KroneckerCommutation
theorem submatrix_prodComm_kronecker_of_commute {R m n p q : Type*} [Mul R]
    (A : Matrix m n R) (B : Matrix p q R) (hcomm : ∀ i j k l, Commute (A i j) (B k l)) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A := by
  ext ⟨ip, im⟩ ⟨jq, jn⟩; exact (hcomm im jn ip jq).eq
@[simp, grind =]
theorem submatrix_swap_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix Prod.swap Prod.swap = B ⊗ₖ A :=
  submatrix_prodComm_kronecker_of_commute A B fun _ _ _ _ ↦ Commute.all _ _
theorem submatrix_prodComm_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A :=
  submatrix_swap_kronecker A B
end KroneckerCommutation
end Matrix
namespace Matrix
section KroneckerSumCalculus
theorem commute_kronecker_one_one_kronecker {R m n : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    Commute (A ⊗ₖ (1 : Matrix n n R)) ((1 : Matrix m m R) ⊗ₖ B) := by
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
end KroneckerSumCalculus
end Matrix
end
end
section
section
open NormedSpace
open scoped ComplexOrder Matrix Matrix.Norms.Operator MatrixOrder
namespace Matrix
protected theorem linftyOpCompleteSpace {R p q : Type*} [NormedAddCommGroup R]
    [CompleteSpace R] [Fintype p] [Fintype q] :
    @CompleteSpace (Matrix p q R)
      (Matrix.linftyOpNormedAddCommGroup (m := p) (n := q) (α := R)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (p → q → R))
namespace Norms.Operator
attribute [scoped instance] Matrix.linftyOpCompleteSpace
end Norms.Operator
section EntrySeries
variable {R : Type*} [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]
theorem exp_series_hasSum_exp_apply {l : Type*} [Fintype l] [DecidableEq l]
    (M : Matrix l l R) (i j : l) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (M^k) i j) (exp M i j) := by
  let e := Matrix.entryLinearMap ℚ R i j
  have he : Continuous e := continuous_id.matrix_elem i j
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) M).map e.toAddMonoidHom he
  refine h.congr (fun k ↦ ?_)
  simp [e]
theorem exp_apply_eq_of_forall_pow_apply_eq {p q : Type*}
    [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
    (M : Matrix p p R) (N : Matrix q q R) (i j : p) (u v : q)
    (hp : ∀ k : ℕ, (M ^ k) i j = (N ^ k) u v) : exp M i j = exp N u v := by
  have h := exp_series_hasSum_exp_apply M i j
  simp only [hp] at h
  exact h.unique (exp_series_hasSum_exp_apply N u v)
end EntrySeries
variable {n : Type*} [Fintype n] [DecidableEq n] {𝕂 : Type*} [RCLike 𝕂]
end Matrix
end
end
section
section
noncomputable section
open NormedSpace
open scoped ComplexOrder Kronecker MatrixOrder
namespace Matrix
section SiteSplit
variable {ι : Type*} {α : ι → Type*} [DecidableEq ι]
def piSplitRight (i : ι) (α : ι → Type*) :
    (∀ j, α j) ≃ (∀ j : {j : ι // j ≠ i}, α j) × α i :=
  (Equiv.piSplitAt i α).trans (Equiv.prodComm _ _)
theorem piSplitRight_def (i : ι) (α : ι → Type*) :
    piSplitRight i α = (Equiv.piSplitAt i α).trans (Equiv.prodComm _ _) := by rfl
@[simp, grind =] theorem piSplitRight_apply_fst (i : ι) (σ : ∀ j, α j) :
    (piSplitRight i α σ).1 = fun j : {j : ι // j ≠ i} ↦ σ j.1 := by rfl
@[simp, grind =] theorem piSplitRight_apply_snd (i : ι) (σ : ∀ j, α j) :
    (piSplitRight i α σ).2 = σ i := by rfl
@[simp, grind =] theorem piSplitRight_symm_apply_self (i : ι)
    (τ : ∀ j : {j : ι // j ≠ i}, α j) (a : α i) :
    (piSplitRight i α).symm (τ, a) i = a := by simp [piSplitRight_def]
@[simp, grind =] theorem piSplitRight_symm_apply_ne {i j : ι} (hj : j ≠ i)
    (τ : ∀ k : {k : ι // k ≠ i}, α k) (a : α i) :
    (piSplitRight i α).symm (τ, a) j = τ ⟨j, hj⟩ := by simp [piSplitRight_def, hj]
def sitePerm {R : Type*} (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) R) :
    Matrix ((∀ j : {j : ι // j ≠ i}, α j) × α i)
      ((∀ j : {j : ι // j ≠ i}, α j) × α i) R :=
  X.submatrix (piSplitRight i α).symm (piSplitRight i α).symm
@[simp, grind =] theorem sitePerm_apply {R : Type*} (i : ι)
    (X : Matrix (∀ j, α j) (∀ j, α j) R) (p q : (∀ j : {j : ι // j ≠ i}, α j) × α i) :
    sitePerm i X p q = X ((piSplitRight i α).symm p) ((piSplitRight i α).symm q) := by rfl
private lemma sitePerm_injective {R : Type*} (i : ι) :
    Function.Injective (sitePerm (R := R) (α := α) i) := by
  intro X Y h
  ext x y
  simpa only [sitePerm_apply, Equiv.symm_apply_apply] using
    congrFun (congrFun h (piSplitRight i α x)) (piSplitRight i α y)
theorem sitePerm_mul {R : Type*} [NonUnitalNonAssocSemiring R] [Fintype ι] [∀ j, Fintype (α j)]
    (i : ι) (X Y : Matrix (∀ j, α j) (∀ j, α j) R) :
    sitePerm i (X * Y) = sitePerm i X * sitePerm i Y := by
  ext p q; simp only [sitePerm_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (piSplitRight i α).symm _).symm
end SiteSplit
section SiteSplitAnalysis
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [RCLike 𝕜]
private lemma exp_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (e : n ≃ m) (X : Matrix m m 𝕜) :
    exp (X.submatrix e e) = (exp X).submatrix e e := by
  ext p q
  refine exp_apply_eq_of_forall_pow_apply_eq (X.submatrix e e) X p q (e p) (e q) fun k ↦ ?_
  have hpow : (X.submatrix e e) ^ k = (X ^ k).submatrix e e := by
    induction k with
    | zero => ext a b; simp [submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]; ext a b; simp only [submatrix_apply, Matrix.mul_apply]
      exact Equiv.sum_comp e fun j ↦ (X ^ k) (e a) j * X j (e b)
  rw [hpow, submatrix_apply]
private lemma exp_kronecker_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m 𝕜) :
    exp (A ⊗ₖ (1 : Matrix n n 𝕜)) = exp A ⊗ₖ (1 : Matrix n n 𝕜) := by
  have hpow (k : ℕ) :
      (A ⊗ₖ (1 : Matrix n n 𝕜)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix n n 𝕜) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, ← mul_kronecker_mul, Matrix.mul_one]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hsum := exp_series_hasSum_exp_apply
    (A ⊗ₖ (1 : Matrix n n 𝕜)) (i₁, i₂) (j₁, j₂)
  simp_rw [hpow, kronecker_apply, Matrix.one_apply] at hsum ⊢
  by_cases hij : i₂ = j₂ <;>
    simp only [hij, ↓reduceIte, mul_one, mul_zero, smul_zero] at hsum ⊢
  · exact hsum.unique (exp_series_hasSum_exp_apply A i₁ j₁)
  · exact hsum.unique hasSum_zero
private lemma exp_one_kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (B : Matrix n n 𝕜) :
    exp ((1 : Matrix m m 𝕜) ⊗ₖ B) = (1 : Matrix m m 𝕜) ⊗ₖ exp B := by
  rw [← submatrix_prodComm_kronecker B (1 : Matrix m m 𝕜), exp_submatrix_equiv,
    exp_kronecker_one, submatrix_prodComm_kronecker]
@[simp] theorem exp_sitePerm (i : ι) (X : Matrix (∀ j, α j) (∀ j, α j) 𝕜) :
    exp (sitePerm i X) = sitePerm i (exp X) := exp_submatrix_equiv (piSplitRight i α).symm X
end SiteSplitAnalysis
section SubsystemLift
variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ j, DecidableEq (α j)]
def subsystemLift [MulZeroOneClass R] (i : ι) (A : Matrix (α i) (α i) R) :
    Matrix (∀ j, α j) (∀ j, α j) R :=
  ((1 : Matrix (∀ j : {j : ι // j ≠ i}, α j) (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ
    A).submatrix (piSplitRight i α) (piSplitRight i α)
theorem subsystemLift_def [MulZeroOneClass R] (i : ι) (A : Matrix (α i) (α i) R) :
    subsystemLift i A =
      ((1 : Matrix (∀ j : {j : ι // j ≠ i}, α j) (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ
        A).submatrix (piSplitRight i α) (piSplitRight i α) := by rfl
@[simp, grind =] theorem subsystemLift_apply [MulZeroOneClass R] (i : ι)
    (A : Matrix (α i) (α i) R) (σ τ : ∀ j, α j) :
    subsystemLift i A σ τ = if ∀ j, j ≠ i → σ j = τ j then A (σ i) (τ i) else 0 := by
  have hfun : ((fun j : {j : ι // j ≠ i} ↦ σ j.1) = (fun j : {j : ι // j ≠ i} ↦ τ j.1)) ↔
      ∀ j, j ≠ i → σ j = τ j := by
    simp [funext_iff]
  simp [subsystemLift_def, Matrix.one_apply, hfun]
@[simp] theorem sitePerm_subsystemLift_self [MulZeroOneClass R] (i : ι)
    (A : Matrix (α i) (α i) R) :
    sitePerm i (subsystemLift i A) =
      (1 : Matrix (∀ j : {j : ι // j ≠ i}, α j)
        (∀ j : {j : ι // j ≠ i}, α j) R) ⊗ₖ A := by
  ext p q; simp [sitePerm_apply, subsystemLift_def]
@[simp] theorem subsystemLift_zero [MulZeroOneClass R] (i : ι) :
    subsystemLift i (0 : Matrix (α i) (α i) R) = 0 := by ext; simp
@[simp] theorem subsystemLift_one [MulZeroOneClass R] (i : ι) :
    subsystemLift i (1 : Matrix (α i) (α i) R) = 1 := by
  ext σ τ; simp only [subsystemLift_apply, Matrix.one_apply]
  by_cases h : ∀ j, j ≠ i → σ j = τ j
  · by_cases hi : σ i = τ i
    · have hst : σ = τ := funext fun j ↦ if hj : j = i then hj.symm ▸ hi else h j hj
      subst hst; simp
    · simp [hi, show σ ≠ τ from fun heq ↦ hi (congrFun heq i)]
  · simp [h, show σ ≠ τ from fun heq ↦ h fun j _ ↦ congrFun heq j]
@[simp] theorem subsystemLift_add [NonAssocSemiring R] (i : ι) (A B : Matrix (α i) (α i) R) :
    subsystemLift i (A + B) = subsystemLift i A + subsystemLift i B := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]
@[simp] theorem subsystemLift_smul {S : Type*} [MulZeroOneClass R] [SMulZeroClass S R]
    (i : ι) (c : S) (A : Matrix (α i) (α i) R) :
    subsystemLift i (c • A) = c • subsystemLift i A := by
  ext σ τ; by_cases h : ∀ j, j ≠ i → σ j = τ j <;> [simp [eq_true h]; simp [eq_false h]]
@[simp] theorem subsystemLift_mul [Semiring R] [∀ j, Fintype (α j)] (i : ι)
    (A B : Matrix (α i) (α i) R) :
    subsystemLift i (A * B) = subsystemLift i A * subsystemLift i B := by
  apply sitePerm_injective i; simp only [sitePerm_mul, sitePerm_subsystemLift_self]
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  by_cases h : τ₁ = τ₂ <;> simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, h]
end SubsystemLift
section MultiKronecker
variable {ι R : Type*} {α : ι → Type*}
section PiKronecker
variable [Fintype ι]
def piKronecker [CommMonoid R] (M : ∀ i, Matrix (α i) (α i) R) :
    Matrix (∀ i, α i) (∀ i, α i) R := of fun σ τ ↦ ∏ i, M i (σ i) (τ i)
@[simp, grind =] theorem piKronecker_apply [CommMonoid R] (M : ∀ i, Matrix (α i) (α i) R)
    (σ τ : ∀ i, α i) : piKronecker M σ τ = ∏ i, M i (σ i) (τ i) := by rfl
@[simp] theorem piKronecker_one [CommMonoidWithZero R] [∀ i, DecidableEq (α i)] :
    piKronecker (fun i ↦ (1 : Matrix (α i) (α i) R)) = 1 := by
  classical
  ext σ τ; by_cases h : σ = τ
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simpa [piKronecker_apply, Matrix.one_apply, h] using
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
theorem piKronecker_mul [DecidableEq ι] [CommSemiring R] [∀ i, Fintype (α i)]
    (M N : ∀ i, Matrix (α i) (α i) R) :
    piKronecker M * piKronecker N = piKronecker (fun i ↦ M i * N i) := by
  ext σ τ; simp only [Matrix.mul_apply, piKronecker_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i k ↦ M i (σ i) k * N i k (τ i)).symm
@[simp] theorem piKronecker_conjTranspose [CommMonoid R] [StarMul R]
    (M : ∀ i, Matrix (α i) (α i) R) :
    (piKronecker M)ᴴ = piKronecker (fun i ↦ (M i)ᴴ) := by ext σ τ; simp [star_prod]
theorem sitePerm_piKronecker [DecidableEq ι] [CommMonoid R] (i : ι)
    (M : ∀ j, Matrix (α j) (α j) R) :
    sitePerm i (piKronecker M) =
      piKronecker (fun j : {j : ι // j ≠ i} ↦ M j.1) ⊗ₖ M i := by
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  simp only [sitePerm_apply, piKronecker_apply, kronecker_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, piSplitRight_symm_apply_self,
    piSplitRight_symm_apply_self, mul_comm]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [piSplitRight_symm_apply_ne j.2, piSplitRight_symm_apply_ne j.2]
private lemma piKronecker_eq_one_of_isEmpty [CommMonoidWithZero R] [∀ i, DecidableEq (α i)]
    [IsEmpty ι] (M : ∀ i, Matrix (α i) (α i) R) : piKronecker M = 1 := by
  ext σ τ; simp [show σ = τ from funext fun i ↦ (IsEmpty.false i).elim, Matrix.one_apply]
end PiKronecker
section MultiKroneckerSum
variable [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (α j)]
def multiKroneckerSum [NonAssocSemiring R] (U : ∀ i, Matrix (α i) (α i) R) :
    Matrix (∀ i, α i) (∀ i, α i) R := ∑ i, subsystemLift i (U i)
theorem multiKroneckerSum_def [NonAssocSemiring R] (U : ∀ i, Matrix (α i) (α i) R) :
    multiKroneckerSum U = ∑ i, subsystemLift i (U i) := by rfl
private lemma sitePerm_subsystemLift_of_ne [MulZeroOneClass R] {i k : ι} (hk : k ≠ i)
    (A : Matrix (α k) (α k) R) :
    sitePerm i (subsystemLift k A) =
      subsystemLift (ι := {j : ι // j ≠ i}) ⟨k, hk⟩ A ⊗ₖ
        (1 : Matrix (α i) (α i) R) := by
  ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
  simp only [sitePerm_apply, subsystemLift_apply, kronecker_apply, Matrix.one_apply]
  by_cases ha : a₁ = a₂
  · subst ha
    have hiff : (∀ j, j ≠ k → (piSplitRight i α).symm (τ₁, a₁) j =
          (piSplitRight i α).symm (τ₂, a₁) j) ↔
        ∀ j : {j : ι // j ≠ i}, j ≠ ⟨k, hk⟩ → τ₁ j = τ₂ j :=
      ⟨fun h j hjk ↦ by simpa [j.2] using h j.1 (fun heq ↦ hjk (Subtype.ext heq)),
       fun h j hjk ↦ if hji : j = i then by subst hji; simp else by
         simpa [hji] using h ⟨j, hji⟩ (fun heq ↦ hjk (congrArg Subtype.val heq))⟩
    by_cases hcond : ∀ j : {j : ι // j ≠ i}, j ≠ ⟨k, hk⟩ → τ₁ j = τ₂ j
    · simp only [eq_true hcond, eq_true (hiff.mpr hcond), ↓reduceIte,
        piSplitRight_symm_apply_ne hk, mul_one]
    · simp only [eq_false hcond, eq_false (mt hiff.mp hcond), ↓reduceIte, zero_mul]
  · simp [ha, eq_false fun h : ∀ j, j ≠ k → (piSplitRight i α).symm (τ₁, a₁) j =
      (piSplitRight i α).symm (τ₂, a₂) j ↦ ha (by simpa using h i hk.symm)]
theorem sitePerm_multiKroneckerSum [Semiring R] (i : ι) (U : ∀ j, Matrix (α j) (α j) R) :
    sitePerm i (multiKroneckerSum U) =
      kroneckerSum (multiKroneckerSum (fun j : {j : ι // j ≠ i} ↦ U j.1)) (U i) := by
  rw [multiKroneckerSum_def, kroneckerSum_def, multiKroneckerSum_def,
    show sitePerm i (∑ k, subsystemLift k (U k)) =
      ∑ k, sitePerm i (subsystemLift k (U k)) by ext p q; simp [Matrix.sum_apply],
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sitePerm_subsystemLift_self, add_comm,
    show (∑ j : {j : ι // j ≠ i}, subsystemLift j (U j.1)) ⊗ₖ
        (1 : Matrix (α i) (α i) R) =
      ∑ j : {j : ι // j ≠ i}, subsystemLift j (U j.1) ⊗ₖ (1 : Matrix (α i) (α i) R) by
      ext p q; simp [Matrix.sum_apply, Finset.sum_mul]]
  congr 1; exact (Finset.sum_bij (fun j _ ↦ j.1)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, Finset.ne_of_mem_erase hk⟩, Finset.mem_univ _, rfl⟩)
    fun j _ ↦ (sitePerm_subsystemLift_of_ne j.2 (U j.1)).symm).symm
end MultiKroneckerSum
section ExpLog
variable {𝕜 : Type*} [RCLike 𝕜]
theorem exp_kroneckerSum {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    exp (kroneckerSum A B) = exp A ⊗ₖ exp B := by
  rw [kroneckerSum_def, Matrix.exp_add_of_commute _ _ (commute_kronecker_one_one_kronecker A B),
    exp_kronecker_one, exp_one_kronecker, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
theorem exp_multiKroneckerSum [Fintype ι] [DecidableEq ι] [∀ j, Fintype (α j)]
    [∀ j, DecidableEq (α j)] (U : ∀ i, Matrix (α i) (α i) 𝕜) :
    exp (multiKroneckerSum U) = piKronecker (fun i ↦ exp (U i)) := by
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [show multiKroneckerSum U = 0 by simp [multiKroneckerSum_def],
      NormedSpace.exp_zero, piKronecker_eq_one_of_isEmpty]
  | succ n ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    apply sitePerm_injective i₀
    rw [← exp_sitePerm, sitePerm_multiKroneckerSum, exp_kroneckerSum,
      ih _ (by rw [Fintype.card_subtype_compl, hn]; simp), sitePerm_piKronecker]
end ExpLog
end MultiKronecker
end Matrix
end
end
end
section
section
namespace QuantumInformation
open scoped Matrix
section SubsystemLiftAndBond
theorem subsystemLift_eq_piKronecker_update {ι R : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, DecidableEq (α j)] [CommMonoidWithZero R]
    (i : ι) (A : Matrix (α i) (α i) R) :
    Matrix.subsystemLift i A =
      Matrix.piKronecker (Function.update (fun j ↦ (1 : Matrix (α j) (α j) R)) i A) := by
  ext x y
  rw [Matrix.subsystemLift_apply, Matrix.piKronecker_apply]
  split_ifs with hxy
  · rw [Finset.prod_eq_single i]
    · rw [Function.update_self]
    · intro j _ hji
      rw [Function.update_of_ne hji, hxy j hji, Matrix.one_apply_eq]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · push Not at hxy
    obtain ⟨j, hji, hne⟩ := hxy
    refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    rw [Function.update_of_ne hji, Matrix.one_apply_ne hne]
def subsystemLiftAlgHom {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [CommSemiring R] (i : ι) :
    Matrix (α i) (α i) R →ₐ[R] Matrix (∀ j, α j) (∀ j, α j) R where
  toFun := Matrix.subsystemLift i
  map_one' := Matrix.subsystemLift_one i
  map_mul' := Matrix.subsystemLift_mul i
  map_zero' := Matrix.subsystemLift_zero i
  map_add' := Matrix.subsystemLift_add i
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Matrix.subsystemLift_smul, Matrix.subsystemLift_one]
@[simp]
theorem subsystemLiftAlgHom_apply {ι R : Type*} {α : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ j, Fintype (α j)] [∀ j, DecidableEq (α j)] [CommSemiring R] (i : ι)
    (A : Matrix (α i) (α i) R) :
    subsystemLiftAlgHom i A = Matrix.subsystemLift i A := by rfl
end SubsystemLiftAndBond
end QuantumInformation
end
end
section
section
namespace Matrix
theorem mem_orthogonalGroup_iff_dotProduct_mulVec {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] {A : Matrix n n R} :
    A ∈ orthogonalGroup n R ↔ ∀ x y, (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [mem_orthogonalGroup_iff']
  refine ⟨fun h x y => ?_, fun h => Matrix.ext fun i j => ?_⟩
  · rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]
  · have hij := h (Pi.single i 1) (Pi.single j 1)
    simp only [mulVec_single_one, single_dotProduct, one_mul] at hij
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [dotProduct, Pi.single_apply, eq_comm] using hij
end Matrix
end
end
section
section
open Matrix Complex
open scoped ComplexConjugate
namespace TauCeti
def pauli : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := !![(x 2 : ℂ), x 0 - x 1 * I; x 0 + x 1 * I, -(x 2 : ℂ)]
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
theorem pauli_apply (x : Fin 3 → ℝ) :
    pauli x = !![(x 2 : ℂ), x 0 - x 1 * I; x 0 + x 1 * I, -(x 2 : ℂ)] :=
  (rfl)
def pauliCoord : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![(A 1 0).re, (A 1 0).im, (A 0 0).re]
  map_add' A B := by
    ext i
    fin_cases i <;> simp
  map_smul' c A := by
    ext i
    fin_cases i <;> simp
theorem pauliCoord_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliCoord A = ![(A 1 0).re, (A 1 0).im, (A 0 0).re] :=
  (rfl)
theorem isHermitian_pauli (x : Fin 3 → ℝ) : (pauli x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli_apply, Complex.ext_iff]
@[simp]
theorem trace_pauli (x : Fin 3 → ℝ) : (pauli x).trace = 0 := by
  simp [pauli_apply, trace_fin_two]
theorem pauli_pauliCoord {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian)
    (htr : A.trace = 0) : pauli (pauliCoord A) = A := by
  have h01 : A 0 1 = conj (A 1 0) := by simpa using (congrFun₂ hA 0 1).symm
  have h00 : (A 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun₂ hA 0 0)
    simp only [conjTranspose_apply, star_def, conj_im] at this
    linarith
  have h11 : A 1 1 = -A 0 0 := by
    rw [trace_fin_two] at htr
    linear_combination htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli_apply, pauliCoord_apply, Complex.ext_iff, h01, h11, h00]
theorem pauli_mul_pauli (x y : Fin 3 → ℝ) :
    pauli x * pauli y = ((x ⬝ᵥ y : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      I • pauli (x ⨯₃ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauli_apply, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
theorem trace_pauli_mul_pauli (x y : Fin 3 → ℝ) :
    (pauli x * pauli y).trace = 2 * ((x ⬝ᵥ y : ℝ) : ℂ) := by
  rw [pauli_mul_pauli, trace_add, trace_smul, trace_smul, trace_pauli, trace_one]
  simp [mul_comm]
end TauCeti
end
end
section
open scoped ComplexConjugate
section
open Matrix Complex
namespace TauCeti
variable (U V : Matrix.unitaryGroup (Fin 2) ℂ)
private theorem isHermitian_mul_pauli_mul_star (x : Fin 3 → ℝ) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian :=
  isHermitian_mul_mul_conjTranspose _ (isHermitian_pauli x)
private theorem trace_mul_mul_star (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) * A * star (U : Matrix (Fin 2) (Fin 2) ℂ)).trace = A.trace := by
  rw [trace_mul_cycle, mem_unitaryGroup_iff'.mp U.2, one_mul]
private theorem trace_mul_pauli_mul_star (x : Fin 3 → ℝ) :
    ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := by
  rw [trace_mul_mul_star, trace_pauli]
noncomputable def pauliRotation : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (pauliCoord ∘ₗ LinearMap.mulLeft ℝ (U : Matrix (Fin 2) (Fin 2) ℂ) ∘ₗ
    LinearMap.mulRight ℝ (star (U : Matrix (Fin 2) (Fin 2) ℂ)) ∘ₗ pauli)
theorem pauliRotation_mulVec (x : Fin 3 → ℝ) :
    pauliRotation U *ᵥ x = pauliCoord
      ((U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [pauliRotation, LinearMap.toMatrix'_mulVec]
  simp [mul_assoc]
theorem pauli_pauliRotation_mulVec (x : Fin 3 → ℝ) :
    pauli (pauliRotation U *ᵥ x) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * pauli x * star (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauliRotation_mulVec]
  exact pauli_pauliCoord (isHermitian_mul_pauli_mul_star U x) (trace_mul_pauli_mul_star U x)
private theorem mul_mul_mul_star (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) * (A * B) * star (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (U : Matrix (Fin 2) (Fin 2) ℂ) * A * star (U : Matrix (Fin 2) (Fin 2) ℂ) *
        ((U : Matrix (Fin 2) (Fin 2) ℂ) * B * star (U : Matrix (Fin 2) (Fin 2) ℂ)) := by
  simpa using map_mul (Unitary.conjStarAlgAut ℝ (Matrix (Fin 2) (Fin 2) ℂ) U) A B
theorem dotProduct_pauliRotation_mulVec (x y : Fin 3 → ℝ) :
    (pauliRotation U *ᵥ x) ⬝ᵥ (pauliRotation U *ᵥ y) = x ⬝ᵥ y := by
  have h := trace_pauli_mul_pauli (pauliRotation U *ᵥ x) (pauliRotation U *ᵥ y)
  rw [pauli_pauliRotation_mulVec, pauli_pauliRotation_mulVec, ← mul_mul_mul_star,
    trace_mul_mul_star, trace_pauli_mul_pauli] at h
  simpa using h.symm
theorem pauliRotation_mem_orthogonalGroup : pauliRotation U ∈ orthogonalGroup (Fin 3) ℝ :=
  mem_orthogonalGroup_iff_dotProduct_mulVec.mpr (dotProduct_pauliRotation_mulVec U)
end TauCeti
end
end
section
section
namespace Matrix
def reindexStarAlgEquiv (R A : Type*) {m n : Type*} [Semiring R] [Fintype n] [Fintype m]
    [NonUnitalNonAssocSemiring A] [Module R A] [Star A] (e : m ≃ n) :
    Matrix m m A ≃⋆ₐ[R] Matrix n n A where
  __ := reindexRingEquiv A e
  __ := reindexLinearEquiv R A e e
  map_star' _ := rfl
@[simp] theorem coe_reindexStarAlgEquiv (R A : Type*) {m n : Type*} [Semiring R]
    [Fintype n] [Fintype m] [NonUnitalNonAssocSemiring A] [Module R A] [Star A] (e : m ≃ n) :
    ⇑(reindexStarAlgEquiv R A e) = reindex e e := rfl
end Matrix
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
abbrev qubitBitMatrix (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Bool Bool ℂ :=
  Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv A
noncomputable def qubitSiteEmbedding {n : ℕ} (i : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (subsystemLiftAlgHom (α := fun _ : Fin n ↦ Bool) i).comp
    (Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv).toAlgHom
private theorem siteEmbedding_bitPauli {n : ℕ} (i : Fin n) (x z : Bool) :
    qubitSiteEmbedding i (pauliBitMat x z) =
      pauliNMat 0 (Function.update (fun _ ↦ false) i x)
        (Function.update (fun _ ↦ false) i z) := by
  simp only [qubitSiteEmbedding, AlgHom.comp_apply, subsystemLiftAlgHom_apply,
    AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv]
  change Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i
    (qubitBitMatrix (pauliBitMat x z)) = _
  rw [subsystemLift_eq_piKronecker_update]
  ext u v
  rw [Matrix.piKronecker_apply, pauliNMat_def, pauliPhase_zero, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    rfl
  · simp only [Function.update_of_ne h, pauliBitMat_false_false, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
theorem sitePauli_eq_embedding {n : ℕ} (i : Fin n) (a : Fin 3) :
    sitePauli a i = qubitSiteEmbedding i (TauCeti.pauli (Pi.single a 1)) := by
  have hz : Function.update (fun _ : Fin n ↦ false) i false = (fun _ ↦ false) := by
    exact Function.update_eq_self i _
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · have e : TauCeti.pauli (Pi.single (0 : Fin 3) 1) = pauliBitMat true false := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [TauCeti.pauli_apply, Pi.single_apply, pauliXMat] <;> decide
    rw [e, siteEmbedding_bitPauli, hz]
    rfl
  · have e : TauCeti.pauli (Pi.single (1 : Fin 3) 1) = pauliBitMat true true := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [TauCeti.pauli_apply, Pi.single_apply, pauliYMat] <;> decide
    rw [e, siteEmbedding_bitPauli]
    rfl
  · have e : TauCeti.pauli (Pi.single (2 : Fin 3) 1) = pauliBitMat false true := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        norm_num [TauCeti.pauli_apply, Pi.single_apply, pauliZMat, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 2 by decide]
    rw [e, siteEmbedding_bitPauli, hz]
    rfl
noncomputable def collectiveUnitary (n : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    have e : qubitBitMatrix U.val * (qubitBitMatrix U.val)ᴴ = 1 := by
      change _ * star ((Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv) U.val) = 1
      rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff.mp U.property, map_one]
    simpa only [e] using
      (Matrix.piKronecker_one (α := fun _ : Fin n ↦ Bool) (R := ℂ))⟩
theorem collectiveUnitary_conj_embedding {n : ℕ} (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (i : Fin n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U) (qubitSiteEmbedding i A) =
      qubitSiteEmbedding i (U.val * A * U.valᴴ) := by
  simp only [Unitary.conjStarAlgAut_apply, collectiveUnitary, qubitSiteEmbedding, AlgHom.comp_apply,
    subsystemLiftAlgHom_apply, AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv]
  change Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val) *
    Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i (qubitBitMatrix A) *
    (Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val))ᴴ =
      Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i (qubitBitMatrix (U.val * A * U.valᴴ))
  rw [subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
    Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    change _ * _ * star _ = (Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv) (_ * _ * star _)
    rw [map_mul, map_mul, map_star]
  · simp only [Function.update_of_ne h, mul_one]
    change _ * star ((Matrix.reindexStarAlgEquiv ℂ ℂ finTwoEquiv) U.val) = 1
    rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff.mp U.property, map_one]
private theorem pauli_eq_sum (v : Fin 3 → ℝ) :
    TauCeti.pauli v = ∑ b, (v b : ℂ) • TauCeti.pauli (Pi.single b 1) := by
  have h : v = ∑ b, v b • Pi.single b (1 : ℝ) := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  conv_lhs => rw [h, map_sum]
  simp only [map_smul, Complex.coe_smul]
theorem collectiveUnitary_conj_siteSpin {n : ℕ} (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (i : Fin n) (a : Fin 3) :
    Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U) (siteSpin a i) =
      ∑ b, ((TauCeti.pauliRotation U b a : ℝ) : ℂ) • siteSpin b i := by
  simp only [siteSpin, sitePauli_eq_embedding, map_smul, collectiveUnitary_conj_embedding]
  rw [← Matrix.star_eq_conjTranspose, ← TauCeti.pauli_pauliRotation_mulVec U (Pi.single a 1),
    Matrix.mulVec_single_one,
    pauli_eq_sum ((TauCeti.pauliRotation U).col a), map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul, smul_comm]
  rfl
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
theorem siteSpin_commute_of_ne {n : ℕ} (a b : Fin 3) {i j : Fin n} (hij : i ≠ j) :
    Commute (siteSpin a i) (siteSpin b j) := by
  have hp : Commute (sitePauli a i) (sitePauli b j) := by
    change _ * _ = _ * _
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
    · simp only [sitePauli_x, toEuclideanLin_pauliSiteX]
      exact sub_eq_zero.mp (commutatorOp_pauliXOp i j)
    · simp only [sitePauli_x, sitePauli_y, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteY]
      exact sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij)
    · simp only [sitePauli_x, sitePauli_z, toEuclideanLin_pauliSiteX, toEuclideanLin_pauliSiteZ]
      exact (sub_eq_zero.mp (commutatorOp_pauliZOp_pauliXOp_of_ne hij.symm)).symm
    · simp only [sitePauli_y, sitePauli_x, toEuclideanLin_pauliSiteY, toEuclideanLin_pauliSiteX]
      exact (sub_eq_zero.mp (commutatorOp_pauliXOp_pauliYOp_of_ne hij.symm)).symm
    · simp only [sitePauli_y, toEuclideanLin_pauliSiteY]
      exact sub_eq_zero.mp (commutatorOp_pauliYOp i j)
    · simp only [sitePauli_y, sitePauli_z, toEuclideanLin_pauliSiteY, toEuclideanLin_pauliSiteZ]
      exact sub_eq_zero.mp (commutatorOp_pauliYOp_pauliZOp_of_ne hij)
    · simp only [sitePauli_z, sitePauli_x, toEuclideanLin_pauliSiteZ, toEuclideanLin_pauliSiteX]
      exact sub_eq_zero.mp (commutatorOp_pauliZOp_pauliXOp_of_ne hij)
    · simp only [sitePauli_z, sitePauli_y, toEuclideanLin_pauliSiteZ, toEuclideanLin_pauliSiteY]
      exact (sub_eq_zero.mp (commutatorOp_pauliYOp_pauliZOp_of_ne hij.symm)).symm
    · simp only [sitePauli_z, toEuclideanLin_pauliSiteZ]
      exact sub_eq_zero.mp (commutatorOp_pauliZOp i j)
  change _ * _ = _ * _
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, hp.eq]
theorem siteSpin_mul_cyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin a i * siteSpin (a + 1) i = (Complex.I / 2) • siteSpin (a + 2) i := by
  have hp : sitePauli a i * sitePauli (a + 1) i = Complex.I • sitePauli (a + 2) i := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, map_smul]
    fin_cases a
    · exact (toEuclideanLin_pauliSiteX i) ▸ (toEuclideanLin_pauliSiteY i) ▸
        (toEuclideanLin_pauliSiteZ i) ▸ pauliXOp_comp_pauliYOp_same i
    · exact (toEuclideanLin_pauliSiteY i) ▸ (toEuclideanLin_pauliSiteZ i) ▸
        (toEuclideanLin_pauliSiteX i) ▸ pauliYOp_comp_pauliZOp_same i
    · exact (toEuclideanLin_pauliSiteZ i) ▸ (toEuclideanLin_pauliSiteX i) ▸
        (toEuclideanLin_pauliSiteY i) ▸ pauliZOp_comp_pauliXOp_same i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul]
  congr 1
  ring
theorem siteSpin_mul_anticyclic {n : ℕ} (a : Fin 3) (i : Fin n) :
    siteSpin (a + 1) i * siteSpin a i = (-Complex.I / 2) • siteSpin (a + 2) i := by
  have h := congrArg Matrix.conjTranspose (siteSpin_mul_cyclic a i)
  simpa [Matrix.conjTranspose_mul, (siteSpin_isHermitian _ _).eq] using h
noncomputable def siteTwirl {n : ℕ} (i : Fin n) : BitObs[n] →ₗ[ℂ] BitObs[n] where
  toFun x := ∑ a, siteSpin a i * x * siteSpin a i
  map_add' x y := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]
noncomputable def spinTwirl (n : ℕ) : BitObs[n] →ₗ[ℂ] BitObs[n] := ∑ i, siteTwirl i
theorem spinTwirl_apply (n : ℕ) (x : BitObs[n]) :
    spinTwirl n x = ∑ i, ∑ a, (siteSpin a i)ᴴ * x * siteSpin a i := by
  simp [spinTwirl, siteTwirl, (siteSpin_isHermitian _ _).eq]
private theorem siteTwirl_one {n : ℕ} (i : Fin n) : siteTwirl i 1 = (3 / 4 : ℂ) • 1 := by
  simpa [siteTwirl, pow_two] using site_casimir i
theorem spinTwirl_one (n : ℕ) : spinTwirl n 1 = (3 * n / 4 : ℂ) • 1 := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem siteSpin_anticomm {n : ℕ} (i : Fin n) {a b : Fin 3} (hab : a ≠ b) :
    siteSpin a i * siteSpin b i = -(siteSpin b i * siteSpin a i) := by
  have h : b = a + 1 ∨ a = b + 1 := by
    fin_cases a <;> fin_cases b <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact (hab rfl).elim
  rcases h with rfl | rfl
  · rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic]
    module
  · rw [siteSpin_mul_anticyclic, siteSpin_mul_cyclic]
    module
private theorem siteTwirl_local {n : ℕ} (i : Fin n) (a : Fin 3) :
    siteTwirl i (siteSpin a i) = (-1 / 4 : ℂ) • siteSpin a i := by
  have h (b : Fin 3) : siteSpin b i * siteSpin a i * siteSpin b i =
      (if b = a then (1 / 4 : ℂ) else -1 / 4) • siteSpin a i := by
    have hb : siteSpin b i * siteSpin b i = (1 / 4 : ℂ) • 1 := by
      simpa only [sq] using siteSpin_sq b i
    by_cases hba : b = a
    · subst a
      rw [hb, Matrix.smul_mul, one_mul, if_pos rfl]
    · rw [siteSpin_anticomm i hba, neg_mul, mul_assoc, hb, Matrix.mul_smul, mul_one,
        if_neg hba]
      module
  change ∑ b : Fin 3, siteSpin b i * siteSpin a i * siteSpin b i = _
  simp_rw [h]
  rw [← Finset.sum_smul]
  congr 1
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [Fin.sum_univ_three, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
private theorem siteTwirl_pull_left {n : ℕ} (i : Fin n) (x y : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) x) : siteTwirl i (x * y) = x * siteTwirl i y := by
  change ∑ a : Fin 3, siteSpin a i * (x * y) * siteSpin a i =
    x * ∑ a : Fin 3, siteSpin a i * y * siteSpin a i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc (siteSpin a i) x y, (h a).eq, mul_assoc x, mul_assoc x]
private theorem siteTwirl_pull_right {n : ℕ} (i : Fin n) (x y : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) y) : siteTwirl i (x * y) = siteTwirl i x * y := by
  change ∑ a : Fin 3, siteSpin a i * (x * y) * siteSpin a i =
    (∑ a : Fin 3, siteSpin a i * x * siteSpin a i) * y
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [mul_assoc, (h a).eq]
private noncomputable def otherSpin {n : ℕ} (i : Fin n) (a : Fin 3) : BitObs[n] :=
  ∑ j ∈ Finset.univ.erase i, siteSpin a j
private noncomputable def otherCasimir {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, otherSpin i a ^ 2
private noncomputable def siteCoupling {n : ℕ} (i : Fin n) : BitObs[n] :=
  ∑ a, otherSpin i a * siteSpin a i
private theorem site_other_commute {n : ℕ} (i : Fin n) (a b : Fin 3) :
    Commute (siteSpin a i) (otherSpin i b) :=
  Commute.sum_right _ _ _ fun _ hj ↦ siteSpin_commute_of_ne a b (Finset.ne_of_mem_erase hj).symm
private theorem site_otherCasimir_commute {n : ℕ} (i : Fin n) (a : Fin 3) :
    Commute (siteSpin a i) (otherCasimir i) :=
  Commute.sum_right _ _ _ fun b _ ↦ (site_other_commute i a b).pow_right 2
private theorem other_add_site {n : ℕ} (i : Fin n) (a : Fin 3) :
    otherSpin i a + siteSpin a i = collectiveSpin n a :=
  Finset.sum_erase_add _ _ (Finset.mem_univ _)
private theorem casimir_split {n : ℕ} (i : Fin n) :
    totalSpinSquared n = otherCasimir i + (3 / 4 : ℂ) • 1 + (2 : ℂ) • siteCoupling i := by
  have h (a : Fin 3) : collectiveSpin n a ^ 2 =
      otherSpin i a ^ 2 + siteSpin a i ^ 2 + (2 : ℂ) • (otherSpin i a * siteSpin a i) := by
    rw [← other_add_site i a, pow_two, add_mul, mul_add, mul_add, (site_other_commute i a a).eq]
    simp only [sq, two_smul]
    abel
  unfold totalSpinSquared
  simp_rw [h, Finset.sum_add_distrib, ← Finset.smul_sum, site_casimir i]
  rfl
private theorem sum_siteCoupling (n : ℕ) :
    ∑ i : Fin n, siteCoupling i = totalSpinSquared n - (3 * n / 4 : ℂ) • 1 := by
  have h (i : Fin n) (a : Fin 3) : otherSpin i a * siteSpin a i =
      collectiveSpin n a * siteSpin a i - (1 / 4 : ℂ) • 1 := by
    rw [← other_add_site i a, add_mul, ← sq, siteSpin_sq, add_sub_cancel_right]
  unfold siteCoupling
  rw [Finset.sum_comm]
  have hcoll (a : Fin 3) : ∑ j, siteSpin (n := n) a j = collectiveSpin n a := rfl
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, hcoll, ← sq]
  change totalSpinSquared n - _ = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem siteTwirl_coupling {n : ℕ} (i : Fin n) :
    siteTwirl i (siteCoupling i) = (-1 / 4 : ℂ) • siteCoupling i := by
  unfold siteCoupling
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [siteTwirl_pull_left i _ _ (fun b ↦ site_other_commute i b a), siteTwirl_local,
      Matrix.mul_smul]
private theorem siteTwirl_other {n : ℕ} (i : Fin n) (x : BitObs[n])
    (h : ∀ a, Commute (siteSpin a i) x) : siteTwirl i x = (3 / 4 : ℂ) • x := by
  calc
    _ = siteTwirl i (x * 1) := by rw [mul_one]
    _ = x * siteTwirl i 1 := siteTwirl_pull_left i _ _ h
    _ = _ := by rw [siteTwirl_one, Matrix.mul_smul, mul_one]
private theorem siteTwirl_casimir {n : ℕ} (i : Fin n) :
    siteTwirl i (totalSpinSquared n) =
      (3 / 4 : ℂ) • totalSpinSquared n - (2 : ℂ) • siteCoupling i := by
  rw [casimir_split i]
  simp only [map_add, map_smul, siteTwirl_other i (otherCasimir i) (site_otherCasimir_commute i),
    siteTwirl_one, siteTwirl_coupling]
  module
theorem spinTwirl_casimir (n : ℕ) :
    spinTwirl n (totalSpinSquared n) =
      (3 * n / 2 : ℂ) • 1 + (3 * n / 4 - 2 : ℂ) • totalSpinSquared n := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_casimir, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, sum_siteCoupling,
    ← Nat.cast_smul_eq_nsmul ℂ]
  module
private theorem otherSpin_commutator {n : ℕ} (i : Fin n) (a : Fin 3) :
    otherSpin i a * otherSpin i (a + 1) - otherSpin i (a + 1) * otherSpin i a =
      Complex.I • otherSpin i (a + 2) := by
  let s := Finset.univ.erase i
  have h (j k : Fin n) :
      siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j =
        if k = j then Complex.I • siteSpin (a + 2) j else 0 := by
    by_cases hkj : k = j
    · subst k
      rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, if_pos rfl]
      module
    · rw [if_neg hkj, sub_eq_zero]
      exact (siteSpin_commute_of_ne a (a + 1) (Ne.symm hkj)).eq
  calc
    _ = ∑ j ∈ s, ∑ k ∈ s,
        (siteSpin a j * siteSpin (a + 1) k - siteSpin (a + 1) k * siteSpin a j) := by
      simp only [otherSpin, s, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun j k ↦ siteSpin (a + 1) k * siteSpin a j)]
      congr 1
      exact Finset.sum_comm
    _ = ∑ j ∈ s, Complex.I • siteSpin (a + 2) j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [h, Finset.sum_ite_eq', hj, ite_true]
    _ = _ := (Finset.smul_sum ..).symm
private theorem coupling_square {n : ℕ} (i : Fin n) :
    siteCoupling i ^ 2 = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • siteCoupling i := by
  let r := otherSpin i
  let s := fun a ↦ siteSpin a i
  let p := fun a b ↦ (r a * s a) * (r b * s b)
  have h (a b : Fin 3) : p a b = (r a * r b) * (s a * s b) := by
    change (r a * s a) * (r b * s b) = _
    rw [mul_assoc, ← mul_assoc (s a) (r b) _, (site_other_commute i a b).eq]
    simp only [mul_assoc]
    rfl
  have hdiag (a : Fin 3) : p a a = (1 / 4 : ℂ) • r a ^ 2 := by
    rw [h, ← sq, show s a * s a = (1 / 4 : ℂ) • 1 by simpa only [sq] using siteSpin_sq a i,
      Matrix.mul_smul, mul_one]
  have hcross (a : Fin 3) : p a (a + 1) + p (a + 1) a =
      (-1 / 2 : ℂ) • (r (a + 2) * s (a + 2)) := by
    rw [h, h]
    change (_ * _) * (siteSpin a i * siteSpin (a + 1) i) +
      (_ * _) * (siteSpin (a + 1) i * siteSpin a i) = _
    rw [siteSpin_mul_cyclic, siteSpin_mul_anticyclic, Matrix.mul_smul, Matrix.mul_smul]
    calc
      _ = (Complex.I / 2) • ((r a * r (a + 1) - r (a + 1) * r a) * s (a + 2)) := by
        rw [sub_mul]
        dsimp only [s]
        module
      _ = _ := by
        change (Complex.I / 2) • ((otherSpin i a * otherSpin i (a + 1) -
          otherSpin i (a + 1) * otherSpin i a) * _) = _
        rw [otherSpin_commutator, Matrix.smul_mul, smul_smul]
        congr 1
        rw [div_mul_eq_mul_div, Complex.I_mul_I]
  have hsum : ∑ a, ∑ b, p a b =
      ∑ a, p a a + ∑ a, (p a (a + 1) + p (a + 1) a) := by
    simp only [Fin.sum_univ_three]
    change p 0 0 + p 0 1 + p 0 2 + (p 1 0 + p 1 1 + p 1 2) + (p 2 0 + p 2 1 + p 2 2) =
      p 0 0 + p 1 1 + p 2 2 + ((p 0 1 + p 1 0) + (p 1 2 + p 2 1) + (p 2 0 + p 0 2))
    abel
  have hcyc : ∑ a : Fin 3, r (a + 2) * s (a + 2) = siteCoupling i := by
    simp only [siteCoupling, Fin.sum_univ_three]
    change r 2 * s 2 + r 0 * s 0 + r 1 * s 1 = r 0 * s 0 + r 1 * s 1 + r 2 * s 2
    abel
  calc
    _ = ∑ a, ∑ b, p a b := by rw [siteCoupling, sq, Fintype.sum_mul_sum]
    _ = _ := by
      rw [hsum]
      simp_rw [hdiag, hcross, ← Finset.smul_sum, hcyc]
      change (1 / 4 : ℂ) • otherCasimir i + _ = _
      module
theorem exists_siteComplementCasimir {n : ℕ} (i : Fin n) :
    ∃ Q : BitObs[n], (∀ a, Commute (siteSpin a i) Q) ∧ Commute (totalSpinSquared n) Q ∧
      Q ^ 2 = (2 : ℂ) • (totalSpinSquared n * Q) + (1 / 2 : ℂ) • Q - totalSpinSquared n ^ 2 +
        (1 / 2 : ℂ) • totalSpinSquared n + (3 / 16 : ℂ) • 1 := by
  let K := siteCoupling i
  let Q := otherCasimir i
  have hk : K * K = (1 / 4 : ℂ) • Q - (1 / 2 : ℂ) • K := by
    simpa only [sq] using coupling_square i
  have hq : Q = (4 : ℂ) • (K * K) + (2 : ℂ) • K := by rw [hk]; module
  have hc : Commute K Q := by
    rw [hq]
    exact (((Commute.refl K).mul_right (Commute.refl K)).smul_right _).add_right
      ((Commute.refl K).smul_right _)
  refine ⟨Q, site_otherCasimir_commute i, ?_, ?_⟩
  · rw [casimir_split i]
    exact ((Commute.refl Q).add_left ((Commute.one_left _).smul_left _)).add_left (hc.smul_left _)
  · rw [casimir_split i]
    change Q ^ 2 = (2 : ℂ) • ((Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) * Q) +
      (1 / 2 : ℂ) • Q - (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) ^ 2 +
      (1 / 2 : ℂ) • (Q + (3 / 4 : ℂ) • 1 + (2 : ℂ) • K) + (3 / 16 : ℂ) • 1
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hc.eq, hk]
    module
private theorem siteTwirl_casimir_sq {n : ℕ} (i : Fin n) :
    siteTwirl i (totalSpinSquared n ^ 2) = (3 / 4 : ℂ) • totalSpinSquared n ^ 2 -
      (2 : ℂ) • (totalSpinSquared n * siteCoupling i + siteCoupling i * totalSpinSquared n) +
      (2 : ℂ) • totalSpinSquared n - (3 / 2 : ℂ) • 1 - (6 : ℂ) • siteCoupling i := by
  let A := otherCasimir i + (3 / 4 : ℂ) • (1 : BitObs[n])
  let K := siteCoupling i
  have hc : totalSpinSquared n = A + (2 : ℂ) • K := casimir_split i
  have ha (a : Fin 3) : Commute (siteSpin a i) A :=
    (site_otherCasimir_commute i a).add_right ((Commute.one_right _).smul_right _)
  have hs : totalSpinSquared n ^ 2 = A ^ 2 + (2 : ℂ) • (A * K + K * A) + (4 : ℂ) • K ^ 2 := by
    rw [hc]
    simp only [sq, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module
  have hk : K ^ 2 = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • K := coupling_square i
  have hkk : K * K = (1 / 4 : ℂ) • otherCasimir i - (1 / 2 : ℂ) • K := by simpa only [sq] using hk
  rw [hs, hc]
  simp only [map_add, map_smul, siteTwirl_other i (A ^ 2) (fun a ↦ (ha a).pow_right 2),
    siteTwirl_pull_left i A K ha, siteTwirl_pull_right i K A ha, hk, map_sub,
    siteTwirl_other i (otherCasimir i) (site_otherCasimir_commute i)]
  simp only [K, siteTwirl_coupling] at *
  simp only [A, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hkk]
  module
theorem spinTwirl_casimir_sq (n : ℕ) : spinTwirl n (totalSpinSquared n ^ 2) =
    (3 * n : ℂ) • 1 + (5 * n - 6 : ℂ) • totalSpinSquared n +
      (3 * n / 4 - 4 : ℂ) • totalSpinSquared n ^ 2 := by
  simp only [spinTwirl, LinearMap.sum_apply, siteTwirl_casimir_sq, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_siteCoupling,
    ← Nat.cast_smul_eq_nsmul ℂ, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, ← sq]
  module
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
private theorem rotation_contract {d : Type*} [Fintype d] (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (A B : Fin 3 → Matrix d d ℂ) :
    ∑ a, (∑ b, ((TauCeti.pauliRotation U b a : ℝ) : ℂ) • A b) *
      (∑ c, ((TauCeti.pauliRotation U c a : ℝ) : ℂ) • B c) = ∑ b, A b * B b := by
  classical
  let R := TauCeti.pauliRotation U
  have h (b c : Fin 3) :
      ∑ a, (R b a : ℂ) * (R c a : ℂ) = if b = c then 1 else 0 := by
    have hh := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
      (TauCeti.pauliRotation_mem_orthogonalGroup U)) b) c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hh
    split_ifs at hh ⊢ with he <;> exact_mod_cast hh
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  change ∑ c, ∑ a, ((R b a : ℂ) * (R c a : ℂ)) • (A c * B b) = _
  simp [← Finset.sum_smul, h, ite_smul]
theorem collectiveUnitary_conj_siteTwirl {n : ℕ} (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (i : Fin n) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U)
    φ (∑ a, (siteSpin a i)ᴴ * X * siteSpin a i) =
      ∑ a, (siteSpin a i)ᴴ * φ X * siteSpin a i := by
  intro φ
  simp only [(siteSpin_isHermitian _ _).eq, map_sum, map_mul, φ,
    collectiveUnitary_conj_siteSpin, Finset.sum_mul, Matrix.smul_mul]
  simpa only [Finset.sum_mul, Matrix.smul_mul] using
    rotation_contract U (fun a ↦ siteSpin a i * φ X) (fun a ↦ siteSpin a i)
theorem collectiveUnitary_conj_spinTwirl (n : ℕ) (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U)
    φ (spinTwirl n X) = spinTwirl n (φ X) := by
  intro φ
  rw [spinTwirl_apply, spinTwirl_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ collectiveUnitary_conj_siteTwirl U i X
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix QuantumInformation
noncomputable def sitePermutationUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  let τ : Equiv.Perm (Fin n → Bool) := (σ.arrowCongr (Equiv.refl Bool)).symm
  ⟨τ.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩
theorem sitePermutation_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ) X x y = X (x ∘ σ) (y ∘ σ) := by
  let τ : Equiv.Perm (Fin n → Bool) := (σ.arrowCongr (Equiv.refl Bool)).symm
  change (τ.permMatrix ℂ * X * (τ.permMatrix ℂ)ᴴ) x y = _
  rw [Matrix.conjTranspose_permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  rfl
theorem sitePermutation_conj_embedding {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ) (qubitSiteEmbedding i A) =
      qubitSiteEmbedding (σ i) A := by
  ext x y
  rw [sitePermutation_conj_apply]
  simp only [qubitSiteEmbedding, AlgHom.comp_apply, subsystemLiftAlgHom_apply,
    AlgEquiv.coe_toAlgHom, Matrix.subsystemLift_apply, Function.comp_apply]
  have h : (∀ j, j ≠ i → x (σ j) = y (σ j)) ↔
      ∀ k, k ≠ σ i → x k = y k := by
    constructor
    · intro h k hk
      obtain ⟨j, rfl⟩ := σ.surjective k
      exact h j (fun hj ↦ hk (hj ▸ rfl))
    · intro h j hj
      exact h _ (σ.injective.ne hj)
  by_cases e : ∀ j, j ≠ i → x (σ j) = y (σ j)
  · rw [if_pos e, if_pos (h.mp e)]
  · rw [if_neg e, if_neg (fun hk ↦ e (h.mpr hk))]
theorem sitePermutation_conj_siteSpin {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin 3) (i : Fin n) :
    Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ) (siteSpin a i) = siteSpin a (σ i) := by
  simp only [siteSpin, sitePauli_eq_embedding, map_smul, sitePermutation_conj_embedding]
theorem sitePermutation_conj_spinTwirl {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    let φ := Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ)
    φ (spinTwirl n X) = spinTwirl n (φ X) := by
  intro φ
  simp only [spinTwirl_apply, map_sum, map_mul, (siteSpin_isHermitian _ _).eq, φ,
    sitePermutation_conj_siteSpin]
  exact Equiv.sum_comp σ (fun i ↦ ∑ a, siteSpin a i * φ X * siteSpin a i)
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
def permutationInvariant (n : ℕ) : Submodule ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    where
  carrier := {X | ∀ (σ : Equiv.Perm (Fin n)) x y, X (x ∘ σ) (y ∘ σ) = X x y}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy σ x y := congrArg₂ (· + ·) (hx σ x y) (hy σ x y)
  smul_mem' c _ hX σ x y := congrArg (c * ·) (hX σ x y)
theorem mem_permutationInvariant_iff (n : ℕ) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    X ∈ permutationInvariant n ↔ ∀ σ : Equiv.Perm (Fin n),
      Unitary.conjStarAlgAut ℂ _ (sitePermutationUnitary σ) X = X := by
  constructor
  · intro h σ
    ext x y
    rw [sitePermutation_conj_apply]
    exact h σ x y
  · intro h σ x y
    exact (sitePermutation_conj_apply σ X x y).symm.trans (congr_fun₂ (h σ) x y)
abbrev EntryProfile (n : ℕ) := {c : Bool × Bool → ℕ // ∑ p, c p = n}
instance (n : ℕ) : Finite (EntryProfile n) := by
  let f (c : EntryProfile n) (p : Bool × Bool) : Fin (n + 1) :=
    ⟨c.val p, Nat.lt_succ_of_le ((Finset.single_le_sum (fun q _ ↦ Nat.zero_le (c.val q))
      (Finset.mem_univ p)).trans_eq c.property)⟩
  exact Finite.of_injective f (fun c d h ↦ Subtype.ext (funext fun p ↦
    congrArg Fin.val (congrFun h p)))
private def Papers_arxiv_2607_21798_PermutationOrbits_bitPairs {n : ℕ} (x y : Fin n → Bool) (i : Fin n) : Bool × Bool := (x i, y i)
def entryProfile {n : ℕ} (x y : Fin n → Bool) : EntryProfile n :=
  ⟨fun p ↦ Fintype.card {i // Papers_arxiv_2607_21798_PermutationOrbits_bitPairs x y i = p}, by
    simpa using (Fintype.card_congr (Equiv.sigmaFiberEquiv (Papers_arxiv_2607_21798_PermutationOrbits_bitPairs x y)))⟩
theorem entryProfile_apply {n : ℕ} (x y : Fin n → Bool) (p : Bool × Bool) :
    (entryProfile x y).val p = (Finset.univ.filter fun i ↦ (x i, y i) = p).card := by
  change Fintype.card {i : Fin n // Papers_arxiv_2607_21798_PermutationOrbits_bitPairs x y i = p} = _
  exact Fintype.card_of_subtype _ (p := fun i ↦ Papers_arxiv_2607_21798_PermutationOrbits_bitPairs x y i = p) (by simp [Papers_arxiv_2607_21798_PermutationOrbits_bitPairs])
theorem entryProfile_eq_iff {n : ℕ} (x y z w : Fin n → Bool) :
    entryProfile x y = entryProfile z w ↔
      ∃ σ : Equiv.Perm (Fin n), x = z ∘ σ ∧ y = w ∘ σ := by
  classical
  constructor
  · intro h
    have he (p : Bool × Bool) : {i // Papers_arxiv_2607_21798_PermutationOrbits_bitPairs x y i = p} ≃ {i // Papers_arxiv_2607_21798_PermutationOrbits_bitPairs z w i = p} :=
      Fintype.equivOfCardEq (congrFun (congrArg Subtype.val h) p)
    exact ⟨Equiv.ofFiberEquiv he, funext (fun i ↦
      congrArg Prod.fst (Equiv.ofFiberEquiv_map he i).symm),
      funext (fun i ↦ congrArg Prod.snd (Equiv.ofFiberEquiv_map he i).symm)⟩
  · rintro ⟨σ, rfl, rfl⟩
    apply Subtype.ext
    funext p
    exact Fintype.card_congr (σ.subtypeEquiv (p := fun i ↦ Papers_arxiv_2607_21798_PermutationOrbits_bitPairs (z ∘ σ) (w ∘ σ) i = p)
      (q := fun i ↦ Papers_arxiv_2607_21798_PermutationOrbits_bitPairs z w i = p) (fun _ ↦ Iff.rfl))
theorem exists_entryProfile (n : ℕ) (c : EntryProfile n) :
    ∃ x y : Fin n → Bool, entryProfile x y = c := by
  classical
  let e : Fin n ≃ Σ p : Bool × Bool, Fin (c.val p) :=
    Fintype.equivOfCardEq (by simpa using c.property.symm)
  refine ⟨fun i ↦ (e i).1.1, fun i ↦ (e i).1.2, Subtype.ext (funext fun p ↦ ?_)⟩
  change Fintype.card {i : Fin n // (e i).1 = p} = c.val p
  have f : {i : Fin n // (e i).1 = p} ≃ Fin (c.val p) :=
    (e.subtypeEquiv (q := fun v ↦ v.1 = p) (fun _ ↦ Iff.rfl)).trans
      { toFun := fun v ↦ v.property ▸ v.val.2
        invFun := fun j ↦ ⟨⟨p, j⟩, rfl⟩
        left_inv := by rintro ⟨⟨p', j⟩, rfl⟩; rfl
        right_inv := fun _ ↦ rfl }
  simpa using Fintype.card_congr f
noncomputable def invariantProfileEquiv (n : ℕ) :
    (EntryProfile n → ℂ) ≃ₗ[ℂ] permutationInvariant n := by
  classical
  let F : (EntryProfile n → ℂ) →ₗ[ℂ] permutationInvariant n :=
    { toFun := fun f ↦ ⟨fun x y ↦ f (entryProfile x y), fun σ x y ↦
        congrArg f ((entryProfile_eq_iff _ _ _ _).mpr ⟨σ, rfl, rfl⟩)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g h
    funext c
    obtain ⟨x, y, rfl⟩ := exists_entryProfile n c
    exact congr_fun₂ (congrArg Subtype.val h) x y
  · intro X
    choose x y hxy using exists_entryProfile n
    refine ⟨fun c ↦ X.val (x c) (y c), Subtype.ext (Matrix.ext fun a b ↦ ?_)⟩
    obtain ⟨σ, h, h'⟩ := (entryProfile_eq_iff _ _ _ _).mp (hxy (entryProfile a b))
    change X.val (x (entryProfile a b)) (y (entryProfile a b)) = X.val a b
    rw [h, h']
    exact X.property σ a b
theorem invariantProfileEquiv_apply (n : ℕ) (f : EntryProfile n → ℂ) (x y : Fin n → Bool) :
    (invariantProfileEquiv n f).val x y = f (entryProfile x y) := rfl
def profileWeight {n : ℕ} (c : EntryProfile n) : ℤ :=
  (c.val (false, true) : ℤ) - c.val (true, false)
private theorem Papers_arxiv_2607_21798_PermutationOrbits_profile_sum {n : ℕ} (c : EntryProfile n) :
    c.val (false, false) + c.val (false, true) + c.val (true, false) + c.val (true, true) = n := by
  have h := c.property
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  omega
private def Papers_arxiv_2607_21798_PermutationOrbits_profileOfFour (a b c d : ℕ) : Bool × Bool → ℕ
  | (false, false) => a
  | (false, true) => b
  | (true, false) => c
  | (true, true) => d
private def Papers_arxiv_2607_21798_PermutationOrbits_weightProfileEquiv (n q : ℕ) :
    {c : EntryProfile n // profileWeight c = (q : ℤ)} ≃
      Σ r : Fin (n + 1), Fin (n + 1 - (q + 2 * (r : ℕ))) where
  toFun c := by
    let h := Papers_arxiv_2607_21798_PermutationOrbits_profile_sum c.val
    have hw := c.property
    dsimp only [profileWeight] at hw
    refine ⟨⟨c.val.val (true, false), by omega⟩, ⟨c.val.val (false, false), ?_⟩⟩
    change c.val.val (false, false) < n + 1 - (q + 2 * c.val.val (true, false))
    omega
  invFun rd := by
    let r := rd.1.val
    let a := rd.2.val
    have ha : a < n + 1 - (q + 2 * r) := rd.2.isLt
    refine ⟨⟨Papers_arxiv_2607_21798_PermutationOrbits_profileOfFour a (r + q) r (n - (a + 2 * r + q)), ?_⟩, ?_⟩
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Papers_arxiv_2607_21798_PermutationOrbits_profileOfFour]
      omega
    · simp [profileWeight, Papers_arxiv_2607_21798_PermutationOrbits_profileOfFour]
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    have hw := c.property
    dsimp only [profileWeight] at hw
    have hs := Papers_arxiv_2607_21798_PermutationOrbits_profile_sum c.val
    obtain ⟨i, j⟩ := p
    cases i <;> cases j <;> dsimp only [Papers_arxiv_2607_21798_PermutationOrbits_profileOfFour] <;> omega
  right_inv rd := by cases rd; rfl
theorem card_weight_profiles (n q : ℕ) :
    Nat.card {c : EntryProfile n // profileWeight c = (q : ℤ)} =
      ∑ r : Fin (n + 1), (n + 1 - (q + 2 * (r : ℕ))) := by
  rw [Nat.card_congr (Papers_arxiv_2607_21798_PermutationOrbits_weightProfileEquiv n q), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp
theorem card_weight_profiles_succ (n q : ℕ) :
    Nat.card {c : EntryProfile n // profileWeight c = (q : ℤ)} =
      Nat.card {c : EntryProfile n // profileWeight c = ((q + 1 : ℕ) : ℤ)} +
        (Finset.univ.filter fun r : Fin (n + 1) ↦ q + 2 * (r : ℕ) ≤ n).card := by
  have hcard : (Finset.univ.filter fun r : Fin (n + 1) ↦ q + 2 * (r : ℕ) ≤ n).card =
      ∑ r : Fin (n + 1), (if q + 2 * (r : ℕ) ≤ n then 1 else 0) := by simp
  rw [card_weight_profiles, card_weight_profiles, hcard, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> omega
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
theorem collectiveSpin_mem_permutationInvariant (n : ℕ) (a : Fin 3) :
    collectiveSpin n a ∈ permutationInvariant n := by
  rw [mem_permutationInvariant_iff]
  intro σ
  simp only [collectiveSpin, map_sum, sitePermutation_conj_siteSpin, Equiv.sum_comp σ]
theorem adjoint_preserves_permutations (n : ℕ) (a : Fin 3)
    {X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (h : X ∈ permutationInvariant n) :
    adjointAxis n a X ∈ permutationInvariant n := by
  have hJ := collectiveSpin_mem_permutationInvariant n a
  rw [mem_permutationInvariant_iff] at hJ h ⊢
  intro σ
  simp only [adjointAxis, spinAdjoint_apply, map_sub, map_mul, h, hJ]
noncomputable def invariantAxis (n : ℕ) (a : Fin 3) :
    Module.End ℂ (permutationInvariant n) :=
  (adjointAxis n a).restrict (fun _ h ↦ adjoint_preserves_permutations n a h)
theorem invariantSl2StarRep (n : ℕ) :
    IsSl2StarRep (invariantAxis n 2) (invariantAxis n 0 + Complex.I • invariantAxis n 1)
      (invariantAxis n 0 - Complex.I • invariantAxis n 1) := by
  let h := observableSl2StarRep n
  refine ⟨fun v w ↦ h.sz_isSymmetric v.val w.val, fun v w ↦ h.sp_adjoint_sm v.val w.val,
    ?_, ?_, ?_⟩
  · ext1 v
    exact Subtype.ext (DFunLike.congr_fun h.comm_sp_sm v.val)
  · ext1 v
    exact Subtype.ext (DFunLike.congr_fun h.comm_sz_sp v.val)
  · ext1 v
    exact Subtype.ext (DFunLike.congr_fun h.comm_sz_sm v.val)
private theorem count_down_eq_sum {n : ℕ} (x : Fin n → Bool) :
    (downCount x : ℤ) = ∑ i, if x i = true then (1 : ℤ) else 0 := by
  simp [downCount]
private theorem profile_weight_entry {n : ℕ} (x y : Fin n → Bool) :
    profileWeight (entryProfile x y) = (downCount y : ℤ) - downCount x := by
  have h (p : Bool × Bool) : ((entryProfile x y).val p : ℤ) =
      ∑ i, if (x i, y i) = p then (1 : ℤ) else 0 := by simp [entryProfile_apply]
  rw [profileWeight, h, h, count_down_eq_sum, count_down_eq_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases x i <;> cases y i <;> simp
theorem invariantAxis_z_apply (n : ℕ) (X : permutationInvariant n) (x y : Fin n → Bool) :
    (invariantAxis n 2 X).val x y = (profileWeight (entryProfile x y) : ℂ) * X.val x y := by
  change (spinAdjoint (collectiveSpin n 2) X.val) x y = _
  rw [spinAdjoint_apply, magnetization_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal,
    profile_weight_entry]
  push_cast
  ring
noncomputable abbrev invariantMagneticSpace (n : ℕ) (q : ℤ) :=
  Module.End.eigenspace ((2 : ℂ) • invariantAxis n 2) (2 * (q : ℂ))
private theorem magnetic_mem_iff {n : ℕ} {q : ℤ} (X : permutationInvariant n) :
    X ∈ invariantMagneticSpace n q ↔
      ∀ x y, profileWeight (entryProfile x y) ≠ q → X.val x y = 0 := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro he x y hne
    have hh := congr_fun₂ (congrArg Subtype.val he) x y
    change 2 * ((invariantAxis n 2 X).val x y) = 2 * (q : ℂ) * X.val x y at hh
    rw [invariantAxis_z_apply] at hh
    have h : ((profileWeight (entryProfile x y) : ℂ) - q) * X.val x y = 0 := by
      linear_combination hh / 2
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))
  · intro h
    apply Subtype.ext
    ext x y
    change 2 * ((invariantAxis n 2 X).val x y) = 2 * (q : ℂ) * X.val x y
    rw [invariantAxis_z_apply]
    by_cases he : profileWeight (entryProfile x y) = q
    · rw [he, mul_assoc]
    · simp [h x y he]
private noncomputable def weightOrbitMap (n : ℕ) (q : ℤ) :
    ({c : EntryProfile n // profileWeight c = q} → ℂ) →ₗ[ℂ] invariantMagneticSpace n q where
  toFun f := by
    classical
    let F (c : EntryProfile n) := if h : profileWeight c = q then f ⟨c, h⟩ else 0
    refine ⟨invariantProfileEquiv n F, (magnetic_mem_iff _).mpr ?_⟩
    intro x y h
    simp [invariantProfileEquiv_apply, F, h]
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    ext x y
    change (if h : profileWeight (entryProfile x y) = q then (f + g) ⟨_, h⟩ else 0) = _
    by_cases he : profileWeight (entryProfile x y) = q <;> simp [he, invariantProfileEquiv_apply]
  map_smul' c f := by
    apply Subtype.ext
    apply Subtype.ext
    ext x y
    change (if h : profileWeight (entryProfile x y) = q then (c • f) ⟨_, h⟩ else 0) = _
    by_cases he : profileWeight (entryProfile x y) = q <;> simp [he, invariantProfileEquiv_apply]
theorem finrank_invariantMagneticSpace (n : ℕ) (q : ℤ) :
    Module.finrank ℂ (invariantMagneticSpace n q) =
      Nat.card {c : EntryProfile n // profileWeight c = q} := by
  classical
  let W := {c : EntryProfile n // profileWeight c = q}
  let : Fintype W := Fintype.ofFinite W
  have hb : Function.Bijective (weightOrbitMap n q) := by
    constructor
    · intro f g he
      funext c
      obtain ⟨x, y, hxy⟩ := exists_entryProfile n c.val
      have h := congr_fun₂ (congrArg (fun v : invariantMagneticSpace n q ↦ v.val.val) he) x y
      change (if hh : profileWeight (entryProfile x y) = q then f ⟨_, hh⟩ else 0) =
        (if hh : profileWeight (entryProfile x y) = q then g ⟨_, hh⟩ else 0) at h
      simpa [hxy, c.property] using h
    · intro X
      let f := (invariantProfileEquiv n).symm X.val
      refine ⟨fun c ↦ f c.val, Subtype.ext (Subtype.ext (Matrix.ext fun x y ↦ ?_))⟩
      have he : f (entryProfile x y) = X.val.val x y := by
        exact (invariantProfileEquiv_apply n f x y).symm.trans
          (congr_fun₂ (congrArg Subtype.val ((invariantProfileEquiv n).apply_symm_apply X.val)) x y)
      change (if h : profileWeight (entryProfile x y) = q then f (entryProfile x y) else 0) = _
      by_cases hh : profileWeight (entryProfile x y) = q
      · simpa [hh] using he
      · simp [hh, (magnetic_mem_iff X.val).mp X.property x y hh]
  rw [← (LinearEquiv.ofBijective _ hb).finrank_eq]
  change Module.finrank ℂ (W → ℂ) = Nat.card W
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
noncomputable abbrev invariantTensorSector (n l : ℕ) (q : ℤ) :=
  sector (invariantAxis n 2) (invariantAxis n 0 + Complex.I • invariantAxis n 1)
    (invariantAxis n 0 - Complex.I • invariantAxis n 1) (2 * l) (2 * q)
private theorem count_rank_support (n : ℕ+) (l : ℕ) :
    (Finset.univ.filter fun r : Fin ((n : ℕ) + 1) ↦ l + 2 * (r : ℕ) ≤ n).card =
      Fintype.card {u : SpinLevel n // l ≤ twiceSectorSpin n u} := by
  let e : {r : Fin ((n : ℕ) + 1) // l + 2 * (r : ℕ) ≤ n} ≃
      {u : SpinLevel n // l ≤ twiceSectorSpin n u} :=
    { toFun := fun r ↦ ⟨⟨r.val.val, by have h := r.property; omega⟩, by
        have h := r.property
        have he := twiceSectorSpin_add n ⟨r.val.val, by omega⟩
        dsimp only at he
        omega⟩
      invFun := fun u ↦ ⟨⟨u.val.val, by have h := u.val.isLt; omega⟩, by
        change l + 2 * u.val.val ≤ (n : ℕ)
        have h := twiceSectorSpin_add n u.val
        have hl := u.property
        omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_subtype _).symm.trans (Fintype.card_congr e)
theorem finrank_invariantTensorSector_top (n : ℕ+) (l : ℕ) :
    Module.finrank ℂ (invariantTensorSector n l l) =
      Fintype.card {u : SpinLevel n // l ≤ twiceSectorSpin n u} := by
  have h := (invariantSl2StarRep n).finrank_sector_top_add_finrank_eigenspace (2 * l)
  have hp : (((2 * l : ℕ) : ℂ) + 2) = 2 * (((l + 1 : ℕ) : ℤ) : ℂ) := by push_cast; ring
  have hq : ((2 * l : ℕ) : ℂ) = 2 * ((l : ℤ) : ℂ) := by push_cast; rfl
  rw [hp, hq, finrank_invariantMagneticSpace, finrank_invariantMagneticSpace] at h
  have hd := card_weight_profiles_succ n l
  rw [count_rank_support] at hd
  dsimp only [invariantTensorSector]
  push_cast at h hd ⊢
  omega
theorem finrank_invariantTensorSector (n : ℕ+) (l : ℕ) (q : ℤ)
    (hq : -(l : ℤ) ≤ q) (hq' : q ≤ l) :
    Module.finrank ℂ (invariantTensorSector n l q) =
      Fintype.card {u : SpinLevel n // l ≤ twiceSectorSpin n u} := by
  have e := (invariantSl2StarRep n).ladderIsometry (2 * l) (2 * q) (2 * (l : ℤ))
    (by push_cast; omega) (by push_cast; omega) (by exact ⟨(l : ℤ) - q, by push_cast; ring⟩)
    (by push_cast; omega) (by push_cast; omega) (by exact ⟨0, by push_cast; ring⟩)
  exact e.toLinearEquiv.finrank_eq.trans (finrank_invariantTensorSector_top n l)
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
open Set
noncomputable def spinLogRatio (n β t : ℝ) : ℝ :=
  β * t / n + Real.log (n + 2 - t) - Real.log (n + 2 + t) +
    2 * (Real.log (t + 1) - Real.log (t - 1))
theorem hasDerivAt_spinLogRatio {n β t : ℝ} (hn : 0 < n) (ht : 1 < t) (htn : t ≤ n) :
    HasDerivAt (spinLogRatio n β)
      (β / n - 2 * (n + 2) / ((n + 2) ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1)) t := by
  have hp : 0 < n + 2 + t := by linarith
  have hm : 0 < n + 2 - t := by linarith
  have htp : 0 < t + 1 := by linarith
  have htm : 0 < t - 1 := by linarith
  have h := (((((hasDerivAt_id t).const_mul β).div_const n).add
    (((hasDerivAt_id t).const_sub (n + 2)).log hm.ne')).sub
    (((hasDerivAt_id t).const_add (n + 2)).log hp.ne')).add
    (((((hasDerivAt_id t).add_const 1).log htp.ne').sub
      (((hasDerivAt_id t).sub_const 1).log htm.ne')).const_mul 2)
  change HasDerivAt _ _ _ at h
  convert h using 1 <;> first | rfl | skip
  · simp only [id_eq, mul_one]
    rw [show (n + 2) ^ 2 - t ^ 2 = (n + 2 - t) * (n + 2 + t) by ring,
      show t ^ 2 - 1 = (t - 1) * (t + 1) by ring]
    field_simp
    ring
theorem deriv_spinLogRatio_le {n β t : ℝ} (hn : 16 ≤ n) (ht : 1 < t) (htn : t ≤ n) :
    deriv (spinLogRatio n β) t ≤ (β - 2) / n - 1 / (n * Real.sqrt n) := by
  have hn0 : 0 < n := by linarith
  have ht0 : 0 < t := by linarith
  let a := n + 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hta : t < a := by dsimp [a]; linarith
  have hden : 0 < a ^ 2 - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hta) (add_pos ha ht0)]
  have hdent : 0 < t ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < t + 1 by linarith)]
  have h₁ : 2 / a + 2 * t ^ 2 / a ^ 3 ≤ 2 * a / (a ^ 2 - t ^ 2) := by
    rw [le_div_iff₀ hden]
    field_simp
    nlinarith [sq_nonneg (t ^ 2)]
  have h₂ : 4 / t ^ 2 ≤ 4 / (t ^ 2 - 1) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  have ha' : a ^ 3 ≤ 8 * n ^ 3 := by
    have hle : a ≤ 2 * n := by dsimp [a]; linarith
    calc
      _ ≤ (2 * n) ^ 3 := pow_le_pow_left₀ ha.le hle 3
      _ = _ := by ring
  have h₃ : t ^ 2 / (4 * n ^ 3) ≤ 2 * t ^ 2 / a ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg t)]
  let u := Real.sqrt n
  have hu : 0 < u := Real.sqrt_pos.mpr hn0
  have hsq : u ^ 2 = n := Real.sq_sqrt hn0.le
  have hu4 : 4 ≤ u := by nlinarith
  have h₄ : 2 / (n * u) ≤ t ^ 2 / (4 * n ^ 3) + 4 / t ^ 2 := by
    rw [← hsq]
    field_simp
    nlinarith only [sq_nonneg (t ^ 2 - 4 * u ^ 3)]
  have h₅ : 2 / n - 1 / (n * u) ≤ 2 / a := by
    rw [sub_le_iff_le_add]
    field_simp
    dsimp only [a]
    nlinarith [sq_nonneg (u - 2)]
  rw [(hasDerivAt_spinLogRatio hn0 ht htn).deriv]
  change β / n - 2 * a / (a ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1) ≤ _
  rw [sub_div]
  change _ ≤ β / n - 2 / n - 1 / (n * u)
  linear_combination h₁ + h₂ + h₃ + h₄ + h₅
theorem log_spinProbability_sub_log (n : ℕ+) (β : ℝ) (v u : SpinLevel n)
    (hu : u.val = v.val + 1) :
    Real.log (spinProbability n β v) - Real.log (spinProbability n β u) =
      spinLogRatio n β (twiceSectorSpin n u + 2) := by
  let j := twiceSectorSpin n u
  let t : ℝ := j + 2
  let N : ℝ := n
  have hju := twiceSectorSpin_add n u
  have hjv := twiceSectorSpin_add n v
  have hj : twiceSectorSpin n v = j + 2 := by dsimp [j]; omega
  have hN : 2 * (v : ℕ) + (j + 2) = (n : ℕ) := by dsimp [j]; omega
  have hNr : (2 : ℝ) * (v : ℕ) + ((j : ℝ) + 2) = N := by dsimp only [N]; exact_mod_cast hN
  have ht : 1 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have htn : t ≤ N := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) v.val]
  let a : ℝ := spinSectorDimension (v.val + 1) j
  let b : ℝ := spinSectorDimension v.val (j + 2)
  have hp := spinProposal_balance v.val j
  change a * spinUpProposal (v.val + 1) j = b * spinDownProposal v.val (j + 2) at hp
  simp only [spinUpProposal, spinDownProposal, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hp
  have hel : a * ((N + 2 - t) * (t + 1) ^ 2) = b * ((N + 2 + t) * (t - 1) ^ 2) := by
    have h₁ : (j : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (j : ℝ) + 2 + 1 ≠ 0 := by positivity
    field_simp at hp
    rw [← hNr]
    dsimp only [t]
    linear_combination 2 * hp
  have hA : 0 < N + 2 - t := by linarith
  have hB : 0 < N + 2 + t := by linarith
  have hC : 0 < t + 1 := by linarith
  have hD : 0 < t - 1 := by linarith
  have ha : 0 < a := by dsimp [a]; exact_mod_cast spinSectorDimension_pos _ _
  have hb : 0 < b := by dsimp [b]; exact_mod_cast spinSectorDimension_pos _ _
  have hlog := congrArg Real.log hel
  rw [Real.log_mul ha.ne' (by positivity), Real.log_mul hb.ne' (by positivity),
    Real.log_mul hA.ne' (by positivity), Real.log_mul hB.ne' (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hz : 0 < ∑ i, spinGibbsWeight n β i :=
    Finset.sum_pos (fun i _ => spinGibbsWeight_pos n β i) Finset.univ_nonempty
  have hw := workingEnergy_spin_step n j
  unfold spinProbability
  rw [Real.log_div (spinGibbsWeight_pos n β v).ne' hz.ne',
    Real.log_div (spinGibbsWeight_pos n β u).ne' hz.ne']
  unfold spinGibbsWeight
  rw [hj, hu]
  change Real.log (b * Real.exp (-β * workingEnergy n (((j + 2 : ℕ) : ℝ) / 2))) - _ -
    (Real.log (a * Real.exp (-β * workingEnergy n ((j : ℝ) / 2))) - _) = spinLogRatio N β t
  rw [Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_mul ha.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  simp only [Nat.cast_add, Nat.cast_ofNat] at *
  unfold spinLogRatio
  have hmul : -β * workingEnergy n (((j : ℝ) + 2) / 2) + β * workingEnergy n ((j : ℝ) / 2) =
      β * t / N := by
    dsimp only [t, N]
    linear_combination -β * hw
  linarith only [hlog, hmul]
theorem spinLogRatio_step_le {n β t : ℝ} (hn : 16 ≤ n) (ht : 1 < t) (htn : t + 2 ≤ n) :
    spinLogRatio n β (t + 2) ≤ spinLogRatio n β t +
      2 * ((β - 2) / n - 1 / (n * Real.sqrt n)) := by
  have hh (y : ℝ) (hy : y ∈ Icc t (t + 2)) :=
    hasDerivAt_spinLogRatio (β := β) (by linarith : 0 < n)
      (ht.trans_le hy.1) (hy.2.trans htn)
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope (spinLogRatio n β) (by linarith : t < t + 2)
    (fun y hy => (hh y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hh y ⟨hy.1.le, hy.2.le⟩).differentiableAt.differentiableWithinAt)
  have hle := deriv_spinLogRatio_le (β := β) hn (ht.trans hc.1) (hc.2.le.trans htn)
  rw [he, show t + 2 - t = 2 by ring] at hle
  linarith only [hle]
theorem spinProbability_log_second_difference (n : ℕ+) (hn : 16 ≤ (n : ℕ)) (β : ℝ)
    (a b c : SpinLevel n) (hab : b.val = a.val + 1) (hbc : c.val = b.val + 1) :
    Real.log (spinProbability n β c) - Real.log (spinProbability n β b) ≤
      Real.log (spinProbability n β b) - Real.log (spinProbability n β a) +
        2 * ((β - 2) / n - 1 / ((n : ℝ) * Real.sqrt n)) := by
  have ha := twiceSectorSpin_add n a
  have hb := twiceSectorSpin_add n b
  have hc := twiceSectorSpin_add n c
  have h₁ : twiceSectorSpin n b = twiceSectorSpin n c + 2 := by omega
  have h₂ : twiceSectorSpin n c + 2 + 2 ≤ (n : ℕ) := by omega
  have h₃ : (1 : ℝ) < (twiceSectorSpin n c : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (twiceSectorSpin n c)]
  have h := spinLogRatio_step_le (β := β) (by exact_mod_cast hn : (16 : ℝ) ≤ n) h₃
    (by exact_mod_cast h₂)
  have hr := log_spinProbability_sub_log n β a b hab
  rw [h₁, Nat.cast_add, Nat.cast_ofNat] at hr
  linarith only [hr, log_spinProbability_sub_log n β b c hbc, h]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
open scoped Topology ContDiff
noncomputable def spinFreeEnergy (β x : ℝ) : ℝ :=
  -β / 4 * x ^ 2 - Real.binEntropy ((1 + x) / 2)
theorem continuous_spinFreeEnergy (β : ℝ) : Continuous (spinFreeEnergy β) := by
  unfold spinFreeEnergy
  fun_prop
private theorem spinFreeEnergy_deriv_log (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (spinFreeEnergy β)
      (-β / 2 * x + (Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
  have hplus : 0 < 1 + x := by linarith [hx.1]
  have hminus : 0 < 1 - x := by linarith [hx.2]
  have hp0 : (1 + x) / 2 ≠ 0 := by positivity
  have hp1 : (1 + x) / 2 ≠ 1 := by linarith
  have h := (((hasDerivAt_id x).pow 2).const_mul (-β / 4)).sub
    ((Real.hasDerivAt_binEntropy hp0 hp1).comp x (((hasDerivAt_id x).const_add 1).div_const 2))
  convert h using 1 <;> try rfl
  rw [show 1 - (1 + x) / 2 = (1 - x) / 2 by ring]
  rw [Real.log_div hplus.ne' (by norm_num), Real.log_div hminus.ne' (by norm_num)]
  simp
  ring
theorem deriv_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    deriv (spinFreeEnergy β) x = -β / 2 * x + Real.artanh x := by
  rw [(spinFreeEnergy_deriv_log β hx).deriv, Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩,
    Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  ring
private theorem spinFreeEnergy_deriv2_at (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (deriv (spinFreeEnergy β)) (-β / 2 + 1 / (1 - x ^ 2)) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hd : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hp hm]
  have h := ((hasDerivAt_id x).const_mul (-β / 2)).add
    (((((hasDerivAt_id x).const_add 1).log hp.ne').sub
      (((hasDerivAt_id x).const_sub 1).log hm.ne')).div_const 2)
  have heq : deriv (spinFreeEnergy β) =ᶠ[𝓝 x] fun y =>
      -β / 2 * y + (Real.log (1 + y) - Real.log (1 - y)) / 2 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (spinFreeEnergy_deriv_log β hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one]
    field_simp
    ring
theorem deriv2_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    iteratedDeriv 2 (spinFreeEnergy β) x = -β / 2 + 1 / (1 - x ^ 2) := by
  simpa [iteratedDeriv_succ] using (spinFreeEnergy_deriv2_at β hx).deriv
theorem strictMonoOn_curvature_spinFreeEnergy (β : ℝ) :
    StrictMonoOn (iteratedDeriv 2 (spinFreeEnergy β)) (Ico 0 1) := by
  intro x hx y hy hxy
  have hx' : x ∈ Ioo (-1) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ Ioo (-1) 1 := ⟨by linarith [hy.1], hy.2⟩
  rw [deriv2_spinFreeEnergy β hx', deriv2_spinFreeEnergy β hy']
  apply add_lt_add_right
  apply one_div_lt_one_div_of_lt
  · nlinarith [mul_pos (by linarith [hy.1] : 0 < 1 + y) (sub_pos.mpr hy.2)]
  · nlinarith [sq_lt_sq' (by linarith [hx.1]) hxy]
private theorem spinFreeEnergy_deriv_continuousOn (β : ℝ) :
    ContinuousOn (deriv (spinFreeEnergy β)) (Ico 0 1) := by
  intro y hy
  exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1], hy.2⟩).continuousAt.continuousWithinAt
theorem spinFreeEnergy_slope_trial {β : ℝ} (hβ : 0 < β) :
    0 < deriv (spinFreeEnergy β) (1 - Real.exp (-β)) := by
  have h : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < Real.exp (-β) := Real.exp_pos _
  have hx : 1 - Real.exp (-β) ∈ Ioo (-1) 1 := ⟨by linarith, by linarith⟩
  rw [(spinFreeEnergy_deriv_log β hx).deriv]
  rw [show 1 - (1 - Real.exp (-β)) = Real.exp (-β) by ring, Real.log_exp]
  have hl : 0 < Real.log (1 + (1 - Real.exp (-β))) := Real.log_pos (by linarith)
  nlinarith [mul_pos hβ hp]
private theorem spinFreeEnergy_low_temperature_data {β : ℝ} (hβ : 2 < β) :
    ∃ m ∈ Ioo 0 (1 - Real.exp (-β)),
      (deriv (spinFreeEnergy β) m = 0 ∧ 0 < iteratedDeriv 2 (spinFreeEnergy β) m ∧
        ∀ x ∈ Icc 0 1, x ≠ m → spinFreeEnergy β m < spinFreeEnergy β x) ∧
        (∃ a ∈ Ioo (0 : ℝ) 1, deriv (spinFreeEnergy β) a < 0 ∧
          0 < iteratedDeriv 2 (spinFreeEnergy β) a) ∧ Real.sqrt (1 - 2 / β) < m ∧
          ∀ x ∈ Ioo 0 m, deriv (spinFreeEnergy β) x < 0 := by
  let t := Real.sqrt (1 - 2 / β)
  let r := 1 - Real.exp (-β)
  let f := spinFreeEnergy β
  have hβp : 0 < β := by linarith
  have ha : 0 < 1 - 2 / β := sub_pos.mpr ((div_lt_one hβp).mpr hβ)
  have ht0 : 0 < t := Real.sqrt_pos.mpr ha
  have htsq : t ^ 2 = 1 - 2 / β := Real.sq_sqrt ha.le
  have ht1 : t < 1 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hβp]
  have hr0 : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hr1 : r < 1 := sub_lt_self _ (Real.exp_pos _)
  have ht : t ∈ Ico 0 1 := ⟨ht0.le, ht1⟩
  have hcurv : iteratedDeriv 2 f t = 0 := by
    rw [deriv2_spinFreeEnergy β ⟨by linarith, ht1⟩, htsq]
    field_simp
    ring
  have hD0 : deriv f 0 = 0 := by
    rw [deriv_spinFreeEnergy β ⟨by norm_num, by norm_num⟩]
    simp
  have hc := spinFreeEnergy_deriv_continuousOn β
  have hd_eq {x : ℝ} : deriv (deriv f) x = iteratedDeriv 2 f x := by
    simp [iteratedDeriv_succ]
  have hleft : StrictAntiOn (deriv f) (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono fun x hx => ⟨hx.1, hx.2.trans_lt ht1⟩)
    intro x hx
    rw [interior_Icc] at hx
    rw [hd_eq, ← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ⟨hx.1.le, hx.2.trans ht1⟩ ht hx.2
  have hright : StrictMonoOn (deriv f) (Ico t 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (hc.mono fun x hx => ⟨ht0.le.trans hx.1, hx.2⟩)
    intro x hx
    rw [interior_Ico] at hx
    rw [hd_eq, ← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨ht0.le.trans hx.1.le, hx.2⟩ hx.1
  have hDt : deriv f t < 0 := (hleft ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0).trans_eq hD0
  have hDr : 0 < deriv f r := spinFreeEnergy_slope_trial hβp
  have htr : t < r := by
    by_contra! hrt
    have := hleft ⟨le_rfl, ht0.le⟩ ⟨hr0.le, hrt⟩ hr0
    linarith
  have hct : ContinuousOn (deriv f) (Icc t r) :=
    hc.mono fun x hx => ⟨ht0.le.trans hx.1, hx.2.trans_lt hr1⟩
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc htr.le hct ⟨hDt.le, hDr.le⟩
  have htm : t < m := lt_of_le_of_ne hm.1 (fun h => by rw [← h] at hm0; linarith)
  have hmr : m < r := lt_of_le_of_ne hm.2 (fun h => by rw [h] at hm0; linarith)
  have hm1 := hmr.trans hr1
  have hmp := ht0.trans htm
  have hneg : StrictAntiOn f (Icc 0 m) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    by_cases hxt : x ≤ t
    · exact (hleft ⟨le_rfl, ht0.le⟩ ⟨hx.1.le, hxt⟩ hx.1).trans_eq hD0
    · exact (hright ⟨le_of_not_ge hxt, hx.2.trans hm1⟩ ⟨htm.le, hm1⟩ hx.2).trans_eq hm0
  have hpos : StrictMonoOn f (Icc m 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    exact hm0.symm.trans_lt (hright ⟨htm.le, hm1⟩ ⟨(htm.trans hx.1).le, hx.2⟩ hx.1)
  refine ⟨m, ⟨hmp, hmr⟩, ⟨hm0, ?_, ?_⟩, ?_, htm, ?_⟩
  · rw [← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨hmp.le, hm1⟩ htm
  · intro x hx hxm
    rcases lt_or_gt_of_ne hxm with hlt | hgt
    · exact hneg ⟨hx.1, hlt.le⟩ ⟨hmp.le, le_rfl⟩ hlt
    · exact hpos ⟨le_rfl, hm1.le⟩ ⟨hgt.le, hx.2⟩ hgt
  · obtain ⟨a, hta, ham⟩ := exists_between htm
    have ha0 := ht0.trans hta
    have ha1 := ham.trans hm1
    refine ⟨a, ⟨ha0, ha1⟩, ?_, ?_⟩
    · exact (hright ⟨hta.le, ha1⟩ ⟨htm.le, hm1⟩ ham).trans_eq hm0
    · rw [← hcurv]
      exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨ha0.le, ha1⟩ hta
  · intro x hx
    by_cases hxt : x ≤ t
    · exact (hleft ⟨le_rfl, ht0.le⟩ ⟨hx.1.le, hxt⟩ hx.1).trans_eq hD0
    · exact (hright ⟨le_of_not_ge hxt, hx.2.trans hm1⟩ ⟨htm.le, hm1⟩ hx.2).trans_eq hm0
private theorem spinFreeEnergy_slope_on_left {β a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hs : deriv (spinFreeEnergy β) a < 0) :
    ∃ d > 0, ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  have hcon : ConvexOn ℝ (Ico 0 1) (deriv (spinFreeEnergy β)) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _) (spinFreeEnergy_deriv_continuousOn β)
    · intro y hy
      rw [interior_Ico] at hy
      exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1], hy.2⟩).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ico]
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        (strictMonoOn_curvature_spinFreeEnergy β).monotoneOn.mono Ioo_subset_Ico_self
  have hzero : deriv (spinFreeEnergy β) 0 = 0 := by
    rw [deriv_spinFreeEnergy β ⟨by norm_num, by norm_num⟩]
    simp
  refine ⟨-deriv (spinFreeEnergy β) a / a, div_pos (neg_pos.mpr hs) ha.1, ?_⟩
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [hzero]
  have hh := hcon.secant_mono ⟨le_rfl, zero_lt_one⟩ ⟨hy.1, hy.2.trans_lt ha.2⟩
    ⟨ha.1.le, ha.2⟩ hy0.ne' ha.1.ne' hy.2
  rw [hzero, sub_zero, sub_zero, sub_zero, sub_zero, div_le_iff₀ hy0] at hh
  simpa [neg_div] using hh
theorem exists_spinFreeEnergy_drift_cut {β : ℝ} (hβ : 2 < β) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ d > 0, 0 < iteratedDeriv 2 (spinFreeEnergy β) a ∧
      ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  obtain ⟨_, _, _, ⟨a, ha, hs, hc⟩, _⟩ := spinFreeEnergy_low_temperature_data hβ
  obtain ⟨d, hd, h⟩ := spinFreeEnergy_slope_on_left ha hs
  exact ⟨a, ha, d, hd, hc, h⟩
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Set
theorem spinLogRatio_left {β n a d t : ℝ} (hβ : 0 ≤ β) (hn : 2 ≤ n) (ht : 1 < t)
    (ha : a < 1) (hd : 0 < d) (hcut : t / (n + 2) ≤ a)
    (hdrift : ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y) :
    min d 1 / Real.sqrt n ≤ spinLogRatio n β t := by
  let x := t / (n + 2)
  have hn0 : 0 < n := by linarith
  have hn2 : 0 < n + 2 := by linarith
  have ht0 : 0 < t := by linarith
  have hx0 : 0 < x := div_pos ht0 hn2
  have hx1 : x < 1 := hcut.trans_lt ha
  have htm : 0 < t - 1 := by linarith
  have htp : 0 < t + 1 := by linarith
  have htn : t < n + 2 := (div_lt_one hn2).mp hx1
  have hp : 0 < n + 2 + t := by linarith
  have hm : 0 < n + 2 - t := by linarith
  have hx : x ∈ Ioo (-1) 1 := ⟨by linarith, hx1⟩
  have hform : 2 * Real.artanh x = Real.log (n + 2 + t) - Real.log (n + 2 - t) := by
    rw [Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩]
    have he : (1 + x) / (1 - x) = (n + 2 + t) / (n + 2 - t) := by
      dsimp [x]
      field_simp
    rw [he, Real.log_div hp.ne' hm.ne']
    ring
  have hphys := hdrift x ⟨hx0.le, hcut⟩
  rw [deriv_spinFreeEnergy β hx] at hphys
  have htemp : β * x ≤ β * t / n := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ht0.le hn0 (by linarith)) hβ
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos htp htm)
  rw [Real.log_div htp.ne' htm.ne', inv_div] at hlog
  have hpoly : 2 / t ≤ 2 * (Real.log (t + 1) - Real.log (t - 1)) := by
    have hq : 1 / t ≤ 1 - (t - 1) / (t + 1) := by
      field_simp
      linarith
    linear_combination 2 * hq + 2 * hlog
  have hlarge : d * t / n ≤ 2 * d * x := by
    dsimp only [x]
    field_simp
    linarith only [hn]
  have hu : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have hsq := Real.sq_sqrt hn0.le
  have hscale : min d 1 / Real.sqrt n ≤ d * t / n + 2 / t := by
    rcases le_or_gt t (Real.sqrt n) with h | h
    · have hh : min d 1 / Real.sqrt n ≤ 1 / t :=
        div_le_div₀ (by norm_num) (min_le_right _ _) ht0 h
      linear_combination hh + (div_nonneg (mul_nonneg hd.le ht0.le) hn0.le) +
        (div_nonneg zero_le_one ht0.le)
    · have hh : min d 1 / Real.sqrt n ≤ d * t / n := by
        calc
          _ ≤ d / Real.sqrt n := div_le_div_of_nonneg_right (min_le_left _ _) hu.le
          _ = d * Real.sqrt n / n := by field_simp; nlinarith only [hsq]
          _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.le hd.le) hn0.le
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht0.le]
  unfold spinLogRatio
  linarith only [hscale, hlarge, hpoly, hphys, hform, htemp]
private theorem spinLogRatio_right_deriv {β n a t H : ℝ} (hn : 2 ≤ n)
    (ht : 1 < t) (htn : t ≤ n) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hcut : a ≤ t / (n + 2)) (hH : 0 < H) (hdef : β + H = 2 / (1 - a ^ 2))
    (hsize : 4 * β ≤ H * n) : deriv (spinLogRatio n β) t ≤ -H / (4 * n) := by
  have hn0 : 0 < n := by linarith
  let A := n + 2
  have hA : 0 < A := by dsimp [A]; linarith
  have htA : t < A := by dsimp [A]; linarith
  have ht0 : 0 < t := by linarith
  have hgap : 0 < 1 - a ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0 < 1 + a by linarith [ha.1])]
  have hmat : 0 < A ^ 2 - t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr htA) (add_pos hA ht0)]
  have hc : a * A ≤ t := (le_div_iff₀ hA).mp hcut
  have hmain : (β + H) / A ≤ 2 * A / (A ^ 2 - t ^ 2) := by
    rw [hdef, div_div, div_le_div_iff₀ (mul_pos hgap hA) hmat]
    nlinarith only [pow_le_pow_left₀ (mul_nonneg ha.1.le hA.le) hc 2]
  have hd : 0 < t ^ 2 - 1 := by
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < t + 1 by linarith)]
  have hbase : β / n - (β + H) / A ≤ -H / (4 * n) := by
    field_simp
    dsimp only [A]
    nlinarith only [hsize, mul_nonneg hH.le (sub_nonneg.mpr hn)]
  rw [(hasDerivAt_spinLogRatio hn0 ht htn).deriv]
  change β / n - 2 * A / (A ^ 2 - t ^ 2) - 4 / (t ^ 2 - 1) ≤ _
  linarith only [hbase, hmain, div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd.le]
theorem exists_low_temperature_logRatio_drift {β : ℝ} (hβ : 2 < β) :
    ∃ c > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ t : ℝ, 1 < t → t + 2 ≤ (n : ℝ) →
      c / Real.sqrt n ≤ spinLogRatio n β t ∨
        spinLogRatio n β (t + 2) ≤ spinLogRatio n β t - c / n := by
  obtain ⟨a, ha, d, hd, hcurv, hdrift⟩ := exists_spinFreeEnergy_drift_cut hβ
  have hβp : 0 < β := by linarith
  let H := 2 / (1 - a ^ 2) - β
  have hH : 0 < H := by
    dsimp [H]
    rw [deriv2_spinFreeEnergy β ⟨by linarith [ha.1], ha.2⟩] at hcurv
    linear_combination 2 * hcurv
  have hdef : β + H = 2 / (1 - a ^ 2) := by dsimp [H]; ring
  obtain ⟨K, hK⟩ := exists_nat_ge (4 * β / H)
  let c := min (min d 1) (H / 2)
  have hc : 0 < c := lt_min (lt_min hd zero_lt_one) (by positivity)
  refine ⟨c, hc, max 2 K, ?_⟩
  intro n hn t ht htn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hKn : (K : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hsize : 4 * β ≤ H * n := by
    have h := (div_le_iff₀ hH).mp (hK.trans hKn)
    linarith only [h]
  have hn0 : 0 < (n : ℝ) := by linarith
  by_cases hcut : t / (n + 2 : ℝ) ≤ a
  · exact Or.inl ((div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
      (spinLogRatio_left hβp.le hn2 ht ha.2 hd hcut hdrift))
  · right
    have hda (y : ℝ) (hy : y ∈ Icc t (t + 2)) :=
      hasDerivAt_spinLogRatio (β := β) hn0 (ht.trans_le hy.1) (hy.2.trans htn)
    obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope (spinLogRatio n β) (by linarith : t < t + 2)
      (fun z hz => (hda z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hda z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt)
    have hyc : a ≤ y / (n + 2 : ℝ) := (le_of_not_ge hcut).trans
      (div_le_div_of_nonneg_right hy.1.le (by positivity))
    have hle := spinLogRatio_right_deriv hn2 (ht.trans hy.1) (hy.2.le.trans htn)
      ha hyc hH hdef hsize
    rw [he, show t + 2 - t = 2 by ring] at hle
    have hch : c / (n : ℝ) ≤ (H / 2) / n :=
      div_le_div_of_nonneg_right (min_le_right _ _) hn0.le
    have hh : 2 * (-H / (4 * n)) = -((H / 2) / (n : ℝ)) := by ring
    linarith only [hle, hch, hh]
private theorem exists_noncritical_logRatio_drift {β : ℝ} (hβ : β ≠ 2) :
    ∃ c > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ t : ℝ, 1 < t → t + 2 ≤ (n : ℝ) →
      c / Real.sqrt n ≤ spinLogRatio n β t ∨
        spinLogRatio n β (t + 2) ≤ spinLogRatio n β t - c / n := by
  rcases lt_or_gt_of_ne hβ with h | h
  · refine ⟨2 * (2 - β), by linarith, 16, fun n hn t ht htn => Or.inr ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast n.pos
    have hh := spinLogRatio_step_le (β := β) (by exact_mod_cast hn : (16 : ℝ) ≤ n) ht htn
    have hz : 0 ≤ 1 / ((n : ℝ) * Real.sqrt n) := by positivity
    linear_combination hh + 2 * hz
  · exact exists_low_temperature_logRatio_drift h
noncomputable def spinCDFWidth (n : ℕ+) (β A : ℝ) : ℝ :=
  A * (n : ℝ) ^ (if β = 2 then 3 / 4 else 1 / 2 : ℝ)
theorem exists_spinProbability_drift (β : ℝ) :
    ∃ A > 0, ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) →
      let W := spinCDFWidth n β A
      1 ≤ W ∧ ∀ v u z : SpinLevel n, v.val = u.val + 1 → u.val = z.val + 1 →
        1 / W ≤ Real.log (spinProbability n β u) - Real.log (spinProbability n β v) ∨
        Real.log (spinProbability n β z) - Real.log (spinProbability n β u) ≤
          Real.log (spinProbability n β u) - Real.log (spinProbability n β v) - 1 / W ^ 2 := by
  by_cases hb : β = 2
  · subst β
    refine ⟨1, zero_lt_one, 16, fun n hn => ?_⟩
    let w := (n : ℝ) ^ (3 / 4 : ℝ)
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
    have he : spinCDFWidth n 2 1 = w := by simp [spinCDFWidth, w]
    have hsq : w ^ 2 = (n : ℝ) * Real.sqrt n := by
      dsimp only [w]
      rw [← Real.rpow_mul_natCast hn0.le, Real.sqrt_eq_rpow,
        show (3 / 4 : ℝ) * (2 : ℕ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hn0.ne']
      ring
    rw [he]
    refine ⟨Real.one_le_rpow hn1 (by norm_num), fun v u z hv hu => Or.inr ?_⟩
    have h := spinProbability_log_second_difference n hn 2 z u v hu hv
    have hpos : 0 ≤ 1 / ((n : ℝ) * Real.sqrt n) := by positivity
    rw [hsq]
    linear_combination h + hpos
  · obtain ⟨c, hc, N, hdrift⟩ := exists_noncritical_logRatio_drift hb
    let A := max 1 (1 / c)
    have hA : 1 ≤ A := le_max_left _ _
    have hA0 : 0 < A := zero_lt_one.trans_le hA
    have hAc : 1 ≤ c * A := by
      have := (div_le_iff₀ hc).mp (le_max_right 1 (1 / c))
      linarith only [this]
    have hAc2 : 1 ≤ c * A ^ 2 := by
      have hm : A ≤ A ^ 2 := by nlinarith [mul_nonneg hA0.le (sub_nonneg.mpr hA)]
      exact hAc.trans (mul_le_mul_of_nonneg_left hm hc.le)
    refine ⟨A, hA0, N, fun n hn => ?_⟩
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast n.pos
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
    let u := Real.sqrt (n : ℝ)
    have hu : 0 < u := Real.sqrt_pos.mpr hn0
    have hu1 : 1 ≤ u := (Real.one_le_sqrt).mpr hn1
    have hsq : u ^ 2 = n := Real.sq_sqrt hn0.le
    have he : spinCDFWidth n β A = A * u := by simp [spinCDFWidth, hb, u, Real.sqrt_eq_rpow]
    rw [he]
    refine ⟨one_le_mul_of_one_le_of_one_le hA hu1, fun v y z hv hy => ?_⟩
    have hvn := twiceSectorSpin_add n v
    have hyn := twiceSectorSpin_add n y
    have hzn := twiceSectorSpin_add n z
    let t : ℝ := twiceSectorSpin n v + 2
    have ht : 1 < t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) (twiceSectorSpin n v)]
    have htn : t + 2 ≤ n := by
      dsimp only [t]
      exact_mod_cast (show twiceSectorSpin n v + 2 + 2 ≤ (n : ℕ) by omega)
    have hj : twiceSectorSpin n y = twiceSectorSpin n v + 2 := by omega
    have hlog₁ := log_spinProbability_sub_log n β y v hv
    have hlog₂ := log_spinProbability_sub_log n β z y hy
    rw [hj, Nat.cast_add, Nat.cast_ofNat] at hlog₂
    rcases hdrift n hn t ht htn with hl | hr
    · left
      rw [hlog₁]
      refine le_trans ?_ hl
      change 1 / (A * u) ≤ c / u
      field_simp
      linarith only [hAc]
    · right
      rw [hlog₁, hlog₂]
      apply le_trans hr
      have hs : 1 / (A * u) ^ 2 ≤ c / n := by
        rw [mul_pow, hsq]
        field_simp
        linarith only [hAc2]
      linarith only [hs]
end
end Papers.arxiv_2607_21798
end
section
section
namespace PaperLib
open Finset Real
private theorem sum_range_le_of_eventual_ratio {f : ℕ → ℝ} {n A : ℕ} {W : ℝ}
    (hW : 0 ≤ W) (hf : ∀ k ≤ n, 0 ≤ f k) (hmono : ∀ k < n, f (k + 1) ≤ f k)
    (hratio : ∀ k < n, A ≤ k → (W + 1) * f (k + 1) ≤ W * f k) :
    ∑ k ∈ range (n + 1), f k ≤ (W + 1 + A) * f 0 := by
  suffices bound : ∀ r k : ℕ, k + r ≤ n →
      ∑ j ∈ range (r + 1), f (k + j) ≤ (W + 1 + (↑(A - k) : ℝ)) * f k by
    simpa using bound n 0 (by omega)
  intro r
  induction r with
  | zero =>
    intro k hk
    simp only [Nat.zero_add, sum_range_one, Nat.add_zero]
    have hfk := hf k (by omega)
    have hA : (0 : ℝ) ≤ ↑(A - k) := by positivity
    nlinarith [mul_nonneg hfk (add_nonneg hW hA)]
  | succ r ih =>
    intro k hk
    rw [sum_range_succ' _ (r + 1)]
    simp only [Nat.add_zero, ← Nat.add_assoc]
    have hb := ih (k + 1) (by omega)
    simp only [Nat.add_right_comm k 1] at hb
    apply (add_le_add_left hb (f k)).trans
    by_cases hAk : A ≤ k
    · simp only [Nat.sub_eq_zero_of_le hAk,
        Nat.sub_eq_zero_of_le (show A ≤ k + 1 by omega), Nat.cast_zero, add_zero]
      linarith [hratio k (by omega) hAk]
    · have hdiff : A - k = (A - (k + 1)) + 1 := by omega
      rw [hdiff, Nat.cast_add, Nat.cast_one]
      have hc : 0 ≤ W + 1 + (↑(A - (k + 1)) : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (hmono k (by omega)) hc]
private theorem sum_range_le_of_log_decay {f : ℕ → ℝ} {n : ℕ} {W : ℝ}
    (hW : 1 ≤ W) (hf : ∀ k ≤ n, 0 < f k)
    (hstart : 0 < n → 0 ≤ log (f 0) - log (f 1))
    (hstep : ∀ k, k + 1 < n → 0 ≤ log (f k) - log (f (k + 1)) →
      1 / W ≤ log (f (k + 1)) - log (f (k + 2)) ∨
      log (f k) - log (f (k + 1)) + 1 / W ^ 2 ≤ log (f (k + 1)) - log (f (k + 2))) :
    ∑ k ∈ range (n + 1), f k ≤ 4 * W * f 0 := by
  have hWp : 0 < W := by linarith
  let d (k : ℕ) := log (f k) - log (f (k + 1))
  have hd (k) (hk : k < n) : 1 / W ≤ d k ∨ (k : ℝ) / W ^ 2 ≤ d k := by
    induction k with
    | zero => exact Or.inr (by simpa [d] using hstart hk)
    | succ k ih =>
      obtain ha | ha := ih (by omega)
      · have hk0 : 0 ≤ d k := le_trans (by positivity) ha
        obtain hb | hb := hstep k hk hk0
        · exact Or.inl hb
        · exact Or.inl (by dsimp [d] at *; linarith [show 0 ≤ 1 / W ^ 2 by positivity])
      · have hk0 : 0 ≤ d k := le_trans (by positivity) ha
        obtain hb | hb := hstep k hk hk0
        · exact Or.inl hb
        · right
          rw [Nat.cast_succ, add_div]
          exact (add_le_add_left ha _).trans hb
  have hnonneg (k) (hk : k < n) : 0 ≤ d k := by
    obtain ha | ha := hd k hk <;> exact le_trans (by positivity) ha
  have hmono (k) (hk : k < n) : f (k + 1) ≤ f k :=
    (Real.log_le_log_iff (hf _ (by omega)) (hf _ (by omega))).mp (sub_nonneg.mp (hnonneg k hk))
  have hratio (k) (hk : k < n) (hA : ⌈W⌉₊ ≤ k) : (W + 1) * f (k + 1) ≤ W * f k := by
    have hWk : W ≤ k := (Nat.le_ceil W).trans (by exact_mod_cast hA)
    have hrate : 1 / W ≤ d k := by
      obtain ha | ha := hd k hk
      · exact ha
      · apply le_trans _ ha
        apply (le_div_iff₀ (by positivity : 0 < W ^ 2)).2
        rwa [pow_two, ← mul_assoc, one_div_mul_cancel hWp.ne', one_mul]
    have hr := (Real.add_one_le_exp (d k))
    have he : Real.exp (d k) = f k / f (k + 1) := by
      dsimp [d]
      rw [← Real.log_div (hf _ (by omega)).ne' (hf _ (by omega)).ne',
        Real.exp_log (div_pos (hf _ (by omega)) (hf _ (by omega)))]
    rw [he] at hr
    have hb := (le_div_iff₀ (hf (k + 1) (by omega))).mp ((add_le_add_left hrate 1).trans hr)
    have hc := mul_le_mul_of_nonneg_left hb hWp.le
    calc
      (W + 1) * f (k + 1) = W * ((1 / W + 1) * f (k + 1)) := by
        rw [← mul_assoc, mul_add, mul_one_div_cancel hWp.ne', mul_one, add_comm]
      _ ≤ W * f k := hc
  apply (sum_range_le_of_eventual_ratio hWp.le (fun k hk ↦ (hf k hk).le) hmono hratio).trans
  apply mul_le_mul_of_nonneg_right _ (hf 0 (by omega)).le
  linarith [Nat.ceil_lt_add_one hWp.le]
theorem min_sum_Icc_le_of_logSlope_drop {w : ℕ → ℝ} {m N : ℕ} {W : ℝ}
    (hW : 1 ≤ W) (hm : m ≤ N) (hw : ∀ i ≤ N, 0 < w i)
    (hdrop : ∀ i, i + 1 < N →
      1 / W ≤ log (w (i + 1)) - log (w i) ∨
      log (w (i + 2)) - log (w (i + 1)) ≤ log (w (i + 1)) - log (w i) - 1 / W ^ 2) :
    min (∑ i ∈ Icc 0 m, w i) (∑ i ∈ Icc m N, w i) ≤ 4 * W * w m := by
  have hWp : 0 < W := by linarith
  by_cases hmN : m = N
  · subst N
    apply (min_le_right ..).trans
    simp only [Icc_self, sum_singleton]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4 * W - 1) (hw m (by omega)).le]
  by_cases hdir : log (w (m + 1)) ≤ log (w m)
  · apply (min_le_right ..).trans
    have hr := sum_range_le_of_log_decay (f := fun k ↦ w (m + k)) (n := N - m) hW
      (fun k hk ↦ hw _ (by omega)) (fun _ ↦ by simpa using sub_nonneg.mpr hdir) (by
        intro k hk hs
        right
        obtain h | h := hdrop (m + k) (by omega)
        · exfalso
          simp only [Nat.add_assoc] at h
          linarith [show 0 < 1 / W by positivity]
        · simp only [Nat.add_assoc] at h
          linarith)
    have he : Icc m N = Ico m (N + 1) := by ext k; simp
    rw [he, sum_Ico_eq_sum_range, show N + 1 - m = N - m + 1 by omega]
    simpa using hr
  · apply (min_le_left ..).trans
    have hl := sum_range_le_of_log_decay (f := fun k ↦ w (m - k)) (n := m) hW
      (fun k _ ↦ hw _ (by omega)) (by
        intro hpos
        obtain h | h := hdrop (m - 1) (by omega)
        all_goals rw [show m - 1 + 1 = m by omega] at h
        · simp only [Nat.sub_zero]
          linarith [show 0 < 1 / W by positivity]
        · rw [show m - 1 + 2 = m + 1 by omega] at h
          simp only [Nat.sub_zero]
          linarith [show 0 ≤ 1 / W ^ 2 by positivity]) (by
        intro k hk _
        obtain h | h := hdrop (m - (k + 2)) (by omega)
        all_goals rw [show m - (k + 2) + 1 = m - (k + 1) by omega] at h
        · exact Or.inl h
        · rw [show m - (k + 2) + 2 = m - k by omega] at h
          exact Or.inr (by linarith))
    rw [← Nat.range_succ_eq_Icc_zero, ← sum_range_reflect w]
    simpa using hl
end PaperLib
end
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
theorem spinProbability_pos (n : ℕ+) (β : ℝ) (m : SpinLevel n) : 0 < spinProbability n β m :=
  div_pos (spinGibbsWeight_pos n β m)
    (sum_pos (fun i _ ↦ spinGibbsWeight_pos n β i) univ_nonempty)
def spinLevelFromBottom (n : ℕ+) (i : ℕ) : SpinLevel n :=
  ⟨(n : ℕ) / 2 - i, by omega⟩
private theorem spinCDF_of_drift {n : ℕ+} {β W : ℝ} (hW : 1 ≤ W)
    (hd : ∀ v u z : SpinLevel n, v.val = u.val + 1 → u.val = z.val + 1 →
      1 / W ≤ Real.log (spinProbability n β u) - Real.log (spinProbability n β v) ∨
      Real.log (spinProbability n β z) - Real.log (spinProbability n β u) ≤
        Real.log (spinProbability n β u) - Real.log (spinProbability n β v) - 1 / W ^ 2)
    (m : SpinLevel n) :
    min (∑ u ∈ Ici m, spinProbability n β u) (∑ u ∈ Iic m, spinProbability n β u) ≤
      4 * W * spinProbability n β m := by
  let N := (n : ℕ) / 2
  let j := N - m.val
  let w := fun i ↦ spinProbability n β (spinLevelFromBottom n i)
  have hm : m.val ≤ N := Nat.le_of_lt_succ m.isLt
  have h := PaperLib.min_sum_Icc_le_of_logSlope_drop (w := w) (N := N) hW
    (show j ≤ N from Nat.sub_le ..) (fun i _ ↦ spinProbability_pos ..) (by
      intro i hi
      apply hd
      all_goals dsimp [spinLevelFromBottom, N] at *; omega)
  have hleft : (∑ i ∈ Icc 0 j, w i) = ∑ u ∈ Ici m, spinProbability n β u := by
    apply sum_nbij' (spinLevelFromBottom n) (fun u : SpinLevel n ↦ N - u.val)
    · intro i hi
      simp only [mem_Icc] at hi
      apply mem_Ici.mpr
      change m.val ≤ N - i
      dsimp [j] at hi
      omega
    · intro u hu
      replace hu := mem_Ici.mp hu
      change m.val ≤ u.val at hu
      exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le_sub_left hu _⟩
    · intro i hi
      change N - (N - i) = i
      have := (mem_Icc.mp hi).2
      dsimp [j] at this
      omega
    · intro u _
      apply Fin.ext
      change N - (N - u.val) = u.val
      have hu : u.val ≤ N := Nat.le_of_lt_succ u.isLt
      omega
    · intro i _
      rfl
  have hright : (∑ i ∈ Icc j N, w i) = ∑ u ∈ Iic m, spinProbability n β u := by
    apply sum_nbij' (spinLevelFromBottom n) (fun u : SpinLevel n ↦ N - u.val)
    · intro i hi
      apply mem_Iic.mpr
      change N - i ≤ m.val
      have hh := (mem_Icc.mp hi).1
      dsimp [j] at hh
      omega
    · intro u hu
      replace hu := mem_Iic.mp hu
      change u.val ≤ m.val at hu
      exact mem_Icc.mpr ⟨Nat.sub_le_sub_left hu _, Nat.sub_le ..⟩
    · intro i hi
      change N - (N - i) = i
      have hh := (mem_Icc.mp hi).2
      omega
    · intro u _
      apply Fin.ext
      change N - (N - u.val) = u.val
      have hu : u.val ≤ N := Nat.le_of_lt_succ u.isLt
      omega
    · intro i _
      rfl
  have hm' : spinLevelFromBottom n j = m := by
    apply Fin.ext
    change N - (N - m.val) = m.val
    omega
  rw [hleft, hright] at h
  simpa only [w, hm'] using h
theorem spinProbability_cumulative_bound (β : ℝ) :
    ∃ C > 0, ∀ (n : ℕ+) (m : SpinLevel n),
      min (∑ u ∈ Ici m, spinProbability n β u) (∑ u ∈ Iic m, spinProbability n β u) ≤
        spinCDFWidth n β C * spinProbability n β m := by
  obtain ⟨A, hA, N, hd⟩ := exists_spinProbability_drift β
  let B (n : ℕ+) := ∑ u, 1 / spinProbability n β u
  have hB n : 0 ≤ B n := sum_nonneg fun _ _ ↦ (one_div_pos.mpr (spinProbability_pos ..)).le
  let S := ∑ k ∈ range N, B k.succPNat
  let C := 4 * A + S
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ hB _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun n m ↦ ?_⟩
  let p := spinProbability n β
  have hp := spinProbability_pos n β m
  let r : ℝ := if β = 2 then 3 / 4 else 1 / 2
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ (n : ℕ) from n.pos)
  have hr : 1 ≤ (n : ℝ) ^ r := Real.one_le_rpow hn₁ (by dsimp [r]; split <;> norm_num)
  by_cases hn : N ≤ (n : ℕ)
  · obtain ⟨hw, hdrop⟩ := hd n hn
    refine (spinCDF_of_drift hw hdrop m).trans ?_
    apply mul_le_mul_of_nonneg_right _ hp.le
    change 4 * (A * (n : ℝ) ^ r) ≤ C * (n : ℝ) ^ r
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS) (by positivity)
  · have hni := n.natPred_add_one
    have hk : n.natPred ∈ range N := mem_range.mpr (by omega)
    have hb := single_le_sum (fun k (_ : k ∈ range N) ↦ hB k.succPNat) hk
    rw [PNat.succPNat_natPred] at hb
    have hm := single_le_sum (fun u (_ : u ∈ univ) ↦
      (one_div_pos.mpr (spinProbability_pos n β u)).le) (mem_univ m)
    have hmc : 1 / (p m) ≤ C := by change _ ≤ B n at hm; dsimp [C]; linarith only [hm, hb, hA]
    have htot : (∑ u ∈ Ici m, p u) ≤ 1 := by
      rw [← spinProbability_sum n β]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ (spinProbability_pos ..).le)
    refine (min_le_left ..).trans (htot.trans ?_)
    change 1 ≤ (C * (n : ℝ) ^ r) * p m
    exact ((div_le_iff₀ hp).mp hmc).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hr) hp.le)
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
noncomputable def spinEdgeCapacity (n : ℕ+) (β : ℝ) (i : Fin ((n : ℕ) / 2)) : ℝ :=
  spinProbability n β i.castSucc * spinRate n β i.succ i.castSucc
theorem spinProbability_detailed_balance (n : ℕ+) (β : ℝ) (u v : SpinLevel n) :
    spinProbability n β u * spinRate n β v u = spinProbability n β v * spinRate n β u v := by
  unfold spinProbability
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, spinRate_detailed_balance]
theorem spinEdgeCapacity_lower {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+) (i : Fin ((n : ℕ) / 2)),
      c * n / spinCDFWidth n β 1 *
        min (∑ u ∈ Iic i.castSucc, spinProbability n β u)
          (∑ u ∈ Ici i.succ, spinProbability n β u) ≤
      spinEdgeCapacity n β i := by
  obtain ⟨C, hC, htail⟩ := spinProbability_cumulative_bound β
  refine ⟨Real.exp (-β) / (12 * C), by positivity, fun n i ↦ ?_⟩
  let p := spinProbability n β
  let m := i.castSucc
  let l := ∑ u ∈ Iic m, p u
  let r := ∑ u ∈ Ici i.succ, p u
  let w := spinCDFWidth n β 1
  have hw : 0 < w := by dsimp [w, spinCDFWidth]; positivity
  have hwC : spinCDFWidth n β C = C * w := by simp [spinCDFWidth, w]
  have hr : r ≤ ∑ u ∈ Ici m, p u := by
    apply sum_le_sum_of_subset_of_nonneg (Ici_subset_Ici.mpr (Fin.castSucc_le_succ i))
    exact fun j _ _ ↦ (spinProbability_pos n β j).le
  have hcut : min l r ≤ C * w * p m :=
    (min_comm l r).le.trans ((min_le_min_right _ hr).trans (hwC ▸ htail n m))
  have hscale : 0 ≤ Real.exp (-β) / (12 * C) * (n : ℝ) / w := by positivity
  calc
    _ ≤ Real.exp (-β) / (12 * C) * (n : ℝ) / w * (C * w * p m) :=
      mul_le_mul_of_nonneg_left hcut hscale
    _ = p m * ((n : ℝ) * Real.exp (-β) / 12) := by field_simp
    _ ≤ spinEdgeCapacity n β i :=
      mul_le_mul_of_nonneg_left (spinRate_down_lower n hβ _ _ rfl) (spinProbability_pos ..).le
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
private theorem sum_consecutive_pairs {N : ℕ} (f : Fin (N + 1) → Fin (N + 1) → ℝ) :
    (∑ u, ∑ v, if v.val = u.val + 1 then f u v else 0) =
      ∑ i : Fin N, f i.castSucc i.succ := by
  rw [Fin.sum_univ_castSucc]
  have hz : (∑ v : Fin (N + 1), if v.val = (Fin.last N).val + 1 then f (Fin.last N) v else 0) = 0 :=
    sum_eq_zero fun v _ ↦ if_neg (by have := v.isLt; simp only [Fin.val_last]; omega)
  rw [hz, add_zero]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single i.succ]
  · simp
  · intro j _ hj
    exact if_neg (fun h ↦ hj (Fin.ext h))
  · simp
theorem path_sum_adjacent {N : ℕ} (T : Fin (N + 1) → Fin (N + 1) → ℝ)
    (hT : ∀ u v, u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → T u v = 0) :
    (∑ u, ∑ v, T u v) = (∑ i : Fin N, T i.castSucc i.succ) + ∑ i : Fin N, T i.succ i.castSucc := by
  have hsplit (u v : Fin (N + 1)) : T u v =
      (if v.val = u.val + 1 then T u v else 0) + (if u.val = v.val + 1 then T u v else 0) := by
    by_cases h₁ : v.val = u.val + 1
    · have h₂ : u.val ≠ v.val + 1 := by omega
      rw [if_neg h₂, if_pos h₁, add_zero]
    by_cases h₂ : u.val = v.val + 1
    · rw [if_neg h₁, if_pos h₂, zero_add]
    simp only [if_neg h₁, if_neg h₂, add_zero, hT u v h₂ h₁]
  trans ∑ u, ∑ v, ((if v.val = u.val + 1 then T u v else 0) +
    (if u.val = v.val + 1 then T u v else 0))
  · exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ hsplit u v
  simp only [sum_add_distrib]
  rw [sum_consecutive_pairs, Finset.sum_comm (f := fun u v : Fin (N + 1) ↦
    if u.val = v.val + 1 then T u v else 0), sum_consecutive_pairs]
private def edgeIndicator {N : ℕ} (i : Fin N) (x : Fin (N + 1)) : ℝ :=
  if i.castSucc < x then 1 else 0
private theorem path_telescope {N : ℕ} (g : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    ∑ i, edgeIndicator i x * (g i.succ - g i.castSucc) = g x - g 0 := by
  induction x using Fin.induction with
  | zero => simp [edgeIndicator]
  | succ i ih =>
    have hstep (j : Fin N) : edgeIndicator j i.succ = edgeIndicator j i.castSucc +
        if j = i then 1 else 0 := by
      simp only [edgeIndicator, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
      rcases lt_trichotomy j i with h | rfl | h
      · simp [h, h.le, h.ne]
      · simp
      · simp [h.not_ge, h.not_gt, h.ne']
    simp_rw [hstep, add_mul, sum_add_distrib]
    rw [ih]
    simp [ite_mul]
private theorem path_partition {N : ℕ} (p : Fin (N + 1) → ℝ) (i : Fin N) :
    (∑ u ∈ Iic i.castSucc, p u) + (∑ u ∈ Ici i.succ, p u) = ∑ u, p u := by
  rw [← sum_union]
  · congr 1
    ext u
    simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
    change u.val ≤ i.val ∨ i.val + 1 ≤ u.val
    omega
  · apply disjoint_left.mpr
    intro u hl hr
    have h₁ := mem_Iic.mp hl
    have h₂ := mem_Ici.mp hr
    exact (not_le_of_gt Fin.castSucc_lt_succ) (h₂.trans h₁)
private theorem path_median {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hnorm : ∑ u, p u = 1) :
    ∃ m : Fin (N + 1), ∀ i : Fin N,
      (i.castSucc < m →
        ∑ u ∈ Iic i.castSucc, p u ≤ ∑ u ∈ Ici i.succ, p u) ∧
      (m ≤ i.castSucc →
        ∑ u ∈ Ici i.succ, p u ≤ ∑ u ∈ Iic i.castSucc, p u) := by
  classical
  let A := univ.filter fun x : Fin (N + 1) ↦ 1 / 2 ≤ ∑ u ∈ Iic x, p u
  have hlast : (Iic (Fin.last N)) = univ := by ext u; simp [Fin.le_last]
  have hA : A.Nonempty := ⟨Fin.last N, mem_filter.mpr ⟨mem_univ _, by rw [hlast, hnorm]; norm_num⟩⟩
  let m := A.min' hA
  have hm : 1 / 2 ≤ ∑ u ∈ Iic m, p u := (mem_filter.mp (A.min'_mem hA)).2
  refine ⟨m, fun i ↦ ?_⟩
  have hpart := (path_partition p i).trans hnorm
  constructor
  · intro hlt
    have hn : i.castSucc ∉ A := fun h ↦ hlt.not_ge (A.min'_le _ h)
    have hh : ∑ u ∈ Iic i.castSucc, p u < 1 / 2 :=
      lt_of_not_ge (fun h ↦ hn (mem_filter.mpr ⟨mem_univ _, h⟩))
    linarith
  · intro hle
    have hh := sum_le_sum_of_subset_of_nonneg (Iic_subset_Iic.mpr hle) (fun u _ _ ↦ hp u)
    linarith only [hh, hpart, hm]
private theorem path_anchored_sum {N : ℕ} (p g : Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    ∑ x, p x * (g x - g m) =
      ∑ i : Fin N, (∑ x, p x * (edgeIndicator i x - edgeIndicator i m)) *
        (g i.succ - g i.castSucc) := by
  calc
    _ = ∑ x, ∑ i : Fin N, p x * (edgeIndicator i x - edgeIndicator i m) *
        (g i.succ - g i.castSucc) := by
      apply sum_congr rfl
      intro x _
      simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, path_telescope]
      ring
    _ = _ := by rw [sum_comm]; simp only [sum_mul]
private theorem path_coefficient {N : ℕ} {p : Fin (N + 1) → ℝ} (hp : ∀ u, 0 ≤ p u)
    (hnorm : ∑ u, p u = 1) (m : Fin (N + 1)) (i : Fin N)
    (hm : (i.castSucc < m → ∑ u ∈ Iic i.castSucc, p u ≤ ∑ u ∈ Ici i.succ, p u) ∧
      (m ≤ i.castSucc → ∑ u ∈ Ici i.succ, p u ≤ ∑ u ∈ Iic i.castSucc, p u)) :
    |∑ x, p x * (edgeIndicator i x - edgeIndicator i m)| =
      min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) := by
  have hset : univ.filter (fun x : Fin (N + 1) ↦ i.castSucc < x) = Ici i.succ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_Ici]
    change i.val < x.val ↔ i.val + 1 ≤ x.val
    omega
  have hright : (∑ x, p x * edgeIndicator i x) = ∑ u ∈ Ici i.succ, p u := by
    simp only [edgeIndicator, mul_ite, mul_one, mul_zero, ← sum_filter, hset]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hright, hnorm]
  have hpart := (path_partition p i).trans hnorm
  rcases lt_or_ge i.castSucc m with h | h
  · rw [edgeIndicator, if_pos h, one_mul, min_eq_left (hm.1 h)]
    have hh := sum_nonneg (s := Iic i.castSucc) (fun u _ ↦ hp u)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [edgeIndicator, if_neg (not_lt_of_ge h), mul_zero, sub_zero,
      abs_of_nonneg (sum_nonneg fun u _ ↦ hp u), min_eq_right (hm.2 h)]
theorem path_dirichlet_cheeger {N : ℕ} (p : Fin (N + 1) → ℝ) (c : Fin N → ℝ)
    (hp : ∀ u, 0 ≤ p u) (hnorm : ∑ u, p u = 1) (hc : ∀ i, 0 ≤ c i)
    {Φ B : ℝ} (hΦ : 0 ≤ Φ) (hB : 0 ≤ B)
    (hcut : ∀ i : Fin N, Φ * min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) ≤ c i)
    (hdeg : ∀ u : Fin (N + 1),
      (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then c i else 0) ≤ B * p u)
    (f : Fin (N + 1) → ℝ) :
    Φ ^ 2 * (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤
      2 * B * ∑ i : Fin N, c i * (f i.succ - f i.castSucc) ^ 2 := by
  obtain ⟨m, hm⟩ := path_median hp hnorm
  let g := fun u ↦ f u - f m
  let S := ∑ u, p u * (g u) ^ 2
  let E := ∑ i : Fin N, c i * (f i.succ - f i.castSucc) ^ 2
  let K (i : Fin N) := ∑ x, p x * (edgeIndicator i x - edgeIndicator i m)
  let d (i : Fin N) := g i.succ - g i.castSucc
  let b (i : Fin N) := g i.succ + g i.castSucc
  have hS : 0 ≤ S := sum_nonneg fun u _ ↦ mul_nonneg (hp u) (sq_nonneg _)
  have hE : 0 ≤ E := sum_nonneg fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)
  have he : (∑ i, c i * (d i) ^ 2) = E := by
    dsimp [E, d, g]
    simp only [sub_sub_sub_cancel_right]
  have hrepr : S = ∑ i, K i * (d i * b i) := by
    have h := path_anchored_sum p (fun x ↦ (g x) ^ 2) m
    have h0 : g m = 0 := sub_self _
    have hadd (i : Fin N) : g i.succ ^ 2 - g i.castSucc ^ 2 = d i * b i := by
      dsimp [d, b]
      ring
    simpa only [h0, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero,
      hadd, S, K] using h
  have hL : Φ * S ≤ ∑ i, c i * |d i| * |b i| := by
    rw [hrepr, mul_sum]
    apply sum_le_sum
    intro i _
    have kk := (path_coefficient hp hnorm m i (hm i))
    have hi : Φ * |K i| ≤ c i := by dsimp only [K]; rw [kk]; exact hcut i
    calc
      _ ≤ Φ * |K i * (d i * b i)| := mul_le_mul_of_nonneg_left (le_abs_self _) hΦ
      _ = (Φ * |K i|) * (|d i| * |b i|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ c i * |d i| * |b i| := by
        rw [mul_assoc (c i)]
        exact mul_le_mul_of_nonneg_right hi (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsumB : (∑ i, c i * b i ^ 2) ≤ 2 * B * S := by
    have hpoint (i : Fin N) : b i ^ 2 ≤ 2 * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2) := by
      dsimp [b]
      nlinarith only [sq_nonneg (g i.succ - g i.castSucc)]
    have hid (i : Fin N) :
        (∑ u, (if u = i.castSucc ∨ u = i.succ then c i else 0) * (g u) ^ 2) =
          c i * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2) := by
      have hf (u : Fin (N + 1)) : (if u = i.castSucc ∨ u = i.succ then c i else 0) =
          (if u = i.castSucc then c i else 0) + (if u = i.succ then c i else 0) := by
        have hne : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
        by_cases hl : u = i.castSucc <;> by_cases hr : u = i.succ <;> simp_all
      simp only [hf, add_mul, ite_mul, zero_mul, sum_add_distrib]
      simp [mul_add]
    calc
      _ ≤ ∑ i, 2 * (c i * ((g i.castSucc) ^ 2 + (g i.succ) ^ 2)) := by
        apply sum_le_sum
        intro i _
        linarith only [mul_le_mul_of_nonneg_left (hpoint i) (hc i)]
      _ = 2 * ∑ u, (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then c i else 0) * (g u) ^ 2 := by
        rw [← mul_sum]
        simp_rw [← hid, sum_mul]
        rw [sum_comm]
      _ ≤ 2 * ∑ u, B * p u * (g u) ^ 2 := by
        gcongr with u
        exact hdeg u
      _ = _ := by dsimp only [S]; simp only [mul_assoc, mul_sum]
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin N))
    (r := fun i ↦ c i * |d i| * |b i|) (f := fun i ↦ c i * (d i) ^ 2)
    (g := fun i ↦ c i * (b i) ^ 2) (fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _))
    (fun i _ ↦ mul_nonneg (hc i) (sq_nonneg _)) (by
      intro i _
      apply le_of_eq
      rw [mul_pow, mul_pow, sq_abs, sq_abs]
      ring)
  rw [he] at hCS
  have hfin : Φ ^ 2 * S ≤ 2 * B * E := by
    rcases hS.eq_or_lt with hz | hz
    · rw [← hz, mul_zero]
      positivity
    apply le_of_mul_le_mul_right _ hz
    calc
      _ = (Φ * S) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hΦ hS) hL 2
      _ ≤ _ := hCS
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumB hE
      _ = _ := by ring
  have hvar : (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤ S := by
    let μ := ∑ v, p v * f v
    have hh (a : ℝ) : ∑ u, p u * (f u - a) ^ 2 =
        (∑ u, p u * (f u) ^ 2) - 2 * a * μ + a ^ 2 := by
      have heq (u) : p u * (f u - a) ^ 2 =
          p u * (f u) ^ 2 - (2 * a) * (p u * f u) + a ^ 2 * p u := by ring
      simp only [heq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hnorm, mul_one, μ]
    change (∑ u, p u * (f u - μ) ^ 2) ≤ ∑ u, p u * (f u - f m) ^ 2
    rw [hh, hh]
    nlinarith only [sq_nonneg (μ - f m)]
  exact (mul_le_mul_of_nonneg_left hvar (sq_nonneg Φ)).trans hfin
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
noncomputable def spinBackward (n : ℕ+) (β : ℝ) (f : SpinLevel n → ℝ)
    (u : SpinLevel n) : ℝ := ∑ v, spinRate n β v u * f v
noncomputable def spinChainVariance (n : ℕ+) (β : ℝ) (f : SpinLevel n → ℝ) : ℝ :=
  ∑ u, spinProbability n β u * (f u - ∑ v, spinProbability n β v * f v) ^ 2
noncomputable def spinChainEnergy (n : ℕ+) (β : ℝ) (f : SpinLevel n → ℝ) : ℝ :=
  ∑ i, spinEdgeCapacity n β i * (f i.succ - f i.castSucc) ^ 2
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
noncomputable def spinForwardDissipation (n : ℕ+) (β : ℝ) :
    Module.End ℝ (SpinLevel n → ℝ) :=
  (Matrix.of fun v u : SpinLevel n ↦ -spinRate n β v u).mulVecLin
def IsSpinChainGap (n : ℕ+) (β g : ℝ) : Prop :=
  IsLeast {r : ℝ | 0 < r ∧ (spinForwardDissipation n β).HasEigenvalue r} g
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
private theorem quadratic_selection {n : ℕ} {Q Y R : BitObs[n]} {s t : ℂ}
    (hY : Y * Q ^ 2 = (2 * t + 1 / 2) • (Y * Q) - (t ^ 2 - t / 2 - 3 / 16) • Y)
    (hR : Q ^ 2 * R = (2 * s + 1 / 2) • (Q * R) - (s ^ 2 - s / 2 - 3 / 16) • R) :
    ((t - s) * ((t - s) ^ 2 - 2 * (s + t))) • (Y * R) = 0 := by
  have l₀ := congrArg (fun B ↦ B * R) hY
  have r₀ := congrArg (fun B ↦ Y * B) hR
  have l₁ := congrArg (fun B ↦ B * Q * R) hY
  have r₁ := congrArg (fun B ↦ Y * Q * B) hR
  simp only [sq, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
    at l₀ r₀ l₁ r₁
  linear_combination (norm := module)
    (4 * (t - s)) • l₀ + (2 : ℂ) • (l₁ - r₁) +
      (t + s - 1 / 2 - 2 * (2 * t + 1 / 2)) • (l₀ - r₀)
private theorem local_selection_polynomial {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ) :
    let t : ℂ := (j : ℂ) / 2 * (j / 2 + 1)
    let s : ℂ := (k : ℂ) / 2 * (k / 2 + 1)
    ((t - s) * ((t - s) ^ 2 - 2 * (s + t))) •
      (spinProjector n j * siteSpin a i * spinProjector n k) = 0 := by
  intro t s
  let C := totalSpinSquared n
  let P := spinProjector n j
  let R := spinProjector n k
  let S := siteSpin a i
  have hp : P * C = t • P := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat] using spinProjector_mul_casimir n j
  have hr : C * R = s • R := by
    have h := congrArg Matrix.conjTranspose (spinProjector_mul_casimir n k)
    have hs : (spinProjector n k)ᴴ = spinProjector n k :=
      (spinProjector_isStarProjection n k).isSelfAdjoint
    simpa [Matrix.conjTranspose_mul, (totalSpinSquared_isHermitian n).eq, hs] using h
  obtain ⟨Q, hSQ, hCQ, hQ⟩ := exists_siteComplementCasimir i
  change Q ^ 2 = (2 : ℂ) • (C * Q) + (1 / 2 : ℂ) • Q - C ^ 2 +
    (1 / 2 : ℂ) • C + (3 / 16 : ℂ) • 1 at hQ
  change Commute C Q at hCQ
  have hS : Commute S Q := hSQ a
  have hl : P * Q ^ 2 = (2 * t + 1 / 2) • (P * Q) - (t ^ 2 - t / 2 - 3 / 16) • P := by
    rw [hQ]
    simp only [mul_add, mul_sub, Matrix.mul_smul, sq, ← mul_assoc, hp, Matrix.smul_mul, mul_one]
    module
  have hrl : Q ^ 2 * R = (2 * s + 1 / 2) • (Q * R) - (s ^ 2 - s / 2 - 3 / 16) • R := by
    rw [hQ, hCQ.eq]
    simp only [add_mul, sub_mul, Matrix.smul_mul, sq, mul_assoc, hr, Matrix.mul_smul, one_mul]
    module
  apply quadratic_selection (Q := Q) (Y := P * S) _ hrl
  calc
    _ = (P * Q ^ 2) * S := by rw [mul_assoc, (hS.pow_right 2).eq, ← mul_assoc]
    _ = _ := by rw [hl]; simp only [sub_mul, Matrix.smul_mul, mul_assoc, hS.eq]
theorem siteSpin_block_eq_zero_of_nonadjacent {n : ℕ} (i : Fin n) (a : Fin 3) (j k : ℕ)
    (h₀ : j ≠ k) (hup : j + 2 ≠ k) (hdown : k + 2 ≠ j) :
    spinProjector n j * siteSpin a i * spinProjector n k = 0 := by
  have h := local_selection_polynomial i a j k
  dsimp only at h
  have hd : (j : ℂ) - k ≠ 0 := by exact_mod_cast (show (j : ℤ) - k ≠ 0 by omega)
  have hm : (j : ℂ) - k - 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) - k - 2 ≠ 0 by omega)
  have hp : (j : ℂ) - k + 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) - k + 2 ≠ 0 by omega)
  have hs : (j : ℂ) + k ≠ 0 := by exact_mod_cast (show (j : ℤ) + k ≠ 0 by omega)
  have h₂ : (j : ℂ) + k + 2 ≠ 0 := by exact_mod_cast (show (j : ℤ) + k + 2 ≠ 0 by omega)
  have h₄ : (j : ℂ) + k + 4 ≠ 0 := by exact_mod_cast (show (j : ℤ) + k + 4 ≠ 0 by omega)
  apply (smul_eq_zero.mp h).resolve_left
  have hf : ((j : ℂ) - k) * (j + k + 2) * (j - k - 2) * (j - k + 2) *
      (j + k) * (j + k + 4) / 64 ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hd h₂) hm) hp) hs) h₄) (by norm_num)
  convert hf using 1
  ring_nf
theorem spinProjector_mul_twirl_eq_zero_of_nonadjacent (n j k : ℕ)
    (h₀ : j ≠ k) (hup : j + 2 ≠ k) (hdown : k + 2 ≠ j) :
    spinProjector n j * spinTwirl n (spinProjector n k) = 0 := by
  simp only [spinTwirl_apply, (siteSpin_isHermitian _ _).eq, Finset.mul_sum, ← mul_assoc,
    siteSpin_block_eq_zero_of_nonadjacent _ _ j k h₀ hup hdown, zero_mul, Finset.sum_const_zero]
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Sl2StarRep
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
private theorem spinProjector_casimir' (n j : ℕ) :
    spinProjector n j * totalSpinSquared n = casimirEigenvalue j • spinProjector n j := by
  simpa [casimirEigenvalue_def] using spinProjector_mul_casimir n j
private theorem spinProjector_casimir_sq (n j : ℕ) :
    spinProjector n j * totalSpinSquared n ^ 2 = casimirEigenvalue j ^ 2 • spinProjector n j := by
  rw [sq, ← mul_assoc, spinProjector_casimir', Matrix.smul_mul, spinProjector_casimir',
    smul_smul, sq]
private theorem radial_interpolation (n j k : ℕ) (hk : k ∈ doubledSpins n) (x y : ℂ)
    (hz : ∀ m, m ∈ doubledSpins n → m ≠ k → (j = m ∨ j + 2 = m ∨ m + 2 = j) →
      casimirEigenvalue m = x ∨ casimirEigenvalue m = y) :
    ((casimirEigenvalue k - x) * (casimirEigenvalue k - y)) •
      (spinProjector n j * spinTwirl n (spinProjector n k)) =
    (3 * n + (5 * n - 6) * casimirEigenvalue j +
      (3 * n / 4 - 4) * casimirEigenvalue j ^ 2 -
      (x + y) * (3 * n / 2 + (3 * n / 4 - 2) * casimirEigenvalue j) +
      x * y * (3 * n / 4)) • spinProjector n j := by
  let F : BitObs[n] := totalSpinSquared n ^ 2 - (x + y) • totalSpinSquared n + (x * y) • 1
  have hf : F = ∑ m ∈ doubledSpins n,
      ((casimirEigenvalue m - x) * (casimirEigenvalue m - y)) • spinProjector n m := by
    calc
      F = (∑ m ∈ doubledSpins n, spinProjector n m) * F := by rw [sum_spinProjectors, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        simp only [F, mul_add, mul_sub, Matrix.mul_smul, mul_one,
          spinProjector_casimir', spinProjector_casimir_sq]
        module
  have hrow : spinProjector n j * spinTwirl n F =
      ((casimirEigenvalue k - x) * (casimirEigenvalue k - y)) •
        (spinProjector n j * spinTwirl n (spinProjector n k)) := by
    rw [hf, map_sum, Finset.mul_sum, Finset.sum_eq_single_of_mem k hk, map_smul, Matrix.mul_smul]
    intro m hm hmk
    rw [map_smul, Matrix.mul_smul]
    by_cases h : j = m ∨ j + 2 = m ∨ m + 2 = j
    · rcases hz m hm hmk h with h | h <;> simp [h]
    · push Not at h
      rw [spinProjector_mul_twirl_eq_zero_of_nonadjacent n j m h.1 h.2.1 h.2.2, smul_zero]
  rw [← hrow]
  simp only [F, map_add, map_sub, map_smul, spinTwirl_one, spinTwirl_casimir,
    spinTwirl_casimir_sq, mul_add, mul_sub, Matrix.mul_smul, mul_one,
    spinProjector_casimir', spinProjector_casimir_sq]
  module
theorem spinProjector_mul_twirl_from_succ (n j : ℕ) (hk : j + 2 ∈ doubledSpins n) :
    spinProjector n j * spinTwirl n (spinProjector n (j + 2)) =
      (((j : ℂ) + 3) * (n - j) / (4 * (j + 1))) • spinProjector n j := by
  let x := ((j : ℂ) / 2 - 1) * (j / 2)
  let y := casimirEigenvalue j
  have h := radial_interpolation n j (j + 2) hk x y (by
    intro m _ hm hh
    rcases hh with rfl | rfl | rfl
    · exact Or.inr rfl
    · exact (hm rfl).elim
    · left
      simp [x, casimirEigenvalue_def]
      ring)
  have hd : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 1 ≠ 0 by omega)
  have h₂ : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 2 ≠ 0 by omega)
  have hc : (casimirEigenvalue (j + 2) - x) * (casimirEigenvalue (j + 2) - y) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd) h₂ using 1
    simp [x, y, casimirEigenvalue_def]
    ring
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hc
  rw [smul_sub, h, smul_smul]
  apply sub_eq_zero.mpr
  congr 1
  simp [x, y, casimirEigenvalue_def]
  field_simp
  ring
theorem spinProjector_mul_twirl_from_pred (n j : ℕ) (hk : j ∈ doubledSpins n) :
    spinProjector n (j + 2) * spinTwirl n (spinProjector n j) =
      (((j : ℂ) + 1) * (n + j + 4) / (4 * (j + 3))) • spinProjector n (j + 2) := by
  let x := casimirEigenvalue (j + 2)
  let y := casimirEigenvalue (j + 2 + 2)
  have h := radial_interpolation n (j + 2) j hk x y (by
    intro m _ hm hh
    rcases hh with rfl | rfl | he
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega)
  have hd : ((j : ℂ) + 3) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 3 ≠ 0 by omega)
  have h₂ : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 2 ≠ 0 by omega)
  have hc : (casimirEigenvalue j - x) * (casimirEigenvalue j - y) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hd) h₂ using 1
    simp [x, y, casimirEigenvalue_def]
    ring
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hc
  rw [smul_sub, h, smul_smul]
  apply sub_eq_zero.mpr
  congr 1
  simp [x, y, casimirEigenvalue_def]
  field_simp
  ring
theorem spinProjector_mul_twirl_self_pos (n j : ℕ) (hk : j ∈ doubledSpins n) (hj : 0 < j) :
    spinProjector n j * spinTwirl n (spinProjector n j) = (((n : ℂ) + 2) / 4) •
      spinProjector n j := by
  let x := ((j : ℂ) / 2 - 1) * (j / 2)
  let y := casimirEigenvalue (j + 2)
  have h := radial_interpolation n j j hk x y (by
    intro m _ hm hh
    rcases hh with rfl | rfl | rfl
    · exact (hm rfl).elim
    · exact Or.inr rfl
    · left
      simp [x, casimirEigenvalue_def]
      ring)
  have hd : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have h₂ : ((j : ℂ) + 2) ≠ 0 := by exact_mod_cast (show (j : ℤ) + 2 ≠ 0 by omega)
  have hc : (casimirEigenvalue j - x) * (casimirEigenvalue j - y) ≠ 0 := by
    convert neg_ne_zero.mpr (mul_ne_zero hd h₂) using 1
    simp [x, y, casimirEigenvalue_def]
    ring
  apply sub_eq_zero.mp
  apply (smul_eq_zero.mp ?_).resolve_left hc
  rw [smul_sub, h, smul_smul]
  apply sub_eq_zero.mpr
  congr 1
  simp [x, y, casimirEigenvalue_def]
  ring
theorem spinProjector_mul_twirl_self_zero (n : ℕ) (hk : 0 ∈ doubledSpins n) :
    spinProjector n 0 * spinTwirl n (spinProjector n 0) = 0 := by
  have h := radial_interpolation n 0 0 hk 2 2 (by
    intro m _ hm hh
    have : m = 2 := by omega
    subst m
    norm_num [casimirEigenvalue_def])
  norm_num [casimirEigenvalue_def] at h
  have hz : (3 : ℂ) * n - 4 * (3 * n / 2) + 4 * (3 * n / 4) = 0 := by ring
  rw [hz, zero_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
variable {ι d a : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] [Fintype a]
omit [DecidableEq d] in
theorem projector_component (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0) (J : Matrix d d ℂ) (ω : ℝ) (v : ι) :
    P v * sectorComponent E P J ω =
      ∑ u, if E v - E u = ω then P v * J * P u else 0 := by
  classical
  simp only [sectorComponent, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero,
    ← mul_assoc, hP, ite_mul, zero_mul]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
omit [DecidableEq d] in
private theorem component_gain (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0)
    (J : Matrix d d ℂ) (ω : ℝ) (v : ι) :
    let B := sectorComponent E P J ω
    Bᴴ * P v * B =
      ∑ u, if E v - E u = ω then P u * (Jᴴ * P v * J) * P u else 0 := by
  classical
  intro B
  have hpp (A : Matrix d d ℂ) : P v * (P v * A) = P v * A := by
    rw [← mul_assoc, hP, if_pos rfl]
  have heq : Bᴴ * P v * B = (P v * B)ᴴ * (P v * B) := by
    simp only [Matrix.conjTranspose_mul, hstar, mul_assoc, hpp]
  rw [heq]
  change (P v * sectorComponent E P J ω)ᴴ * (P v * sectorComponent E P J ω) = _
  rw [projector_component E P hP]
  by_cases hex : ∃ u, E v - E u = ω
  · obtain ⟨u, hu⟩ := hex
    have hi (k : ι) : E v - E k = ω ↔ k = u := by
      constructor
      · intro hk
        apply hinj
        linarith
      · rintro rfl
        exact hu
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_mul, hstar]
    simp only [mul_assoc, hpp]
  · push Not at hex
    simp [hex]
private theorem component_loss_right (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hsum : ∑ u, P u = 1) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0)
    (J : Matrix d d ℂ) (ω : ℝ) (k : ι) :
    let B := sectorComponent E P J ω
    Bᴴ * B * P k = ∑ v, if E v - E k = ω then P k * (Jᴴ * P v * J) * P k else 0 := by
  classical
  intro B
  have hB : Bᴴ * B = ∑ v, Bᴴ * P v * B := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
  rw [hB, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [show Bᴴ * P v * B = _ from component_gain E hinj P hstar hP J ω v, Finset.sum_mul,
    Finset.sum_eq_single k]
  · simp only [ite_mul, zero_mul, mul_assoc, hP, if_true]
  · intro b _ hbk
    simp only [ite_mul, zero_mul, mul_assoc, hP, if_neg hbk, mul_zero, ite_self]
  · simp
private theorem component_loss_left (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hsum : ∑ u, P u = 1) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0)
    (J : Matrix d d ℂ) (ω : ℝ) (k : ι) :
    let B := sectorComponent E P J ω
    P k * (Bᴴ * B) = ∑ v, if E v - E k = ω then P k * (Jᴴ * P v * J) * P k else 0 := by
  classical
  have h := congrArg Matrix.conjTranspose (component_loss_right E hinj P hsum hstar hP J ω k)
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_sum, apply_ite Matrix.conjTranspose,
    hstar, mul_assoc] using h
omit [DecidableEq ι] [Fintype d] [DecidableEq d] in
private theorem frequency_sum (E : ι → ℝ) (f : ι → ℝ)
    (hf : ∀ u, f u ∈ sectorFrequencies E) (w : ℝ → ℝ) (X : a → ι → Matrix d d ℂ) :
    ∑ ω ∈ sectorFrequencies E, w ω • ∑ q, ∑ u, (if f u = ω then X q u else 0) =
      ∑ u, w (f u) • ∑ q, X q u := by
  classical
  have hex (ω : ℝ) : w ω • ∑ q, ∑ u, (if f u = ω then X q u else 0) =
      ∑ u, if f u = ω then w ω • (∑ q, X q u) else 0 := by
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : f u = ω <;> simp [hu]
  simp_rw [hex]
  rw [Finset.sum_comm]
  simp [hf]
omit [DecidableEq d] in
private theorem component_gain_block (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0) (k : ι) (X : Matrix d d ℂ)
    (hL : P k * X = X) (hR : X * P k = X) (J : Matrix d d ℂ) (ω : ℝ) :
    let B := sectorComponent E P J ω
    Bᴴ * X * B = ∑ u, if E k - E u = ω then P u * (Jᴴ * X * J) * P u else 0 := by
  intro B
  have heq : Bᴴ * X * B = (P k * B)ᴴ * X * (P k * B) := by
    rw [Matrix.conjTranspose_mul, hstar, mul_assoc Bᴴ (P k) X, hL,
      ← mul_assoc (Bᴴ * X) (P k) B, mul_assoc Bᴴ X (P k), hR]
  rw [heq]
  change (P k * sectorComponent E P J ω)ᴴ * X * (P k * sectorComponent E P J ω) = _
  rw [projector_component E P hP]
  by_cases hex : ∃ u, E k - E u = ω
  · obtain ⟨u, hu⟩ := hex
    have hi (v : ι) : E k - E v = ω ↔ v = u := by
      constructor
      · intro hv
        apply hinj
        linarith
      · rintro rfl
        exact hu
    simp only [hi, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.conjTranspose_mul, hstar]
    simp only [mul_assoc, ← mul_assoc X (P k), hR, hL]
  · push Not at hex
    simp [hex]
theorem sectorDavies_block (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hsum : ∑ u, P u = 1) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0)
    (J : a → Matrix d d ℂ) (β : ℝ) (k : ι) (X : Matrix d d ℂ)
    (hL : P k * X = X) (hR : X * P k = X) (c : ι → ℝ)
    (hc : ∀ v, P k * (∑ q, (J q)ᴴ * P v * J q) * P k = c v • P k) :
    let w := fun ω ↦ min 1 (Real.exp (-β * ω))
    sectorDavies E P J β X =
      (∑ u, w (E k - E u) • (P u * (∑ q, (J q)ᴴ * X * J q) * P u)) -
        (∑ v, w (E v - E k) * c v) • X := by
  classical
  intro w
  let g := fun (q : a) (u : ι) ↦ P u * ((J q)ᴴ * X * J q) * P u
  let b := fun (q : a) (v : ι) ↦ P k * ((J q)ᴴ * P v * J q) * P k
  let d := fun (q : a) (v : ι) ↦ (1 / 2 : ℂ) • (b q v * X + X * b q v)
  have hb (ω : ℝ) (q : a) :
      let B := sectorComponent E P (J q) ω
      Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B)) =
        (∑ u, if E k - E u = ω then g q u else 0) -
          ∑ v, if E v - E k = ω then d q v else 0 := by
    intro B
    have hleft : Bᴴ * B * X = (Bᴴ * B * P k) * X := by rw [mul_assoc _ (P k), hL]
    have hright : X * (Bᴴ * B) = X * (P k * (Bᴴ * B)) := by rw [← mul_assoc X (P k), hR]
    rw [component_gain_block E hinj P hstar hP k X hL hR, hleft, hright,
      component_loss_right E hinj P hsum hstar hP, component_loss_left E hinj P hsum hstar hP]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp [d, b, *]
  have hbs (v) : ∑ q, b q v = c v • P k := by
    simpa only [Finset.mul_sum, Finset.sum_mul, b] using hc v
  have hds (v) : ∑ q, d q v = c v • X := by
    simp only [d, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hbs, Matrix.smul_mul, Matrix.mul_smul, hL, hR]
    module
  have hf (u v : ι) : E u - E v ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
  change (∑ ω ∈ sectorFrequencies E, w ω • _) = _
  simp only [hb, Finset.sum_sub_distrib, smul_sub]
  rw [frequency_sum E (fun u ↦ E k - E u) (hf k) w g,
    frequency_sum E (fun v ↦ E v - E k) (fun v ↦ hf v k) w d]
  simp only [hds, smul_smul, Finset.sum_smul, g, Finset.mul_sum, Finset.sum_mul]
theorem sectorDavies_projector (E : ι → ℝ) (hinj : Function.Injective E)
    (P : ι → Matrix d d ℂ) (hsum : ∑ u, P u = 1) (hstar : ∀ v, (P v)ᴴ = P v)
    (hP : ∀ v u, P v * P u = if v = u then P v else 0)
    (J : a → Matrix d d ℂ) (β : ℝ) (k : ι) :
    let G := fun u v ↦ P u * (∑ q, (J q)ᴴ * P v * J q) * P u
    let w := fun ω ↦ min 1 (Real.exp (-β * ω))
    sectorDavies E P J β (P k) =
      (∑ u, w (E k - E u) • G u k) - ∑ v, w (E v - E k) • G k v := by
  classical
  intro G w
  let g := fun (q : a) (u v : ι) ↦ P u * ((J q)ᴴ * P v * J q) * P u
  have hG (u v : ι) : ∑ q, g q u v = G u v := by
    simp only [g, G, Finset.mul_sum, Finset.sum_mul]
  have hb (ω : ℝ) (q : a) :
      let B := sectorComponent E P (J q) ω
      Bᴴ * P k * B - (1 / 2 : ℂ) • (Bᴴ * B * P k + P k * (Bᴴ * B)) =
        (∑ u, if E k - E u = ω then g q u k else 0) -
          ∑ v, if E v - E k = ω then g q k v else 0 := by
    dsimp only
    rw [component_gain E hinj P hstar hP, component_loss_right E hinj P hsum hstar hP,
      component_loss_left E hinj P hsum hstar hP]
    dsimp only [g]
    module
  have hfreq (u v : ι) : E u - E v ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
  change ∑ ω ∈ sectorFrequencies E, w ω • _ = _
  simp only [hb, Finset.sum_sub_distrib, smul_sub]
  rw [frequency_sum E (fun u ↦ E k - E u) (fun u ↦ hfreq k u) w (fun q u ↦ g q u k),
    frequency_sum E (fun v ↦ E v - E k) (fun v ↦ hfreq v k) w (fun q v ↦ g q k v)]
  simp only [hG]
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
noncomputable def spinLevelEnergy (n : ℕ+) (u : SpinLevel n) : ℝ :=
  workingEnergy n (twiceSectorSpin n u / 2)
theorem spinLevelEnergy_injective (n : ℕ+) : Function.Injective (spinLevelEnergy n) := by
  intro u v h
  let s : ℝ := twiceSectorSpin n u / 2
  let t : ℝ := twiceSectorSpin n v / 2
  change -(s * (s + 1)) / (n : ℕ) = -(t * (t + 1)) / (n : ℕ) at h
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have he := (div_left_inj' hn).mp h
  have hst : 0 < s + t + 1 := by dsimp [s, t]; positivity
  have hz : (s - t) * (s + t + 1) = 0 := by nlinarith only [he]
  have hsame := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hst.ne')
  have hj : twiceSectorSpin n u = twiceSectorSpin n v := by
    exact_mod_cast (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp hsame
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  apply Fin.ext
  omega
private theorem projector_resolution_at (n : ℕ+) (μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) μ =
      ∑ u : SpinLevel n, if spinLevelEnergy n u = μ then spinProjector n (twiceSectorSpin n u)
        else 0 := by
  classical
  rw [PaperLib.Matrix.eigenspaceProj_def, workingHamiltonian_cfc_resolution,
    sum_doubledSpins_eq_sum_levels]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : spinLevelEnergy n u = μ
  · simp [Set.indicator, spinLevelEnergy] at hu ⊢
    simp [hu]
  · simp [Set.indicator, spinLevelEnergy] at hu ⊢
    simp [hu]
theorem workingHamiltonian_eigenspaceProj_level (n : ℕ+) (u : SpinLevel n) :
    PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) (spinLevelEnergy n u) =
      spinProjector n (twiceSectorSpin n u) := by
  rw [projector_resolution_at]
  simp [(spinLevelEnergy_injective n).eq_iff]
theorem working_energy_mem_iff (n : ℕ+) (μ : ℝ) :
    μ ∈ energyLevels (workingHamiltonian n) (hamiltonians_isHermitian n).2 ↔
      ∃ u, spinLevelEnergy n u = μ := by
  let H := workingHamiltonian n
  have hH : H.IsHermitian := (hamiltonians_isHermitian n).2
  change μ ∈ (energyLevels H hH : Set ℝ) ↔ _
  rw [energyLevels_eq_spectrum]
  constructor
  · intro hμ
    by_contra! hnone
    have hz := projector_resolution_at n μ
    simp only [hnone, ite_false, Finset.sum_const_zero] at hz
    change PaperLib.Matrix.eigenspaceProj H μ = 0 at hz
    rw [PaperLib.Matrix.eigenspaceProj_def, ← cfc_zero ℝ H] at hz
    have he := cfc_eq_cfc_iff_eqOn (ha := hH.isSelfAdjoint)
      (hf := H.finite_real_spectrum.continuousOn _)
      (hg := H.finite_real_spectrum.continuousOn _) |>.mp hz
    simpa using he hμ
  · rintro ⟨u, rfl⟩
    by_contra hμ
    have hz := PaperLib.Matrix.eigenspaceProj_eq_zero_of_notMem_spectrum hμ
    change PaperLib.Matrix.eigenspaceProj (workingHamiltonian n) _ = 0 at hz
    rw [workingHamiltonian_eigenspaceProj_level] at hz
    have htrace := trace_spinProjector_level n u
    rw [hz, Matrix.trace_zero] at htrace
    have hpos := spinSectorDimension_pos u (twiceSectorSpin n u)
    exact (Nat.cast_ne_zero.mpr hpos.ne' : (spinSectorDimension u (twiceSectorSpin n u) : ℂ) ≠ 0)
      htrace.symm
noncomputable def spinLevelEnergyEquiv (n : ℕ+) :
    SpinLevel n ≃ energyLevels (workingHamiltonian n) (hamiltonians_isHermitian n).2 :=
  Equiv.ofBijective
    (fun u ↦ ⟨spinLevelEnergy n u, (working_energy_mem_iff n _).mpr ⟨u, rfl⟩⟩)
    ⟨fun _ _ h ↦ spinLevelEnergy_injective n (congrArg Subtype.val h), fun μ ↦ by
      obtain ⟨u, hu⟩ := (working_energy_mem_iff n μ.val).mp μ.property
      exact ⟨u, Subtype.ext hu⟩⟩
private theorem Papers_arxiv_2607_21798_SpinDaviesResolution_relabel_sectorDavies {ι κ d a : Type*} [Fintype ι] [Fintype κ] [Fintype d]
    [Fintype a] (e : ι ≃ κ) (E : κ → ℝ) (P : κ → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    sectorDavies E P J β X = sectorDavies (E ∘ e) (P ∘ e) J β X := by
  classical
  have hf : sectorFrequencies E = sectorFrequencies (E ∘ e) := by
    ext ω
    simp only [sectorFrequencies, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨(e.symm x, e.symm y), by simp⟩
    · rintro ⟨⟨x, y⟩, rfl⟩
      exact ⟨(e x, e y), rfl⟩
  have hc (ω : ℝ) (k : a) : sectorComponent E P (J k) ω =
      sectorComponent (E ∘ e) (P ∘ e) (J k) ω := by
    symm
    apply Fintype.sum_equiv (e.prodCongr e)
    intro p
    rfl
  simp only [sectorDavies, hf, hc]
theorem workingDavies_spin_resolution (n : ℕ+) (β : ℝ)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    workingDavies n β X = sectorDavies (spinLevelEnergy n)
      (fun u ↦ spinProjector n (twiceSectorSpin n u))
      (fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpin k.1 k.2) β X := by
  rw [workingDavies, daviesLinearMap_apply, hamiltonianDavies, Papers_arxiv_2607_21798_SpinDaviesResolution_relabel_sectorDavies
    (spinLevelEnergyEquiv n)]
  congr 1
  funext u
  exact workingHamiltonian_eigenspaceProj_level n u
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
noncomputable def spinLevelProjector (n : ℕ+) (u : SpinLevel n) :
    Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ :=
  spinProjector n (twiceSectorSpin n u)
theorem sum_spinLevelProjector (n : ℕ+) : ∑ u, spinLevelProjector n u = 1 := by
  rw [← sum_spinProjectors (n : ℕ), sum_doubledSpins_eq_sum_levels]
  rfl
theorem spinLevelProjector_mul (n : ℕ+) (u v : SpinLevel n) :
    spinLevelProjector n u * spinLevelProjector n v =
      if u = v then spinLevelProjector n u else 0 := by
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  have he : twiceSectorSpin n u = twiceSectorSpin n v ↔ u = v := by
    constructor
    · intro h
      apply Fin.ext
      omega
    · rintro rfl
      rfl
  simp [spinLevelProjector, spinProjector_mul, he]
private theorem doubled_mem (n : ℕ+) (v : SpinLevel n) :
    twiceSectorSpin n v ∈ doubledSpins n := by
  have h := twiceSectorSpin_add n v
  exact mem_doubledSpins.mpr ⟨by omega, ⟨v.val, by omega⟩⟩
theorem spinLevel_twirl_offdiag (n : ℕ+) {u v : SpinLevel n} (hne : v ≠ u) :
    spinLevelProjector n u * spinTwirl n (spinLevelProjector n v) =
      (if u.val = v.val + 1 then spinUpProposal u (twiceSectorSpin n u)
       else if v.val = u.val + 1 then spinDownProposal u (twiceSectorSpin n u) else 0) •
        spinLevelProjector n u := by
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  have hmem := doubled_mem n v
  have hsum : (n : ℕ) = 2 * u.val + twiceSectorSpin n u := hu.symm
  have hsum' : ((n : ℕ) : ℂ) = 2 * (u.val : ℂ) + (twiceSectorSpin n u : ℂ) := by
    exact_mod_cast hsum
  unfold spinLevelProjector
  by_cases hup : u.val = v.val + 1
  · have hj : twiceSectorSpin n v = twiceSectorSpin n u + 2 := by omega
    rw [if_pos hup, hj, spinProjector_mul_twirl_from_succ _ _ (hj ▸ hmem),
      ← Complex.coe_smul]
    congr 1
    simp only [spinUpProposal, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, hsum']
    field_simp
    ring
  rw [if_neg hup]
  by_cases hdown : v.val = u.val + 1
  · have hj : twiceSectorSpin n u = twiceSectorSpin n v + 2 := by omega
    rw [if_pos hdown, hj, spinProjector_mul_twirl_from_pred _ _ hmem, ← Complex.coe_smul]
    congr 1
    simp only [spinDownProposal, Nat.cast_add, Nat.cast_ofNat, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_natCast, hsum', hj]
    field_simp
    ring
  have hvu : v.val ≠ u.val := fun h ↦ hne (Fin.ext h)
  rw [if_neg hdown, zero_smul]
  apply spinProjector_mul_twirl_eq_zero_of_nonadjacent <;> omega
private theorem spinLevel_weighted_twirl (n : ℕ+) (β : ℝ) (v u : SpinLevel n) :
    let P := spinLevelProjector n
    let E := spinLevelEnergy n
    let w := spinAcceptance β
    w (E v - E u) • (P u * spinTwirl n (P v) * P u) =
      spinJumpRate n β v u • P u + if v = u then w 0 • (P u * spinTwirl n (P u) * P u)
        else 0 := by
  intro P E w
  by_cases h : v = u
  · subst v
    simp [spinJumpRate]
  rw [if_neg h, add_zero]
  change _ • (spinLevelProjector n u * spinTwirl n (spinLevelProjector n v) * _) = _
  rw [spinLevel_twirl_offdiag n h, Matrix.smul_mul, spinLevelProjector_mul, if_pos rfl,
    smul_smul]
  change _ • P u = (_ * _) • P u
  congr 1
  exact mul_comm _ _
theorem workingDavies_spinLevelProjector (n : ℕ+) (β : ℝ) (v : SpinLevel n) :
    workingDavies n β (spinLevelProjector n v) =
      ∑ u, spinRate n β v u • spinLevelProjector n u := by
  classical
  let P := spinLevelProjector n
  let E := spinLevelEnergy n
  let J := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpin k.1 k.2
  have hstar (u : SpinLevel n) : (P u)ᴴ = P u :=
    (spinProjector_isStarProjection n _).isSelfAdjoint
  have htw (u : SpinLevel n) : ∑ q, (J q)ᴴ * P u * J q = spinTwirl n (P u) := by
    rw [spinTwirl_apply, Fintype.sum_prod_type, Finset.sum_comm]
  rw [workingDavies_spin_resolution]
  change sectorDavies E P J β (P v) = _
  rw [sectorDavies_projector E (spinLevelEnergy_injective n) P (sum_spinLevelProjector n) hstar
    (spinLevelProjector_mul n)]
  simp only [htw]
  change (∑ u, spinAcceptance β (E v - E u) • (P u * spinTwirl n (P v) * P u)) -
    (∑ k, spinAcceptance β (E k - E v) • (P v * spinTwirl n (P k) * P v)) = _
  simp only [P, E, spinLevel_weighted_twirl, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, spinRate, sub_smul, ite_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_smul]
  abel
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
section
open Matrix Finset
local notation "Obs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
noncomputable def spinRadialSpace (n : ℕ+) : Submodule ℂ Obs[(n : ℕ)] :=
  Submodule.span ℂ (Set.range (spinLevelProjector n))
private noncomputable def complexSpinBackward (n : ℕ+) (β : ℝ) (f : SpinLevel n → ℂ)
    (u : SpinLevel n) : ℂ := ∑ v, (spinRate n β v u : ℂ) * f v
private theorem workingDavies_radial_combination (n : ℕ+) (β : ℝ) (f : SpinLevel n → ℂ) :
    workingDavies n β (Fintype.linearCombination ℂ (spinLevelProjector n) f) =
      Fintype.linearCombination ℂ (spinLevelProjector n) (complexSpinBackward n β f) := by
  simp only [Fintype.linearCombination_apply, map_sum, map_smul, workingDavies_spinLevelProjector,
    Finset.smul_sum, complexSpinBackward, Finset.sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [← Complex.coe_smul, smul_smul, mul_comm]
theorem workingDavies_radial_invariant (n : ℕ+) (β : ℝ) (X : Obs[(n : ℕ)])
    (hX : X ∈ spinRadialSpace n) : workingDavies n β X ∈ spinRadialSpace n := by
  rw [spinRadialSpace, ← Fintype.range_linearCombination] at hX ⊢
  obtain ⟨f, rfl⟩ := hX
  exact ⟨_, (workingDavies_radial_combination n β f).symm⟩
noncomputable def radialDavies (n : ℕ+) (β : ℝ) : Module.End ℂ (spinRadialSpace n) :=
  (workingDavies n β).restrict (workingDavies_radial_invariant n β)
end
end Papers.arxiv_2607_21798
end
section
section
namespace Matrix
variable {R : Type*} [CommRing R]
end Matrix
end
end
section
section
namespace Matrix.specialUnitaryGroup
variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [CommRing α] [StarRing α]
end Matrix.specialUnitaryGroup
end
end
section
section
namespace SU2
open Matrix Complex TauCeti TauCeti.SU2
open scoped Matrix.Norms.Operator
private lemma pauli_zero_eq : pauli (Pi.single 0 1) =
    Matrix.of fun | 0, 0 => (0 : ℂ) | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]
private lemma pauli_one_eq : pauli (Pi.single 1 1) =
    Matrix.of fun | 0, 0 => (0 : ℂ) | 0, 1 => -Complex.I | 1, 0 => Complex.I | 1, 1 => 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]
private lemma pauli_two_eq : pauli (Pi.single 2 1) =
    Matrix.of fun | 0, 0 => (1 : ℂ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli_apply]
private lemma exp_mul_I_ofReal (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  have h := Complex.exp_mul_I (x : ℂ)
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  linear_combination h
private lemma sqrt_two_sq_c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num)
noncomputable def rotZ (θ : ℝ) : SU2 := torusExp (-(θ / 2))
theorem rotZ_def (θ : ℝ) : rotZ θ = torusExp (-(θ / 2)) := (rfl)
@[simp, grind =]
theorem coe_rotZ (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (-((θ : ℂ) * Complex.I / 2)),
        Complex.exp ((θ : ℂ) * Complex.I / 2)] := by
  rw [rotZ_def, coe_torusExp]; congr 1; ext i; fin_cases i <;> simp <;> ring_nf
theorem coe_rotZ_eq_pauli (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.cos (θ / 2) : ℂ) • 1 -
        (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauli (Pi.single 2 1) := by
  have h0 : Complex.exp (-((θ : ℂ) * Complex.I / 2)) =
      (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show -((θ : ℂ) * Complex.I / 2) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_mul_I_ofReal, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have h1 : Complex.exp ((θ : ℂ) * Complex.I / 2) =
      (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [show (θ : ℂ) * Complex.I / 2 = ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_mul_I_ofReal]
  rw [coe_rotZ, pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
private lemma coe_rotZ_eq_of (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ) | 0, 1 => 0
      | 1, 0 => 0 | 1, 1 => (Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rw [coe_rotZ_eq_pauli, pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp]
theorem rotZ_neg (θ : ℝ) : rotZ (-θ) = (rotZ θ)⁻¹ := by
  rw [rotZ_def, rotZ_def, neg_div, neg_neg, ← torusExp_neg, neg_neg]
private noncomputable def rotXMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
  | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -(Complex.I * (Real.sin (θ / 2) : ℂ))
  | 1, 0 => -(Complex.I * (Real.sin (θ / 2) : ℂ)) | 1, 1 => (Real.cos (θ / 2) : ℂ)
private theorem rotXMat_mem (θ : ℝ) : rotXMat θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rotXMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.of_apply, Matrix.one_apply, Fin.mk_zero, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal] <;>
      first | linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq | ring
  · rw [Matrix.det_fin_two]; simp only [rotXMat, Matrix.of_apply]
    linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
noncomputable def rotX (θ : ℝ) : SU2 := ⟨rotXMat θ, rotXMat_mem θ⟩
@[simp, grind =]
theorem coe_rotX (θ : ℝ) :
    (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -(Complex.I * (Real.sin (θ / 2) : ℂ))
      | 1, 0 => -(Complex.I * (Real.sin (θ / 2) : ℂ)) | 1, 1 => (Real.cos (θ / 2) : ℂ) := (rfl)
private noncomputable def rotYMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun
  | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -((Real.sin (θ / 2) : ℂ))
  | 1, 0 => (Real.sin (θ / 2) : ℂ)   | 1, 1 => (Real.cos (θ / 2) : ℂ)
private theorem rotYMat_mem (θ : ℝ) : rotYMat θ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rotYMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Matrix.of_apply, Matrix.one_apply, Fin.mk_zero, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        Complex.star_def, map_neg, Complex.conj_ofReal] <;>
      first | linear_combination hcs | ring
  · rw [Matrix.det_fin_two]; simp only [rotYMat, Matrix.of_apply]; linear_combination hcs
noncomputable def rotY (θ : ℝ) : SU2 := ⟨rotYMat θ, rotYMat_mem θ⟩
@[simp, grind =]
theorem coe_rotY (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of fun
      | 0, 0 => (Real.cos (θ / 2) : ℂ) | 0, 1 => -((Real.sin (θ / 2) : ℂ))
      | 1, 0 => (Real.sin (θ / 2) : ℂ)   | 1, 1 => (Real.cos (θ / 2) : ℂ) := (rfl)
@[simp]
theorem rotY_zero : rotY 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp]
theorem rotY_add (θ₁ θ₂ : ℝ) : rotY (θ₁ + θ₂) = rotY θ₁ * rotY θ₂ := by
  apply Subtype.ext
  have hc : (Real.cos ((θ₁ + θ₂) / 2) : ℂ) = (Real.cos (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) -
      Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    exact_mod_cast (by rw [add_div, Real.cos_add] : Real.cos ((θ₁ + θ₂) / 2) = _)
  have hs : (Real.sin ((θ₁ + θ₂) / 2) : ℂ) = (Real.sin (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) +
      Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    exact_mod_cast (by rw [add_div, Real.sin_add] : Real.sin ((θ₁ + θ₂) / 2) = _)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Submonoid.coe_mul, coe_rotY, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, hc, hs] <;> ring
@[simp]
theorem rotY_neg (θ : ℝ) : rotY (-θ) = (rotY θ)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rotY_add, neg_add_cancel, rotY_zero])
private lemma coe_rotY_pi_div_two :
    (rotY (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => (1 : ℂ) | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 1) := by
  rw [coe_rotY, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma coe_rotY_neg_pi_div_two :
    (rotY (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => (1 : ℂ) | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 1) := by
  rw [coe_rotY, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma coe_rotZ_pi_div_two :
    (rotZ (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 - Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 + Complex.I) := by
  rw [coe_rotZ_eq_of, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
private lemma coe_rotZ_neg_pi_div_two :
    (rotZ (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) = ((Real.sqrt 2 : ℂ) / 2) •
      (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => 1 + Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 - Complex.I) := by
  rw [coe_rotZ_eq_of, show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
private lemma su2_isUnit_coe (g : SU2) : IsUnit (g : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨⟨(g : Matrix (Fin 2) (Fin 2) ℂ), ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ),
    by rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one],
    by rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]⟩, rfl⟩
private lemma su2_coe_inv_eq (g : SU2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = ((g⁻¹ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) :=
  Matrix.inv_eq_right_inv (by rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one])
theorem rotY_pi_div_two_conj_rotZ (θ : ℝ) :
    rotY (Real.pi / 2) * rotZ θ * (rotY (Real.pi / 2))⁻¹ = rotX θ := by
  rw [← rotY_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotY_pi_div_two, coe_rotY_neg_pi_div_two,
    coe_rotZ_eq_of, coe_rotX]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul] <;>
    ring_nf <;> simp [sqrt_two_sq_c] <;> ring
theorem rotZ_pi_div_two_conj_rotX (θ : ℝ) :
    rotZ (Real.pi / 2) * rotX θ * (rotZ (Real.pi / 2))⁻¹ = rotY θ := by
  rw [← rotZ_neg]; apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotZ_pi_div_two, coe_rotZ_neg_pi_div_two,
    coe_rotX, coe_rotY]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Fin.isValue, smul_eq_mul] <;>
    ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq, hI3] <;> ring
theorem coe_rotZ_eq_exp (θ : ℝ) :
    (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 2 1)) := by
  have hsmul : (-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 2 1) =
      Matrix.diagonal ![-((θ : ℂ) * Complex.I / 2), (θ : ℂ) * Complex.I / 2] := by
    rw [pauli_two_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hsmul, Matrix.exp_diagonal, coe_rotZ]
  congr 1; ext i; fin_cases i <;> simp [Complex.exp_eq_exp_ℂ]
theorem coe_rotX_eq_exp (θ : ℝ) :
    (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 0 1)) := by
  let y := (rotY (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hpauli : pauli (Pi.single 0 1) = y * pauli (Pi.single 2 1) * y⁻¹ := by
    rw [show y⁻¹ = (rotY (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) by
      rw [su2_coe_inv_eq (rotY _), ← rotY_neg], show y = (rotY (Real.pi / 2) : _) from rfl,
      coe_rotY_pi_div_two, coe_rotY_neg_pi_div_two, pauli_zero_eq, pauli_two_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      neg_zero, mul_neg, neg_mul, neg_neg] <;>
      first | linear_combination sqrt_two_sq_c / 2 | linear_combination -(sqrt_two_sq_c / 2) | ring
  rw [hpauli, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _ (su2_isUnit_coe _),
    ← coe_rotZ_eq_exp, su2_coe_inv_eq]
  simpa [y] using (congrArg Subtype.val (rotY_pi_div_two_conj_rotZ θ)).symm
theorem coe_rotY_eq_exp (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((-((θ : ℂ) * Complex.I / 2)) • pauli (Pi.single 1 1)) := by
  let z := (rotZ (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hpauli : pauli (Pi.single 1 1) = z * pauli (Pi.single 0 1) * z⁻¹ := by
    rw [show z⁻¹ = (rotZ (-(Real.pi / 2)) : Matrix (Fin 2) (Fin 2) ℂ) by
      rw [su2_coe_inv_eq (rotZ _), ← rotZ_neg], show z = (rotZ (Real.pi / 2) : _) from rfl,
      coe_rotZ_pi_div_two, coe_rotZ_neg_pi_div_two, pauli_one_eq, pauli_zero_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] <;>
      ring_nf <;> simp [sqrt_two_sq_c, Complex.I_sq] <;> ring
  rw [hpauli, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_conj _ _ (su2_isUnit_coe _),
    ← coe_rotX_eq_exp, su2_coe_inv_eq]
  simpa [z] using (congrArg Subtype.val (rotZ_pi_div_two_conj_rotX θ)).symm
end SU2
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix NormedSpace QuantumInformation
noncomputable def collectiveSU2 (n : ℕ) (U : TauCeti.SU2) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  collectiveUnitary n ⟨U.val, Matrix.specialUnitaryGroup_le_unitaryGroup U.property⟩
open scoped Matrix.Norms.Operator in
private theorem collective_exp (n : ℕ) (U : TauCeti.SU2) (t : ℝ) (a : Fin 3)
    (h : U.val =
      exp ((-((t : ℂ) * Complex.I / 2)) • TauCeti.pauli (Pi.single a 1))) :
    (collectiveSU2 n U).val = exp (t • ((-Complex.I) • collectiveSpin n a)) := by
  let P := TauCeti.pauli (Pi.single a 1)
  let c : ℂ := -((t : ℂ) * Complex.I / 2)
  have hmap : qubitBitMatrix (exp (c • P)) = exp (qubitBitMatrix (c • P)) := by
    apply NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv)
    exact (Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv).toLinearEquiv.toLinearMap
      |>.continuous_of_finiteDimensional
  change Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix U.val) = _
  rw [h]
  change Matrix.piKronecker (fun _ : Fin n ↦ qubitBitMatrix (exp (c • P))) = _
  simp_rw [hmap]
  rw [← Matrix.exp_multiKroneckerSum]
  congr 1
  rw [Matrix.multiKroneckerSum_def, collectiveSpin, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsite : qubitSiteEmbedding i (c • P) =
      Matrix.subsystemLift (α := fun _ : Fin n ↦ Bool) i (qubitBitMatrix (c • P)) := by
    simp only [qubitSiteEmbedding, AlgHom.comp_apply, subsystemLiftAlgHom_apply,
      AlgEquiv.coe_toAlgHom, Matrix.coe_reindexAlgEquiv]
    rfl
  rw [← hsite]
  rw [map_smul, siteSpin, sitePauli_eq_embedding, smul_smul, ← Complex.coe_smul, smul_smul]
  congr 1
  dsimp [c]
  ring
noncomputable def axisRotation (a : Fin 3) (t : ℝ) : TauCeti.SU2 :=
  match a with
  | 0 => SU2.rotX t
  | 1 => SU2.rotY t
  | 2 => SU2.rotZ t
open scoped Matrix.Norms.Operator in
theorem axisRotation_exp (a : Fin 3) (t : ℝ) :
    (axisRotation a t).val =
      exp ((-((t : ℂ) * Complex.I / 2)) • TauCeti.pauli (Pi.single a 1)) := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact SU2.coe_rotX_eq_exp t
  · exact SU2.coe_rotY_eq_exp t
  · exact SU2.coe_rotZ_eq_exp t
theorem collective_axis (n : ℕ) (a : Fin 3) (t : ℝ) :
    (collectiveSU2 n (axisRotation a t)).val = exp (t • ((-Complex.I) • collectiveSpin n a)) := by
  exact collective_exp n _ t a (axisRotation_exp a t)
open scoped Matrix.Norms.Operator in
private theorem commute_of_commute_exp {d : Type*} [Fintype d] [DecidableEq d]
    {A X : Matrix d d ℂ} (h : ∀ t : ℝ, Commute (exp (t • A)) X) : Commute A X := by
  have he : HasDerivAt (fun t : ℝ ↦ exp (t • A)) A 0 := by
    have hd := hasDerivAt_exp_smul_const A (0 : ℝ)
    simp only [zero_smul, exp_zero, one_mul] at hd
    exact hd
  have hfun : (fun t : ℝ ↦ exp (t • A) * X) = fun t : ℝ ↦ X * exp (t • A) :=
    funext fun t ↦ (h t).eq
  have hl := he.mul_const X
  rw [hfun] at hl
  exact hl.unique (he.const_mul X)
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
noncomputable def projectedMagnetization (n : ℕ+) (o : SpinLevel n → ℂ) :
    BitObs[(n : ℕ)] := ∑ u, o u • (spinLevelProjector n u * collectiveSpin n 2)
theorem spinLevelProjector_cfc (n : ℕ+) (u : SpinLevel n) :
    spinLevelProjector n u =
      cfc (Set.indicator {spinLevelEnergy n u} 1) (workingHamiltonian n) := by
  rw [← PaperLib.Matrix.eigenspaceProj_def, workingHamiltonian_eigenspaceProj_level]
  rfl
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
private theorem conj_eq_iff_commute {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (X : Matrix d d ℂ) :
    Unitary.conjStarAlgAut ℂ _ U X = X ↔ Commute U.val X := by
  change U.val * X * star U.val = X ↔ _
  constructor
  · intro h
    have he := congrArg (· * U.val) h
    change U.val * X = X * U.val
    simpa only [mul_assoc, Matrix.mem_unitaryGroup_iff'.mp U.property, mul_one] using he
  · intro h
    rw [h.eq, mul_assoc, Matrix.mem_unitaryGroup_iff.mp U.property, mul_one]
theorem spinLevelProjector_commute_axis (n : ℕ+) (u : SpinLevel n) (a : Fin 3) :
    Commute (spinLevelProjector n u) (collectiveSpin n a) := by
  rw [spinLevelProjector_cfc]
  exact cfc_workingHamiltonian_commute_collectiveSpin n a _
theorem spinLevelProjector_mem_permutationInvariant (n : ℕ+) (u : SpinLevel n) :
    spinLevelProjector n u ∈ permutationInvariant n := by
  rw [mem_permutationInvariant_iff]
  intro σ
  let U := sitePermutationUnitary σ
  have hh : Unitary.conjStarAlgAut ℂ _ U (workingHamiltonian n) = workingHamiltonian n := by
    simp only [workingHamiltonian_def, totalSpinSquared, map_smul, map_sum, map_pow, U,
      collectiveSpin, sitePermutation_conj_siteSpin, Equiv.sum_comp σ]
  rw [conj_eq_iff_commute, spinLevelProjector_cfc, ← PaperLib.Matrix.eigenspaceProj_def]
  exact (PaperLib.Matrix.commute_eigenspaceProj_of_commute
    ((conj_eq_iff_commute U _).mp hh).symm _).symm
theorem mem_invariantTensorSector_iff {n l : ℕ} {q : ℤ} (X : permutationInvariant n) :
    X ∈ invariantTensorSector n l q ↔
      observableCasimir n X.val = ((l : ℂ) * (l + 1)) • X.val ∧
        adjointAxis n 2 X.val = (q : ℂ) • X.val := by
  rw [mem_sector_iff, casimirEigenvalue_def, szEigenvalue_def]
  have hc : (((2 * l : ℕ) : ℂ) / 2) = (l : ℂ) := by push_cast; ring
  have hm : ((2 * q : ℤ) : ℂ) / 2 = (q : ℂ) := by push_cast; ring
  rw [hc, hm, ← adjoint_ladder_casimir, casimirOp_apply, casimirOp_apply]
  exact and_congr Subtype.ext_iff Subtype.ext_iff
noncomputable def physicalTensorSector (n l : ℕ) (q : ℤ) :
    Submodule ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  (invariantTensorSector n l q).map (permutationInvariant n).subtype
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
abbrev TensorSupport (n : ℕ+) (l : ℕ) := {u : SpinLevel n // l ≤ twiceSectorSpin n u}
theorem spinSupported_linearIndependent (n : ℕ+) (l : ℕ)
    (B : TensorSupport n l → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hB : ∀ u, spinLevelProjector n u.val * B u ≠ 0) :
    LinearIndependent ℂ (fun u ↦ spinLevelProjector n u.val * B u) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc u ↦ ?_
  have h := congrArg (fun X ↦ spinLevelProjector n u.val * X) hc
  simp only [Finset.mul_sum, Matrix.mul_smul, ← mul_assoc, spinLevelProjector_mul,
    Subtype.coe_inj, ite_mul, zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, mul_zero] at h
  exact (smul_eq_zero.mp h).resolve_right (hB u)
theorem spinSupported_span (n : ℕ+) (l : ℕ) (q : ℤ) (hq : -(l : ℤ) ≤ q) (hq' : q ≤ l)
    (B : TensorSupport n l → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hB : ∀ u, spinLevelProjector n u.val * B u ≠ 0)
    (hmem : ∀ u, spinLevelProjector n u.val * B u ∈ physicalTensorSector n l q) :
    Submodule.span ℂ (Set.range fun u ↦ spinLevelProjector n u.val * B u) =
      physicalTensorSector n l q := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  · rw [finrank_span_eq_card (spinSupported_linearIndependent n l B hB), physicalTensorSector,
      Submodule.finrank_map_subtype_eq, finrank_invariantTensorSector n l q hq hq']
theorem adjoint_mul_projector (n : ℕ+) (u : SpinLevel n) (a : Fin 3)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    adjointAxis n a (spinLevelProjector n u * X) = spinLevelProjector n u * adjointAxis n a X := by
  rw [adjointAxis, spinAdjoint_apply, spinAdjoint_apply, ← mul_assoc,
    (spinLevelProjector_commute_axis n u a).symm.eq]
  simp only [Matrix.mul_sub, mul_assoc]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix Sl2StarRep
open scoped ObservableHilbert
private theorem raise_pow_nonzero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Z P M : Module.End ℂ E} (h : IsSl2StarRep Z P M) (j : ℕ) (l : ℕ) (m : ℤ)
    (hlo : -(j : ℤ) ≤ m) (hhi : m + 2 * l ≤ j) {v : E}
    (hv : v ∈ sector Z P M j m) (hne : v ≠ 0) :
    (P ^ l) v ∈ sector Z P M j (m + 2 * l) ∧ (P ^ l) v ≠ 0 := by
  induction l with
  | zero => simpa using And.intro hv hne
  | succ l ih =>
    obtain ⟨hw, hwne⟩ := ih (by push_cast at hhi; omega)
    have he : m + 2 * ((l + 1 : ℕ) : ℤ) = (m + 2 * l) + 2 := by push_cast; ring
    rw [pow_succ', Module.End.mul_apply, he]
    refine ⟨h.sp_mem_sector hw, ?_⟩
    have hnorm := h.norm_sq_sp_of_mem_sector hw
    have hr := raiseCoeff_pos (twoS := j) (twoM := m + 2 * l) (by omega)
      (by push_cast at hhi; omega)
    intro hz
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hnorm
    exact (mul_pos hr (sq_pos_of_pos (norm_pos_iff.mpr hwne))).ne hnorm
theorem projected_raising_ne_zero (n : ℕ+) (l : ℕ) (u : TensorSupport n l) :
    spinLevelProjector n u.val * raisingSpin n ^ l ≠ 0 := by
  let j := twiceSectorSpin n u.val
  let h := spinHalfTensorStarRep (n : ℕ)
  let Z := spinHalfTensorSz (n : ℕ)
  let P := spinHalfTensorSp (n : ℕ)
  let M := spinHalfTensorSm (n : ℕ)
  have hdim : 0 < Module.finrank ℂ (casimirSector Z P M j) := by
    have he := ((spinBasis n).toLinearEquiv.ofSubmodules _ _
      (map_physicalSpinSector n j)).finrank_eq
    rw [← he]
    have ht := trace_spinProjector_level n u.val
    rw [trace_spinProjector] at ht
    exact (show Module.finrank ℂ (physicalSpinSector n j) = spinSectorDimension u.val j by
      exact_mod_cast ht).symm ▸ spinSectorDimension_pos _ _
  have htop : 0 < Module.finrank ℂ (sector Z P M j j) := by
    by_contra! ht
    rw [h.finrank_casimirSector_eq, Nat.eq_zero_of_le_zero ht, mul_zero] at hdim
    omega
  let m : ℤ := j - 2 * (l : ℤ)
  have hlow : -(j : ℤ) ≤ m := by dsimp [m]; have := u.property; change l ≤ j at this; omega
  have hhi : m ≤ j := by dsimp [m]; omega
  let e := h.ladderIsometry j m j hlow hhi ⟨l, by dsimp [m]; ring⟩
    (by omega) le_rfl ⟨0, by ring⟩
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp htop
  let v := e.symm w
  have hv : v.val ≠ 0 := by
    intro hz
    apply hw
    apply e.symm.injective
    simpa [v] using (Subtype.ext hz : v = 0)
  obtain ⟨hpow, hn⟩ := raise_pow_nonzero h j l m hlow (by dsimp [m]; omega) v.property hv
  have hfix (y) (hy : y ∈ casimirSector Z P M j) :
      inSpinBasis n (spinLevelProjector n u.val) y = y := by
    rw [← map_physicalSpinSector] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    change inSpinBasis n (spinProjector n j) (spinBasis n x) = spinBasis n x
    rw [inSpinBasis_apply, spinProjector_on_spinSector hx, if_pos rfl]
  intro hzero
  have hh := congrArg (fun A ↦ inSpinBasis n A v.val) hzero
  rw [map_mul, map_pow, raisingSpin, inSpinBasis_raise, Module.End.mul_apply, map_zero,
    LinearMap.zero_apply] at hh
  exact hn ((hfix _ (mem_casimirSector_iff.mpr (mem_sector_iff.mp hpow).1)).symm.trans hh)
theorem raising_comm_z (n : ℕ) :
    adjointAxis n 2 (raisingSpin n) = raisingSpin n := by
  obtain ⟨_, hyz, hzx⟩ := collectiveSpin_commutators n
  have hzy : collectiveSpin n 2 * collectiveSpin n 1 - collectiveSpin n 1 * collectiveSpin n 2 =
      -Complex.I • collectiveSpin n 0 := by rw [neg_smul, ← hyz, neg_sub]
  simp only [adjointAxis, raisingSpin, spinAdjoint_apply, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  linear_combination (norm := (match_scalars <;> ring_nf; simp)) hzx + Complex.I • hzy
private theorem adjoint_mul {d : Type*} [Fintype d] (A B C : Matrix d d ℂ) :
    spinAdjoint A (B * C) = spinAdjoint A B * C + B * spinAdjoint A C := by
  simp only [spinAdjoint_apply, Matrix.sub_mul, Matrix.mul_sub, mul_assoc]
  abel
theorem raising_pow_comm_z (n l : ℕ) :
    adjointAxis n 2 (raisingSpin n ^ l) = (l : ℂ) • raisingSpin n ^ l := by
  induction l with
  | zero => simp [adjointAxis]
  | succ l ih =>
    rw [pow_succ, adjoint_mul (collectiveSpin n 2)]
    change adjointAxis n 2 (raisingSpin n ^ l) * raisingSpin n +
      raisingSpin n ^ l * adjointAxis n 2 (raisingSpin n) = _
    rw [ih, raising_comm_z, Matrix.smul_mul, Nat.cast_succ, add_smul, one_smul]
private theorem projected_raising_mem (n : ℕ+) (l : ℕ) (u : SpinLevel n) :
    spinLevelProjector n u * raisingSpin n ^ l ∈ physicalTensorSector n l l := by
  let P := spinLevelProjector n u
  let R := raisingSpin n
  let X := P * R ^ l
  have hp := (mem_permutationInvariant_iff _ _).mp (spinLevelProjector_mem_permutationInvariant n u)
  have hJ a := (mem_permutationInvariant_iff _ _).mp (collectiveSpin_mem_permutationInvariant n a)
  have hx : X ∈ permutationInvariant n := (mem_permutationInvariant_iff _ _).mpr (fun σ ↦ by
    simp only [X, P, R, raisingSpin, map_mul, map_pow, map_add, map_smul, hp σ, hJ 0 σ, hJ 1 σ])
  let v : permutationInvariant n := ⟨X, hx⟩
  refine ⟨v, ?_, rfl⟩
  have htop := (invariantSl2StarRep n).mem_sector_top_iff_sp_eq_zero (twoS := 2 * l) (v := v)
  have hcast : 2 * (l : ℤ) = ((2 * l : ℕ) : ℤ) := by push_cast; rfl
  rw [invariantTensorSector, hcast]
  apply htop.mpr
  constructor
  · apply Subtype.ext
    have hPR : Commute P R := (spinLevelProjector_commute_axis n u 0).add_right
      ((spinLevelProjector_commute_axis n u 1).smul_right Complex.I)
    have hRX : Commute R X := hPR.symm.mul_right ((Commute.refl R).pow_right l)
    change spinAdjoint (collectiveSpin n 0) X + Complex.I • spinAdjoint (collectiveSpin n 1) X = 0
    have he := sub_eq_zero.mpr hRX.eq
    simp only [R, raisingSpin, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul] at he
    simp only [spinAdjoint_apply]
    linear_combination (norm := module) he
  · apply Subtype.ext
    change (2 : ℂ) • adjointAxis n 2 (spinLevelProjector n u * raisingSpin n ^ l) =
      ((2 * l : ℕ) : ℂ) • X
    rw [adjoint_mul_projector, raising_pow_comm_z, Matrix.mul_smul, smul_smul]
    push_cast
    rfl
theorem physicalTensorSector_highest (n : ℕ+) (l : ℕ) :
    physicalTensorSector n l l = Submodule.span ℂ (Set.range fun u : TensorSupport n l ↦
      spinLevelProjector n u.val * raisingSpin n ^ l) :=
  (spinSupported_span n l l (by omega) le_rfl (fun _ ↦ raisingSpin n ^ l)
    (projected_raising_ne_zero n l) (fun u ↦ projected_raising_mem n l u.val)).symm
theorem highestTensor_block_scalar (n : ℕ+) (l : ℕ) (u : TensorSupport n l)
    {X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hX : X ∈ physicalTensorSector n l l) :
    ∃ c : ℂ, spinLevelProjector n u.val * X =
      c • (spinLevelProjector n u.val * raisingSpin n ^ l) := by
  classical
  rw [physicalTensorSector_highest, ← Fintype.range_linearCombination] at hX
  obtain ⟨f, rfl⟩ := hX
  refine ⟨f u, ?_⟩
  simp only [Fintype.linearCombination_apply, Finset.mul_sum, Matrix.mul_smul, ← mul_assoc,
    spinLevelProjector_mul, Subtype.coe_inj, ite_mul, zero_mul, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
private theorem lowering_eq (n : ℕ) :
    (raisingSpin n)ᴴ = collectiveSpin n 0 - Complex.I • collectiveSpin n 1 := by
  simp [raisingSpin, Matrix.conjTranspose_smul, (collectiveSpin_isHermitian n 0).eq,
    (collectiveSpin_isHermitian n 1).eq, sub_eq_add_neg, Complex.conj_I]
theorem lowering_mul_raising (n : ℕ) :
    (raisingSpin n)ᴴ * raisingSpin n =
      totalSpinSquared n - collectiveSpin n 2 ^ 2 - collectiveSpin n 2 := by
  obtain ⟨h, _, _⟩ := collectiveSpin_commutators n
  rw [lowering_eq, raisingSpin, totalSpinSquared, Fin.sum_univ_three]
  simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    neg_one_smul, pow_two]
  linear_combination (norm := match_scalars <;> ring_nf) Complex.I • h
  norm_num
theorem lowering_comm_raising (n : ℕ) :
    spinAdjoint (raisingSpin n)ᴴ (raisingSpin n) = (-2 : ℂ) • collectiveSpin n 2 := by
  obtain ⟨h, _, _⟩ := collectiveSpin_commutators n
  rw [spinAdjoint_apply, lowering_eq, raisingSpin]
  simp only [sub_mul, mul_add, add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul]
  linear_combination (norm := match_scalars <;> ring_nf) (2 * Complex.I) • h
  norm_num
private theorem raising_slide (n : ℕ) :
    collectiveSpin n 2 * raisingSpin n = raisingSpin n * collectiveSpin n 2 + raisingSpin n := by
  exact sub_eq_iff_eq_add'.mp (raising_comm_z n)
theorem lowering_comm_raising_pow (n l : ℕ) :
    spinAdjoint (raisingSpin n)ᴴ (raisingSpin n ^ (l + 1)) =
      (-(l+1) : ℂ) • ((2 : ℂ) • (raisingSpin n ^ l * collectiveSpin n 2) +
        (l : ℂ) • raisingSpin n ^ l) := by
  let R := raisingSpin n
  let Z := collectiveSpin n 2
  induction l with
  | zero => simpa using lowering_comm_raising n
  | succ l ih =>
    have deriv : spinAdjoint Rᴴ (R ^ (l+1) * R) =
        spinAdjoint Rᴴ (R ^ (l+1)) * R + R ^ (l+1) * spinAdjoint Rᴴ R := by
      simp only [spinAdjoint_apply]
      noncomm_ring
    have slide : R ^ l * Z * R = R ^ (l+1) * Z + R ^ (l+1) := by
      rw [mul_assoc, raising_slide n, mul_add, ← mul_assoc, ← pow_succ]
    change spinAdjoint Rᴴ (R ^ (l+1+1)) = _
    rw [pow_succ (a := R) (n := l+1), deriv, ih, lowering_comm_raising]
    change _ = (-(↑(l+1 : ℕ)+1) : ℂ) • ((2 : ℂ) • (R ^ (l+1) * Z) +
      (↑(l+1 : ℕ) : ℂ) • R ^ (l+1))
    change _ * R + R ^ (l+1) * ((-2 : ℂ) • Z) = _
    simp only [Matrix.smul_mul, add_mul, Matrix.mul_smul, R, Z] at slide ⊢
    rw [slide, ← pow_succ]
    push_cast
    module
end Papers.arxiv_2607_21798
end
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
open scoped Matrix.Norms.L2Operator
theorem spinProj_eq_cfc (n : ℕ) (s : ℝ) :
    Pi n s = cfc (Set.indicator {s * (s + 1)} (1 : ℝ → ℝ)) (S2tot n) := by
  classical
  let h := S2tot_isHermitian n
  rw [h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Pi, specProj]
  congr 2
  apply congrArg diagonal
  funext i
  by_cases he : h.eigenvalues i = s * (s + 1) <;> simp [he, Function.comp_def] at *
theorem Pi_mul_Pi_of_ne {n : ℕ} {s t : ℝ}
    (hst : s * (s + 1) ≠ t * (t + 1)) : Pi n s * Pi n t = 0 := by
  rw [spinProj_eq_cfc, spinProj_eq_cfc, ← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
    ((S2tot n).finite_real_spectrum.continuousOn _), ← cfc_zero ℝ (S2tot n)]
  apply cfc_congr
  intro x hx
  by_cases he : x = s * (s + 1) <;> simp [he, hst]
theorem casimir_mul_Pi (n : ℕ) (s : ℝ) :
    S2tot n * Pi n s = (s * (s + 1)) • Pi n s := by
  rw [spinProj_eq_cfc]
  conv_lhs => lhs; rw [← cfc_id' ℝ (S2tot n) (S2tot_isHermitian n).isSelfAdjoint]
  rw [← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
    ((S2tot n).finite_real_spectrum.continuousOn _),
    ← cfc_smul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x hx
  by_cases h : x = s * (s + 1) <;> simp [h]
end DaviesPort
end
section
namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis
open scoped ComplexOrder
private theorem spin_nonneg {n : ℕ} (s : spins n) : 0 ≤ (s : ℝ) := by
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp s.property
  have : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  have h : (2 : ℝ) * k ≤ n := by exact_mod_cast this
  linarith
theorem spin_proj_mul (n : ℕ) (s t : spins n) :
    Pi n s * Pi n t = if s = t then Pi n s else 0 := by
  classical
  by_cases h : s = t
  · subst t
    rw [if_pos rfl, spinProj_eq_cfc, ← cfc_mul _ _ _ ((S2tot n).finite_real_spectrum.continuousOn _)
      ((S2tot n).finite_real_spectrum.continuousOn _)]
    apply cfc_congr
    intro x hx
    by_cases he : x = s.val * (s.val + 1) <;> simp [he]
  · rw [if_neg h]
    apply Pi_mul_Pi_of_ne
    intro e
    have hz : (s.val-t.val) * (s.val+t.val+1) = 0 := by nlinarith
    have hp : 0 < s.val+t.val+1 := by linarith [spin_nonneg s, spin_nonneg t]
    exact h (Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')))
end DaviesPort.ScalarSector
end
section
namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl
theorem bohrFrequencies_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    MFHeisGibbs.bohrFreqs hH =
      Finset.univ.image (fun p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH =>
        (p.1 : ℝ) - (p.2 : ℝ)) := by
  classical
  ext w
  simp only [MFHeisGibbs.bohrFreqs, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
theorem bohrComponent_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : Matrix d d ℂ) (w : ℝ) :
    MFHeisGibbs.bohrComp hH A w =
      ∑ p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH,
        if (p.1 : ℝ) - (p.2 : ℝ) = w then
          cfc (Set.indicator {(p.1 : ℝ)} (1 : ℝ → ℝ)) H * A *
            cfc (Set.indicator {(p.2 : ℝ)} (1 : ℝ → ℝ)) H else 0 := by
  classical
  let levels := MFHeisGibbs.specFinset hH
  let f (x y : ℝ) : Matrix d d ℂ :=
    if x - y = w then cfc (Set.indicator {x} (1 : ℝ → ℝ)) H * A *
      cfc (Set.indicator {y} (1 : ℝ → ℝ)) H else 0
  simp only [MFHeisGibbs.bohrComp, specProj_cfc, Fintype.sum_prod_type]
  change (∑ x ∈ levels, ∑ y ∈ levels, f x y) = ∑ x : levels, ∑ y : levels, f x y
  rw [Finset.sum_coe_sort levels (fun x : ℝ => ∑ y : levels, f x y)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort levels (f x)).symm
theorem daviesGen_action {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : k → Matrix d d ℂ)
    (β : ℝ) (X : Matrix d d ℂ) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A X =
      ∑ w ∈ MFHeisGibbs.bohrFreqs hH, (min 1 (Real.exp (-β * w)) : ℝ) •
        ∑ j, let B := MFHeisGibbs.bohrComp hH (A j) w
             Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B)) := by
  classical
  simp [DaviesMFHeis.daviesGen, DaviesMFHeis.metropolis, DaviesMFHeis.dissipator,
    LinearMap.sum_apply, mul_assoc, neg_mul, Complex.coe_smul]
end HeisenbergPort
end
section
namespace HeisenbergPort
open Matrix QuantumInformation Papers.arxiv_2607_21798
open scoped Matrix
private theorem pauli_single_entry {n : ℕ} (i : Fin n) (u v : Fin n → Bool)
    (huv : ∀ j ≠ i, u j = false ∧ v j = false) (a b : Fin n → Bool) :
    pauliNMat 0 u v a b =
      if ∀ j ≠ i, a j = b j then
        pauliBitMat (u i) (v i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) else 0 := by
  classical
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases h : ∀ j ≠ i, a j = b j
  · rw [if_pos h]
    apply Finset.prod_eq_single i
    · intro j _ hji
      simp [huv j hji, h j hji]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, hab⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [huv j hji, hab]
theorem pauliAt_eq_sitePauli {n : ℕ} (i : Fin n) (a : Fin 3) :
    MFHeisGibbs.pauliAt i a = sitePauli a i := by
  ext x y
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    simp only [sitePauli_x, sitePauli_y, sitePauli_z, pauliSiteX_def, pauliSiteY_def,
      pauliSiteZ_def, coe_pauliNUnitary, MFHeisGibbs.pauliAt, Matrix.of_apply] <;>
    rw [pauli_single_entry i _ _ (by intro j hj; simp [hj])] <;>
    split_ifs <;> first | rfl | (cases hx : x i <;> cases hy : y i <;> simp [MFHeisGibbs.pauli, finTwoEquiv])
theorem spinAt_eq_siteSpin {n : ℕ} (i : Fin n) (a : Fin 3) :
    DaviesMFHeis.spinAt i a = siteSpin a i := by
  rw [siteSpin, ← pauliAt_eq_sitePauli]
  ext x y
  simp only [DaviesMFHeis.spinAt, DaviesMFHeis.siteOp, MFHeisGibbs.pauliAt, Matrix.of_apply,
    Matrix.smul_apply]
  split_ifs <;> simp
theorem Stot_eq_collectiveSpin (n : ℕ) (a : Fin 3) :
    MFHeisGibbs.Stot n a = collectiveSpin n a := by
  simp [MFHeisGibbs.Stot, collectiveSpin, siteSpin, Finset.smul_sum, pauliAt_eq_sitePauli]
theorem Hn_eq_workingHamiltonian (n : ℕ+) :
    MFHeisGibbs.Hn n = workingHamiltonian n := by
  simp [MFHeisGibbs.Hn, workingHamiltonian_def, totalSpinSquared, Stot_eq_collectiveSpin, pow_two]
theorem daviesGen_eq_daviesLinearMap {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : k → Matrix d d ℂ) (β : ℝ) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A = daviesLinearMap H hH A β := by
  apply LinearMap.ext
  intro X
  rw [daviesGen_action, bohrFrequencies_subtype, daviesLinearMap_apply]
  have levels : energyLevels H hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  unfold hamiltonianDavies
  rw [levels]
  simp only [sectorDavies, sectorFrequencies, sectorComponent,
    PaperLib.Matrix.eigenspaceProj_def, bohrComponent_subtype]
theorem Lloc_eq_workingDavies (β : ℝ) (n : ℕ+) :
    DaviesMFHeis.Lloc β n = workingDavies n β := by
  unfold DaviesMFHeis.Lloc
  rw [daviesGen_eq_daviesLinearMap]
  simp_rw [spinAt_eq_siteSpin]
  have congH {H K : MFHeisGibbs.Op n} (h : H = K) (hH : H.IsHermitian)
      (hK : K.IsHermitian) (J : Fin (n : ℕ) × Fin 3 → MFHeisGibbs.Op n) :
      daviesLinearMap H hH J β = daviesLinearMap K hK J β := by subst K; rfl
  rw [congH (Hn_eq_workingHamiltonian n) _ (hamiltonians_isHermitian n).2]
  apply LinearMap.ext
  intro X
  simp only [workingDavies, daviesLinearMap_apply, hamiltonianDavies, sectorDavies,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  rw [Finset.sum_comm]
end HeisenbergPort
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
private def tensorMatrix (A : Fin n → Matrix Bool Bool ℂ) : Op n :=
  Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)
private theorem tensorMatrix_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun i ↦ A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ]
private theorem siteOp_as_tensor (i : Fin n) (A : Matrix Bool Bool ℂ) :
    siteOp i A = tensorMatrix (fun j ↦ if j = i then A else 1) := by
  ext x y
  simp only [siteOp, tensorMatrix, Matrix.of_apply]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, Matrix.one_apply, h j hj]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, he⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hji, he]
theorem siteOp_mul (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    siteOp i A * siteOp i B = siteOp i (A * B) := by
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]
theorem siteOp_commute {i j : Fin n} (h : i ≠ j) (A B : Matrix Bool Bool ℂ) :
    Commute (siteOp i A) (siteOp j B) := by
  change _ * _ = _ * _
  simp only [siteOp_as_tensor, tensorMatrix_mul]
  congr 1
  funext k
  by_cases hk : k = i <;> by_cases hk' : k = j <;> simp_all
private theorem total_commutator (a b c : Fin 3)
    (h : pauli a * pauli b - pauli b * pauli a = (2 * Complex.I) • pauli c) :
    Stot n a * Stot n b - Stot n b * Stot n a = Complex.I • Stot n c := by
  have localRel (i j : Fin n) :
      pauliAt i a * pauliAt j b - pauliAt j b * pauliAt i a =
      if i = j then (2 * Complex.I) • pauliAt i c else 0 := by
    change siteOp i _ * siteOp j _ - siteOp j _ * siteOp i _ = _
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, siteOp_mul, siteOp_mul]
      ext x y
      have hxy := congrFun (congrFun h (x i)) (y i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
      simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp_all
    · rw [if_neg he, sub_eq_zero]
      exact (siteOp_commute he _ _).eq
  have hsum : (∑ i, pauliAt i a) * (∑ j, pauliAt j b) -
      (∑ j, pauliAt j b) * (∑ i, pauliAt i a) = (2 * Complex.I) • ∑ i : Fin n, pauliAt i c := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i ↦ pauliAt i a * pauliAt j b)]
    simp only [← Finset.sum_sub_distrib, localRel, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.smul_sum]
  simp only [Stot, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, hsum, smul_smul]
  congr 1
  ring
theorem Stot_commutators (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    X * Y - Y * X = Complex.I • Z ∧ Y * Z - Z * Y = Complex.I • X ∧
      Z * X - X * Z = Complex.I • Y := by
  dsimp only
  refine ⟨total_commutator _ _ _ ?_, total_commutator _ _ _ ?_, total_commutator _ _ _ ?_⟩
  all_goals ext x y; cases x <;> cases y <;>
    norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I, mul_assoc] <;> ring
end DaviesPort
end
section
namespace DaviesMissionPort
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis Matrix
open scoped ComplexOrder
end DaviesMissionPort
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
private theorem variance_PhysicalMoment_casimir_commutes_first {M : Type*} [Ring M] [Algebra ℂ M] (X Y Z : M)
    (hxy : X * Y - Y * X = Complex.I • Z)
    (hzx : Z * X - X * Z = Complex.I • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  apply sub_eq_zero.mp
  calc
    _ = -(Y * (X * Y - Y * X) + (X * Y - Y * X) * Y) +
        Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
    _ = 0 := by rw [hxy, hzx]; simp only [mul_smul_comm, smul_mul_assoc]; abel
theorem casimir_commutes (n : ℕ) (a : Fin 3) : Commute (S2tot n) (Stot n a) := by
  obtain ⟨hxy, hyz, hzx⟩ := Stot_commutators n
  rw [S2tot, Fin.sum_univ_three]
  simp only [← pow_two]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hxy hzx
  · rw [add_assoc, add_comm ((Stot n 0) ^ 2)]
    exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hyz hxy
  · rw [add_comm (_ + _) ((Stot n 2) ^ 2), ← add_assoc]
    exact variance_PhysicalMoment_casimir_commutes_first _ _ _ hzx hyz
end DaviesPort
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis
noncomputable def ladderStep (s : ℝ) (a : ℕ) : ℝ :=
  Real.sqrt (((twoS s : ℝ) - a) * ((a : ℝ) + 1))
theorem nuK_pos {s : ℝ} {a : ℕ} (ha : a ≤ twoS s) : 0 < nuK s a := by
  apply Real.sqrt_pos.mpr
  apply Finset.prod_pos
  intro j hj
  have hj' : j < twoS s := (Finset.mem_range.mp hj).trans_le ha
  have hreal : (j : ℝ) < twoS s := by exact_mod_cast hj'
  exact mul_pos (sub_pos.mpr hreal) (by positivity)
theorem ladderStep_pos {s : ℝ} {a : ℕ} (ha : a < twoS s) : 0 < ladderStep s a := by
  have h : (a : ℝ) < twoS s := by exact_mod_cast ha
  exact Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr h) (by positivity))
theorem nuK_succ {s : ℝ} {a : ℕ} (ha : a < twoS s) :
    nuK s (a+1) = nuK s a * ladderStep s a := by
  unfold nuK ladderStep
  rw [Finset.prod_range_succ, Real.sqrt_mul]
  apply Finset.prod_nonneg
  intro j hj
  have hj' : j ≤ twoS s := (Finset.mem_range.mp hj).le.trans ha.le
  have h : (j : ℝ) ≤ twoS s := by exact_mod_cast hj'
  exact mul_nonneg (sub_nonneg.mpr h) (by positivity)
theorem lower_mul_Eop {n : ℕ} {s : ℝ} {a b : ℕ} (ha : a < twoS s) (hb : b ≤ twoS s) :
    Sminus n * Eop n s a b = (ladderStep s a : ℂ) • Eop n s (a+1) b := by
  have ha' := (nuK_pos ha.le).ne'
  have hb' := (nuK_pos hb).ne'
  have hst := (ladderStep_pos ha).ne'
  unfold Eop
  rw [Matrix.mul_smul, ← mul_assoc, ← mul_assoc, ← pow_succ', smul_smul, nuK_succ ha]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ha', Complex.ofReal_ne_zero.mpr hb',
    Complex.ofReal_ne_zero.mpr hst] <;> ring
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
noncomputable def magneticColumn (n : ℕ) (s : ℝ) (a : ℕ) : Op n :=
  ((nuK s a : ℂ)⁻¹) • ((Sminus n)^a * Phigh n s)
theorem raised_adjoint (n : ℕ) : (Sminus n)ᴴ = Splus n := by
  simp [Sminus,Splus,conjTranspose_smul,(Stot_isHermitian n 0).eq,(Stot_isHermitian n 1).eq]
theorem high_star (n : ℕ) (s : ℝ) : (Phigh n s)ᴴ = Phigh n s := by
  let Q := specProj (Stot_isHermitian n 2) s
  have hP : (Pi n s).IsHermitian := by
    rw [spinProj_eq_cfc]; exact isSelfAdjoint_iff.mp (cfc_predicate _ _)
  have hQ : Q.IsHermitian := by
    dsimp [Q]; rw [HeisenbergPort.specProj_cfc]; exact isSelfAdjoint_iff.mp (cfc_predicate _ _)
  have hc : Commute (Pi n s) Q := by
    dsimp [Q]; rw [spinProj_eq_cfc, HeisenbergPort.specProj_cfc]
    exact (((casimir_commutes n 2).cfc_real _).symm.cfc_real _).symm
  exact ((hP.commute_iff hQ).mp hc).eq
private theorem high_idem (n : ℕ) (s : spins n) : Phigh n s * Phigh n s = Phigh n s := by
  let Q := specProj (Stot_isHermitian n 2) s
  have hQ : Q*Q = Q := by
    dsimp [Q]; rw [HeisenbergPort.specProj_cfc, ← PaperLib.Matrix.eigenspaceProj_def]
    exact PaperLib.Matrix.eigenspaceProj_mul_self _ _
  have hc : Commute (Pi n s) Q := by
    dsimp [Q]; rw [spinProj_eq_cfc, HeisenbergPort.specProj_cfc]
    exact (((casimir_commutes n 2).cfc_real _).symm.cfc_real _).symm
  change (Pi n s * Q) * (Pi n s * Q) = _
  calc
    _ = (Pi n s * Pi n s) * (Q * Q) := hc.symm.mul_mul_mul_comm _ _
    _ = _ := by rw [ScalarSector.spin_proj_mul n s s, if_pos rfl,hQ]; rfl
theorem Eop_eq_columns (n : ℕ) (s : spins n) (a b : ℕ) :
    Eop n s a b = magneticColumn n s a * (magneticColumn n s b)ᴴ := by
  have hb : star ((↑(nuK s b) : ℂ)⁻¹) = (↑(nuK s b) : ℂ)⁻¹ := by simp
  have hx : (Sminus n ^ a * Phigh n s) * (Phigh n s * Splus n ^ b) =
      Sminus n ^ a * Phigh n s * Splus n ^ b := by
    rw [mul_assoc, ← mul_assoc (Phigh n s), high_idem, ← mul_assoc]
  unfold magneticColumn Eop
  simp only [conjTranspose_smul, hb, conjTranspose_mul,conjTranspose_pow,raised_adjoint,high_star,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_inv,Complex.ofReal_mul]
  rw [hx, _root_.mul_inv, mul_comm ((nuK s a : ℂ)⁻¹)]
noncomputable def rawColumn (n : ℕ) (s : ℝ) (a : ℕ) := Sminus n ^ a * Phigh n s
private theorem high_weight (n : ℕ) (s : ℝ) : Stot n 2 * Phigh n s = (s : ℂ) • Phigh n s := by
  let Z := Stot n 2
  have hc : Commute Z (Pi n s) := by
    rw [spinProj_eq_cfc]; exact ((casimir_commutes n 2).cfc_real _).symm
  have hz : Z * specProj (Stot_isHermitian n 2) s = (s:ℂ) • specProj (Stot_isHermitian n 2) s := by
    rw [HeisenbergPort.specProj_cfc]
    exact PaperLib.Matrix.IsHermitian.mul_eigenspaceProj (Stot_isHermitian n 2) s
  change Z * (Pi n s * _) = _
  rw [← mul_assoc, hc.eq, mul_assoc, hz, Matrix.mul_smul]
  rfl
private theorem raw_weight (n : ℕ) (s : ℝ) (a : ℕ) :
    Stot n 2 * rawColumn n s a = ((s:ℂ)-a) • rawColumn n s a := by
  let Z := Stot n 2
  let M := Sminus n
  have comm : Z*M = M*Z-M := by
    obtain ⟨_,hyz,hzx⟩ := Stot_commutators n
    dsimp [Z,M,Sminus]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) hzx + Complex.I • hyz
  induction a with
  | zero => simpa [rawColumn] using high_weight n s
  | succ a ih =>
    have hs : rawColumn n s (a+1) = M * rawColumn n s a := by rw [rawColumn,pow_succ',mul_assoc] <;> rfl
    change Z * _ = _
    rw [hs, ← mul_assoc, comm, sub_mul, mul_assoc, ih, Matrix.mul_smul, Nat.cast_succ]
    module
private theorem raw_casimir (n : ℕ) (s : ℝ) (a : ℕ) :
    S2tot n * rawColumn n s a = ((s*(s+1):ℝ):ℂ) • rawColumn n s a := by
  have hc : Commute (S2tot n) (Sminus n) := (casimir_commutes n 0).sub_right ((casimir_commutes n 1).smul_right _)
  unfold rawColumn Phigh
  rw [← mul_assoc, (hc.pow_right a).eq, mul_assoc, ← mul_assoc (S2tot n),
    casimir_mul_Pi, Matrix.smul_mul, Matrix.mul_smul, Complex.coe_smul]
private theorem raise_lower (n : ℕ) :
    Splus n * Sminus n = S2tot n - (Stot n 2)^2 + Stot n 2 := by
  have h := (Stot_commutators n).1
  simp only [Splus,Sminus,S2tot,Fin.sum_univ_three,Matrix.add_mul,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,smul_smul,Complex.I_mul_I,neg_one_smul,pow_two]
  linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) (-Complex.I) • h
theorem raw_step (n : ℕ) (s : ℝ) (a : ℕ) :
    Splus n * (Sminus n * rawColumn n s a) =
      (((2*s-a)*(a+1):ℝ):ℂ) • rawColumn n s a := by
  rw [← mul_assoc,raise_lower,add_mul,sub_mul,pow_two,mul_assoc,raw_weight,
    Matrix.mul_smul,raw_weight,raw_casimir]
  push_cast
  module
private theorem raw_norm (n : ℕ) (s : spins n) (a : ℕ) (ha : a ≤ twoS s)
    (hd : (twoS s : ℝ) = 2*s) :
    (rawColumn n s a)ᴴ * rawColumn n s a = ((nuK s a : ℂ)^2) • Phigh n s := by
  induction a with
  | zero => simp [rawColumn, nuK, high_star, high_idem]
  | succ a ih =>
    have hlt : a < twoS s := ha
    have hs : rawColumn n s (a+1) = Sminus n * rawColumn n s a := by
      unfold rawColumn; rw [pow_succ',mul_assoc]
    rw [hs,conjTranspose_mul,raised_adjoint,mul_assoc,raw_step,Matrix.mul_smul, ih hlt.le,
      smul_smul,nuK_succ hlt]
    congr 1
    have hstep : ladderStep s a ^ 2 = (2*(s:ℝ)-a)*(a+1) := by
      unfold ladderStep
      have hle : (a : ℝ) ≤ twoS s := by exact_mod_cast hlt.le
      rw [Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hle) (by positivity)), hd]
    have hsC : (ladderStep s a : ℂ)^2 = (((2*(s:ℝ)-a)*(a+1):ℝ):ℂ) := by
      exact_mod_cast hstep
    rw [Complex.ofReal_mul (nuK s a) (ladderStep s a),mul_pow,hsC,mul_comm]
private theorem raw_cross {n : ℕ} (s : spins n) {a b : ℕ} (hne : a ≠ b) :
    (rawColumn n s a)ᴴ * rawColumn n s b = 0 := by
  let A := rawColumn n s a
  let B := rawColumn n s b
  have he := congrArg (fun X : Op n => Xᴴ) (raw_weight n s a)
  change (Stot n 2 * A)ᴴ = ((((s:ℝ):ℂ)-a) • A)ᴴ at he
  rw [conjTranspose_mul,(Stot_isHermitian n 2).eq,conjTranspose_smul] at he
  simp only [star_sub,star_natCast,Complex.star_def,Complex.conj_ofReal] at he
  have h : (((s:ℝ):ℂ)-a) • (Aᴴ * B) = (((s:ℝ):ℂ)-b) • (Aᴴ * B) := by
    rw [← Matrix.smul_mul, ← he, mul_assoc,raw_weight,Matrix.mul_smul]
  have hb : (((s:ℝ):ℂ)-a) - (((s:ℝ):ℂ)-b) ≠ 0 := by
    intro h
    have h' : (a:ℂ) = b := by linear_combination -h
    exact hne (by exact_mod_cast h')
  exact (smul_eq_zero.mp (show ((((s:ℝ):ℂ)-a)-(((s:ℝ):ℂ)-b)) • (Aᴴ*B)=0 by
    rw [sub_smul,h,sub_self])).resolve_left hb
theorem magneticColumn_gram (n : ℕ) (s : spins n) (a b : ℕ)
    (ha : a ≤ twoS s) (hd : (twoS s : ℝ) = 2*s) :
    (magneticColumn n s a)ᴴ * magneticColumn n s b = if a=b then Phigh n s else 0 := by
  change (((nuK s a : ℂ)⁻¹) • rawColumn n s a)ᴴ *
    (((nuK s b : ℂ)⁻¹) • rawColumn n s b) = _
  have hc : star ((↑(nuK s a) : ℂ)⁻¹) = (↑(nuK s a) : ℂ)⁻¹ := by simp
  simp only [conjTranspose_smul, hc, Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  split_ifs with hab
  · subst b
    rw [raw_norm n s a ha hd, smul_smul]
    have hn : (nuK s a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (nuK_pos ha).ne'
    have hcanc : (((nuK s a : ℂ)⁻¹) * (nuK s a : ℂ)⁻¹) * (nuK s a : ℂ)^2 = 1 := by
      field_simp [hn]
    rw [hcanc, one_smul]
  · rw [raw_cross s hab, smul_zero]
theorem Eop_trace_gram (n : ℕ) (s : spins n) {a b c d : ℕ} (ha : a ≤ twoS s)
    (hdb : d ≤ twoS s) (hd : (twoS s : ℝ) = 2*s) :
    trace ((Eop n s a b)ᴴ * Eop n s c d) =
      if a=c ∧ b=d then trace (Phigh n s) else 0 := by
  rw [Eop_eq_columns,Eop_eq_columns,conjTranspose_mul,conjTranspose_conjTranspose,
    mul_assoc,← mul_assoc (magneticColumn n s a)ᴴ,magneticColumn_gram n s a c ha hd]
  by_cases hac : a=c
  · subst c
    rw [if_pos rfl,trace_mul_cycle',← mul_assoc,magneticColumn_gram]
    · by_cases hbd : b=d
      · subst d; simp [high_idem]
      · simp [hbd,Ne.symm hbd]
    · exact hdb
    · exact hd
  · simp [hac]
#print axioms Eop_trace_gram
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis
abbrev BitSpace (n : ℕ) := EuclideanSpace ℂ (Fin n → Bool)
private theorem update_eq_iff {n : ℕ} (i : Fin n) (x y : Fin n → Bool) (b : Bool) :
    Function.update x i b = y ↔ (∀ j ≠ i, x j = y j) ∧ b = y i := by
  constructor
  · rintro rfl
    exact ⟨fun j hj => by simp [hj], by simp⟩
  · rintro ⟨h, rfl⟩
    funext j
    by_cases hj : j = i <;> simp_all
private theorem siteOp_entry {n : ℕ} (i : Fin n) (A : Matrix Bool Bool ℂ) (x y : Fin n → Bool) :
    siteOp i A x y = ∑ b : Bool, if Function.update x i b = y then A (x i) b else 0 := by
  classical
  simp only [siteOp, Matrix.of_apply, update_eq_iff]
  by_cases h : ∀ j ≠ i, x j = y j
  · rw [if_pos h, Finset.sum_eq_single (y i)]
    · rw [if_pos ⟨h, rfl⟩]
    · intro b _ hb
      exact if_neg fun hc => hb hc.2
    · simp
  · rw [if_neg h]
    symm
    exact Finset.sum_eq_zero fun b _ => if_neg fun hc => h hc.1
theorem pauliAt_apply {n : ℕ} (a : Fin 3) (i : Fin n) (v : BitSpace n) (x : Fin n → Bool) :
    (toEuclideanLin (pauliAt i a) v).ofLp x =
      ∑ b : Bool, pauli a (x i) b * v.ofLp (Function.update x i b) := by
  classical
  change (∑ y : Fin n → Bool, siteOp i (pauli a) x y * v.ofLp y) = _
  simp_rw [siteOp_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [ite_mul]
theorem Stot_apply {n : ℕ} (a : Fin 3) (v : BitSpace n) (x : Fin n → Bool) :
    (toEuclideanLin (Stot n a) v).ofLp x =
      ∑ i : Fin n, (1 / 2 : ℂ) * ∑ b : Bool, pauli a (x i) b * v.ofLp (Function.update x i b) := by
  calc
    _ = (1 / 2 : ℂ) * ∑ i : Fin n, (toEuclideanLin (pauliAt i a) v).ofLp x := by
      simp [Stot, map_smul, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    _ = _ := by simp only [Finset.mul_sum, pauliAt_apply]
end DaviesPort.Spin
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798
def spinBits {n : ℕ} (σ : Fin n → Fin 2) : Fin n → Bool := fun i ↦ finTwoEquiv (σ i)
theorem spinBits_apply {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) :
    spinBits σ i = finTwoEquiv (σ i) := by rfl
noncomputable def spinBasis (n : ℕ) :
    BitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCongrRight fun _ : Fin n ↦ finTwoEquiv.symm)
theorem spinBasis_apply {n : ℕ} (v : BitSpace n) (σ : Fin n → Fin 2) :
    (spinBasis n v).ofLp σ = v.ofLp (spinBits σ) := by rfl
private theorem update_bit {n : ℕ} (σ : Fin n → Fin 2) (i : Fin n) (c : Fin 2) :
    spinBits (Function.update σ i c) = Function.update (spinBits σ) i (finTwoEquiv c) := by
  funext j
  by_cases h : j = i <;> simp [spinBits, h]
theorem cartesian_z {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 2) v) = spinHalfTensorSz n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, Stot_apply, spinHalfTensorSz_apply, spinHalfSzWeight_apply]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h
  · have hu : Function.update (spinBits σ) i false = spinBits σ :=
      Function.update_eq_self_iff.mpr (by simp [spinBits, h, finTwoEquiv])
    simp [pauli, spinBits_apply, h, finTwoEquiv, spinBasis_apply, hu]
  · have hu : Function.update (spinBits σ) i true = spinBits σ :=
      Function.update_eq_self_iff.mpr (by simp [spinBits, h, finTwoEquiv])
    simp [pauli, spinBits_apply, h, finTwoEquiv, spinBasis_apply, hu]
private theorem spinModel_TensorSpectrum_cartesian_raise {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 0) v +
      Complex.I • toEuclideanLin (Stot n 1) v) = spinHalfTensorSp n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.add_apply, PiLp.smul_apply, Stot_apply, Stot_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, spinHalfTensorSp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [pauli, spinBasis_apply, update_bit, spinBits, h, finTwoEquiv]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring
private theorem spinModel_TensorSpectrum_cartesian_lower {n : ℕ} (v : BitSpace n) :
    spinBasis n (toEuclideanLin (Stot n 0) v -
      Complex.I • toEuclideanLin (Stot n 1) v) = spinHalfTensorSm n (spinBasis n v) := by
  ext σ
  rw [spinBasis_apply, PiLp.sub_apply, PiLp.smul_apply, Stot_apply, Stot_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, spinHalfTensorSm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases (show σ i = 0 ∨ σ i = 1 by omega) with h | h <;>
    simp [pauli, spinBasis_apply, update_bit, spinBits, h, finTwoEquiv]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring
noncomputable def inSpinBasis (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ ≃ₐ[ℂ] Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2)) :=
  (Matrix.toLpLinAlgEquiv 2).trans ((spinBasis n).toLinearEquiv.conjAlgEquiv ℂ)
theorem inSpinBasis_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (v : BitSpace n) :
    inSpinBasis n A (spinBasis n v) = spinBasis n (toEuclideanLin A v) := by
  change spinBasis n (toEuclideanLin A ((spinBasis n).symm (spinBasis n v))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
private theorem spinModel_TensorSpectrum_inSpinBasis_ext {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    {T : Module.End ℂ (EuclideanSpace ℂ (Fin n → Fin 2))}
    (h : ∀ v, spinBasis n (toEuclideanLin A v) = T (spinBasis n v)) : inSpinBasis n A = T := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
  exact (inSpinBasis_apply A v).trans (h v)
private theorem spinModel_TensorSpectrum_cartesian_casimir (n : ℕ) :
    let X := Stot n 0
    let Y := Stot n 1
    let Z := Stot n 2
    S2tot n = Z ^ 2 +
      (1 / 2 : ℂ) • ((X + Complex.I • Y) * (X - Complex.I • Y) +
        (X - Complex.I • Y) * (X + Complex.I • Y)) := by
  intro X Y Z
  simp only [S2tot, ← pow_two]
  rw [Fin.sum_univ_three]
  change X ^ 2 + Y ^ 2 + Z ^ 2 = _
  simp only [pow_two, add_mul, sub_mul, mul_sub, mul_add, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  match_scalars <;> norm_num [← pow_two, Complex.I_sq]
theorem inSpinBasis_raise (n : ℕ) :
    inSpinBasis n (Stot n 0 + Complex.I • Stot n 1) = spinHalfTensorSp n := by
  apply spinModel_TensorSpectrum_inSpinBasis_ext
  simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] using
    (spinModel_TensorSpectrum_cartesian_raise (n := n))
theorem inSpinBasis_S2tot (n : ℕ) :
    inSpinBasis n (S2tot n) =
      casimirOp (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) := by
  have hz : inSpinBasis n (Stot n 2) = spinHalfTensorSz n := spinModel_TensorSpectrum_inSpinBasis_ext cartesian_z
  have hp := inSpinBasis_raise n
  have hm : inSpinBasis n (Stot n 0 - Complex.I • Stot n 1) =
      spinHalfTensorSm n := by
    apply spinModel_TensorSpectrum_inSpinBasis_ext
    simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] using
      (spinModel_TensorSpectrum_cartesian_lower (n := n))
  rw [spinModel_TensorSpectrum_cartesian_casimir, map_add, map_pow, map_smul, map_add, map_mul, map_mul, hz, hp, hm]
  exact (casimirOp_def _ _ _).symm
noncomputable def physicalSpinSector (n j : ℕ) : Submodule ℂ (BitSpace n) :=
  Module.End.eigenspace (toEuclideanLin (S2tot n)) (casimirEigenvalue j)
theorem map_physicalSpinSector (n j : ℕ) :
    (physicalSpinSector n j).map (spinBasis n).toLinearEquiv.toLinearMap =
      casimirSector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) j := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    have he := Module.End.mem_eigenspace_iff.mp hv
    apply mem_casimirSector_iff.mpr
    change casimirOp _ _ _ (spinBasis n v) = _ • spinBasis n v
    rw [← inSpinBasis_S2tot, inSpinBasis_apply, he, map_smul]
  · intro hw
    obtain ⟨v, rfl⟩ := (spinBasis n).surjective w
    refine ⟨v, ?_, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr
    apply (spinBasis n).injective
    rw [map_smul, ← inSpinBasis_apply, inSpinBasis_S2tot]
    exact mem_casimirSector_iff.mp hw
theorem finrank_physicalSpinSector (n j : ℕ) :
    Module.finrank ℂ (physicalSpinSector n j) =
      (j + 1) * (if j ≤ n ∧ Even (n - j) then TauCeti.SU2.ballotMultiplicity n ((n - j) / 2)
        else 0) := by
  rw [((spinBasis n).toLinearEquiv.ofSubmodules _ _ (map_physicalSpinSector n j)).finrank_eq,
    (spinHalfTensorStarRep n).finrank_casimirSector_eq, finrank_sector_top_spinHalfTensor]
theorem finrank_physicalSpinSector_admissible (k j : ℕ) :
    Module.finrank ℂ (physicalSpinSector (2 * k + j) j) = spinSectorDimension k j := by
  have hj : j ≤ 2 * k + j := by omega
  have hpar : Even (2 * k + j - j) := ⟨k, by omega⟩
  have hballot := (ballotMultiplicity_tensor_spin (2 * k + j) j hj hpar).2
  rw [finrank_physicalSpinSector, if_pos ⟨hj, hpar⟩, hballot, spinSectorDimension_def]
  rw [spinMultiplicity_eq_binomialDifference]
  cases k <;> simp
theorem iSup_physicalSpinSector (n : ℕ) : ⨆ j, physicalSpinSector n j = ⊤ := by
  apply (Submodule.map_injective_of_injective (spinBasis n).injective)
  rw [Submodule.map_iSup, Submodule.map_top, LinearMap.range_eq_top.mpr (spinBasis n).surjective]
  simp_rw [map_physicalSpinSector]
  apply top_unique
  rw [← (spinHalfTensorStarRep n).iSup_sector_eq_top]
  refine iSup_le fun p ↦ le_iSup_of_le p.1 ?_
  intro v hv
  exact mem_casimirSector_iff.mpr (mem_sector_iff.mp hv).1
end DaviesPort.Spin
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis
theorem trace_specProj {d : Type} [Fintype d] [DecidableEq d] {H : Matrix d d ℂ}
    (h : H.IsHermitian) (r : ℝ) :
    (specProj h r).trace = (Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin H) (r : ℂ)) : ℂ) := by
  classical
  have hcard : (Finset.univ.filter (fun i : d => h.eigenvalues i = r)).card =
      Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin H) (r : ℂ)) := by
    rw [← (isSymmetric_toEuclideanLin_iff.mpr h).card_filter_eigenvalues_eq finrank_euclideanSpace]
    apply Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))).symm
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (h.eigenvalues i = r) ↔ ((h.eigenvalues i : ℂ) = (r : ℂ))
    exact Complex.ofReal_inj.symm
  rw [← hcard, specProj, Matrix.trace_mul_cycle]
  change ((star h.eigenvectorUnitary : Matrix d d ℂ) * (h.eigenvectorUnitary : Matrix d d ℂ) *
    Matrix.diagonal _).trace = _
  rw [Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Finset.sum_boole]
end DaviesPort.Spin
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep DaviesPort.Spin
private theorem spectral_linear_projection {d : Type} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hA : A.IsHermitian) (r : ℝ) :
    toEuclideanLin (specProj hA r) =
      (Module.End.eigenspace (toEuclideanLin A) (r : ℂ)).starProjection.toLinearMap := by
  rw [HeisenbergPort.specProj_cfc, ← PaperLib.Matrix.eigenspaceProj_def]
  exact PaperLib.Matrix.IsHermitian.toEuclideanLin_eigenspaceProj hA r
private theorem joint_spectral_projection {d : Type} [Fintype d] [DecidableEq d]
    {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hab : Commute A B)
    (r t : ℝ) :
    LinearMap.IsProj (Module.End.eigenspace (toEuclideanLin A) (r : ℂ) ⊓
      Module.End.eigenspace (toEuclideanLin B) (t : ℂ)) (toEuclideanLin (specProj hA r * specProj hB t)) := by
  let EA := Module.End.eigenspace (toEuclideanLin A) (r : ℂ)
  let EB := Module.End.eigenspace (toEuclideanLin B) (t : ℂ)
  have hc : Commute (specProj hA r) (specProj hB t) := by
    simp only [HeisenbergPort.specProj_cfc]
    exact (((hab.cfc_real _).symm).cfc_real _).symm
  have hproj : LinearMap.IsProj (EA ⊓ EB) (toEuclideanLin (specProj hA r * specProj hB t)) := by
    constructor
    · intro x
      constructor
      · rw [show toEuclideanLin (specProj hA r * specProj hB t) = _ from
          Matrix.toLpLin_mul_same 2 _ _, LinearMap.comp_apply, spectral_linear_projection]
        exact EA.starProjection_apply_mem _
      · rw [hc.eq, show toEuclideanLin (specProj hB t * specProj hA r) = _ from
          Matrix.toLpLin_mul_same 2 _ _, LinearMap.comp_apply, spectral_linear_projection]
        exact EB.starProjection_apply_mem _
    · intro x hx
      rw [show toEuclideanLin (specProj hA r * specProj hB t) = _ from
        Matrix.toLpLin_mul_same 2 _ _, LinearMap.comp_apply, spectral_linear_projection,
        spectral_linear_projection]
      change EA.starProjection (EB.starProjection x) = x
      rw [Submodule.starProjection_eq_self_iff.mpr hx.2, Submodule.starProjection_eq_self_iff.mpr hx.1]
  exact hproj
theorem twoS_half_spin {n : ℕ} {s : ℝ} (hs : s ∈ spins n) : (twoS s : ℝ)/2 = s := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
  have hk' : 2*k ≤ n := by have := Finset.mem_range.mp hk; omega
  have he : 2*((n:ℝ)/2-k) = ((n-2*k : ℕ):ℝ) := by push_cast [Nat.cast_sub hk']; ring
  simp only [twoS, he, Nat.floor_natCast]
  push_cast [Nat.cast_sub hk']
  ring
private theorem map_highest_space (n : ℕ) (s : spins n) :
    (physicalSpinSector n (twoS s) ⊓ Module.End.eigenspace (toEuclideanLin (Stot n 2)) (s.val : ℂ) : Submodule ℂ _).map
      (spinBasis n).toLinearEquiv.toLinearMap =
      sector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) (twoS s) (twoS s : ℤ) := by
  let j := twoS s
  have he : (j : ℝ)/2 = s := twoS_half_spin s.property
  have hZ : (s.val : ℂ) = szEigenvalue (j : ℤ) := by
    rw [← he, szEigenvalue_def]
    push_cast
    ring
  let W := physicalSpinSector n j ⊓ Module.End.eigenspace (toEuclideanLin (Stot n 2)) (s.val : ℂ)
  have hmap : W.map (spinBasis n).toLinearEquiv.toLinearMap =
      sector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) j (j : ℤ) := by
    ext w
    obtain ⟨v,rfl⟩ := (spinBasis n).surjective w
    rw [Submodule.mem_map_equiv]
    change (spinBasis n).symm (spinBasis n v) ∈ W ↔ _
    rw [LinearIsometryEquiv.symm_apply_apply]
    change (v ∈ physicalSpinSector n j ∧ v ∈ Module.End.eigenspace _ _) ↔ _
    rw [mem_sector_iff]
    have hcas := inSpinBasis_apply (S2tot n) v
    rw [inSpinBasis_S2tot] at hcas
    have hz := cartesian_z v
    simp only [physicalSpinSector, Module.End.mem_eigenspace_iff]
    rw [hcas, ← hz, hZ]
    constructor
    · rintro ⟨hc, hs⟩
      rw [hc, hs, map_smul, map_smul]
      exact ⟨rfl, rfl⟩
    · rintro ⟨hc, hs⟩
      exact ⟨(spinBasis n).injective (hc.trans (map_smul _ _ _).symm),
        (spinBasis n).injective (hs.trans (map_smul _ _ _).symm)⟩
  exact hmap
private theorem highest_casimir_cast (n : ℕ) (s : spins n) :
    ((s.val * (s.val + 1) : ℝ) : ℂ) = casimirEigenvalue (twoS s) := by
  have he := twoS_half_spin s.property
  calc _ = ((((twoS s : ℝ)/2) * ((twoS s : ℝ)/2+1) : ℝ) : ℂ) := by rw [he]
       _ = _ := by simp [casimirEigenvalue_def]
theorem highest_range_in_sector (n : ℕ) (s : spins n) (v : EuclideanSpace ℂ (Fin n → Fin 2)) :
    (inSpinBasis n (Phigh n s)) v ∈ sector (spinHalfTensorSz n) (spinHalfTensorSp n)
      (spinHalfTensorSm n) (twoS s) (twoS s : ℤ) := by
  obtain ⟨w,rfl⟩ := (spinBasis n).surjective v
  rw [← map_highest_space, inSpinBasis_apply]
  refine ⟨_, ?_, rfl⟩
  have hx := (joint_spectral_projection (S2tot_isHermitian n) (Stot_isHermitian n 2)
    (casimir_commutes n 2) (s.val*(s.val+1)) s.val).map_mem w
  rw [highest_casimir_cast] at hx
  exact hx
theorem trace_Phigh (n : ℕ) (s : spins n) :
    (Phigh n s).trace = (Pi n s).trace / ((twoS s : ℂ) + 1) := by
  let j := twoS s
  let W := physicalSpinSector n j ⊓ Module.End.eigenspace (toEuclideanLin (Stot n 2)) (s.val : ℂ)
  have hmap := map_highest_space n s
  have hj := (joint_spectral_projection (S2tot_isHermitian n) (Stot_isHermitian n 2)
    (casimir_commutes n 2) (s.val*(s.val+1)) s.val).trace
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq, highest_casimir_cast] at hj
  have hm := ((spinBasis n).toLinearEquiv.ofSubmodules W _ hmap).finrank_eq
  have hdim := ((spinBasis n).toLinearEquiv.ofSubmodules _ _ (map_physicalSpinSector n j)).finrank_eq
  rw [(spinHalfTensorStarRep n).finrank_casimirSector_eq, ← hm] at hdim
  rw [Phigh, Pi, hj, trace_specProj, highest_casimir_cast]
  change (Module.finrank ℂ W : ℂ) = (Module.finrank ℂ (physicalSpinSector n j) : ℂ) / ((j : ℂ)+1)
  rw [hdim]
  push_cast
  field_simp
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort.Spin Sl2StarRep
open scoped ComplexOrder
private theorem raising_adjoint (n : ℕ) : (Splus n)ᴴ = Sminus n := by
  rw [← raised_adjoint, conjTranspose_conjTranspose]
theorem Eop_adjoint (n : ℕ) (s : spins n) (a b : ℕ) :
    (Eop n s a b)ᴴ = Eop n s b a := by
  rw [Eop_eq_columns n s a b, Eop_eq_columns n s b a, conjTranspose_mul, conjTranspose_conjTranspose]
private theorem raise_lower_Eop (n : ℕ) (s : ℝ) (a b : ℕ) :
    Splus n * (Sminus n * Eop n s a b) =
      (((2*s-a)*(a+1):ℝ):ℂ) • Eop n s a b := by
  unfold Eop
  simp only [Matrix.mul_smul]
  rw [smul_comm]
  congr 1
  change Splus n * (Sminus n * (rawColumn n s a * _)) = _ • (rawColumn n s a * _)
  rw [← mul_assoc (Sminus n), ← mul_assoc (Splus n), raw_step, Matrix.smul_mul]
private theorem step_sq (n : ℕ) (s : spins n) (a : ℕ) (ha : a ≤ twoS s) :
    (ladderStep s a : ℂ) ^ 2 = (((2*s.val-a)*(a+1):ℝ):ℂ) := by
  have hr : (a : ℝ) ≤ twoS s := by exact_mod_cast ha
  have hh := twoS_half_spin s.property
  rw [← Complex.ofReal_pow, ladderStep, Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hr) (by positivity))]
  congr 1
  rw [show 2*s.val = (twoS s : ℝ) by linarith]
theorem raise_mul_Eop_succ {n : ℕ} (s : spins n) {a b : ℕ}
    (ha : a < twoS s) (hb : b ≤ twoS s) :
    Splus n * Eop n s (a+1) b = (ladderStep s a : ℂ) • Eop n s a b := by
  have h := raise_lower_Eop n s a b
  rw [lower_mul_Eop ha hb, Matrix.mul_smul, ← step_sq n s a ha.le, sq, ← smul_smul] at h
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr (ladderStep_pos ha).ne') h
theorem raise_mul_Eop_zero {n : ℕ} (s : spins n) (b : ℕ) :
    Splus n * Eop n s 0 b = 0 := by
  have hp : Splus n * Phigh n s = 0 := by
    apply (inSpinBasis n).injective
    ext1 v
    simp only [map_mul, map_zero, Module.End.mul_apply, LinearMap.zero_apply, Splus, inSpinBasis_raise]
    exact ((spinHalfTensorStarRep n).mem_sector_top_iff_sp_eq_zero.mp
      (highest_range_in_sector n s v)).1
  unfold Eop
  rw [Matrix.mul_smul, pow_zero, one_mul, ← mul_assoc, hp, zero_mul, smul_zero]
theorem lower_mul_Eop_last {n : ℕ} (s : spins n) (b : ℕ) :
    Sminus n * Eop n s (twoS s) b = 0 := by
  have hh := twoS_half_spin s.property
  have h := raise_lower_Eop n s (twoS s) b
  rw [show 2*s.val-(twoS s : ℝ)=0 by linarith, zero_mul, Complex.ofReal_zero, zero_smul] at h
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_mul, raised_adjoint, mul_assoc, h, mul_zero]
theorem Eop_mul_lower_succ {n : ℕ} (s : spins n) {a b : ℕ}
    (ha : a ≤ twoS s) (hb : b < twoS s) :
    Eop n s a (b+1) * Sminus n = (ladderStep s b : ℂ) • Eop n s a b := by
  have h := congrArg Matrix.conjTranspose (raise_mul_Eop_succ s hb ha)
  have hstar : star (ladderStep s b : ℂ) = (ladderStep s b : ℂ) := Complex.conj_ofReal _
  simpa only [conjTranspose_mul, Eop_adjoint, raising_adjoint,
    conjTranspose_smul, hstar] using h
theorem Eop_mul_lower_zero {n : ℕ} (s : spins n) (a : ℕ) :
    Eop n s a 0 * Sminus n = 0 := by
  have h := congrArg Matrix.conjTranspose (raise_mul_Eop_zero s a)
  simpa only [conjTranspose_mul, Eop_adjoint, raising_adjoint,
    conjTranspose_zero] using h
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis
theorem csRow_synthesis (n : ℕ) (s : ℝ) (l : ℕ) (q : ℤ) :
    Tsph n s l q = (aS n s : ℂ) •
      ∑ a ∈ Finset.range (twoS s+1), ∑ b ∈ Finset.range (twoS s+1),
        (csRow (twoS s) l q a b : ℂ) • Eop n s a b := by
  unfold Tsph csRow tensorCG
  simp only [neg_sub]
theorem tensor_lower (n : ℕ) (s : spins n) (l : ℕ) (q : ℤ)
    (hl : l ≤ twoS s) (hq : -(l:ℤ) ≤ q) (hql : q ≤ l) :
    Sminus n * Tsph n s l q - Tsph n s l q * Sminus n =
      (-magneticStep l q : ℂ) • Tsph n s l (q-1) := by
  let d := twoS s
  let u := fun a ↦ (rowStep d a : ℂ)
  let v := fun b : ℕ ↦ if b = 0 then (0:ℂ) else (rowStep d (b-1) : ℂ)
  have hL (a : ℕ) (ha : a ≤ d) (b : ℕ) (hb : b ≤ d) :
      adL (Sminus n) (Eop n s a b) = u a • Eop n s (a+1) b - v b • Eop n s a (b-1) := by
    change Sminus n * Eop n s a b - Eop n s a b * Sminus n = _
    congr 1
    · rcases ha.eq_or_lt with rfl|hat
      · rw [lower_mul_Eop_last]
        simp [u,rowStep,d]
      · exact lower_mul_Eop hat hb
    · cases b with
      | zero => simp [v,Eop_mul_lower_zero]
      | succ b =>
        simpa [v,rowStep,ladderStep,d] using Eop_mul_lower_succ s ha (by omega : b < twoS s)
  have hc (a : ℕ) (ha : a ≤ d) (b : ℕ) (hb : b ≤ d) :
      (if a = 0 then 0 else (csRow d l q (a-1) b : ℂ) * u (a-1)) -
      (if b = d then 0 else (csRow d l q a (b+1) : ℂ) * v (b+1)) =
        (-magneticStep l q : ℂ) * (csRow d l (q-1) a b : ℂ) := by
    simpa only [u,v,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg,apply_ite,
      Complex.ofReal_zero] using congrArg Complex.ofReal (csRow_lower d l hl q hq hql a b ha hb)
  have h := lower_synthesis d (adL (Sminus n)) (Eop n s) u v
    (fun a b ↦ (csRow d l q a b : ℂ)) (fun a b ↦ (csRow d l (q-1) a b : ℂ))
    (-magneticStep l q) (by simp [u,rowStep]) (by simp [v]) hL hc
  change adL (Sminus n) (Tsph n s l q) = _
  rw [csRow_synthesis, map_smul,csRow_synthesis, h,smul_comm]
end DaviesPort.ExplicitTensors
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
theorem spinAt_eq_half (i : Fin n) (a : Fin 3) :
    spinAt i a = (1 / 2 : ℂ) • pauliAt i a := by
  ext x y
  simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp
end DaviesMissionPort
end
section
namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
variable {n : ℕ}
private theorem permU_one : permU (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp [permU, Matrix.one_apply, funext_iff]
theorem permU_mul_left (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X) x y = X (x ∘ π) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [permU, h]
  · simp
theorem permU_mul (π τ : Equiv.Perm (Fin n)) : permU π * permU τ = permU (π * τ) := by
  ext x y
  rw [permU_mul_left]
  simp only [permU, Matrix.of_apply, Function.comp_apply]
  congr 1
  apply propext
  constructor
  · exact fun h k ↦ by simpa using h (π.symm k)
  · exact fun h k ↦ by simpa using h (π k)
theorem permU_adjoint (π : Equiv.Perm (Fin n)) : (permU π)ᴴ = permU π⁻¹ := by
  ext x y
  simp only [permU, Matrix.conjTranspose_apply, Matrix.of_apply, inv_inv]
  have q : (∀ k, y k = x (π⁻¹ k)) ↔ (∀ k, x k = y (π k)) := by
    constructor
    · exact fun h k ↦ by simpa using (h (π k)).symm
    · exact fun h k ↦ by simpa using (h (π⁻¹ k)).symm
  by_cases h : ∀ k, y k = x (π⁻¹ k)
  · rw [if_pos h, if_pos (q.mp h)]
    simp
  · rw [if_neg h, if_neg (mt q.mpr h)]
    simp
theorem permU_unitary (π : Equiv.Perm (Fin n)) :
    permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change permU π * (permU π)ᴴ = 1
  rw [permU_adjoint, permU_mul, mul_inv_cancel, permU_one]
theorem tensorPow_mul (g h : Matrix Bool Bool ℂ) : tensorPow n g * tensorPow n h = tensorPow n (g*h) := by
  ext x y
  simp only [Matrix.mul_apply,tensorPow,Matrix.of_apply,← Finset.prod_mul_distrib,
    Finset.prod_univ_sum,Fintype.piFinset_univ]
theorem tensorPow_adjoint (g : Matrix Bool Bool ℂ) : (tensorPow n g)ᴴ = tensorPow n gᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]
theorem tensorPow_one : tensorPow n (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]
theorem tensorPow_unitary (g : Matrix Bool Bool ℂ) (hg : g ∈ Matrix.unitaryGroup Bool ℂ) :
    tensorPow n g ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change tensorPow n g * (tensorPow n g)ᴴ = 1
  rw [tensorPow_adjoint, tensorPow_mul, (show g * gᴴ = 1 from hg.2), tensorPow_one]
theorem tensorPow_commutes_permU (g : Matrix Bool Bool ℂ) (π : Equiv.Perm (Fin n)) :
    Commute (tensorPow n g) (permU π) := by
  change _ * _ = _ * _
  ext x y
  rw [permU_mul_left, Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def, tensorPow]
    simpa using (Equiv.prod_comp π (fun i ↦ g (x i) (y (π.symm i)))).symm
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp
theorem permU_mul_right (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (X * permU π) x y = X x (y ∘ π.symm) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp
theorem permU_local (π : Equiv.Perm (Fin n)) (i : Fin n) (a : Fin 3) :
    permU π * pauliAt i a = pauliAt (π i) a * permU π := by
  ext x y
  rw [permU_mul_left, permU_mul_right]
  simp only [pauliAt, Matrix.of_apply, Function.comp_apply, π.symm_apply_apply]
  have h : (∀ k ≠ i, x (π k) = y k) ↔ ∀ k ≠ π i, x k = y (π.symm k) := by
    constructor
    · intro hx k hk
      have hi : π.symm k ≠ i := fun he ↦ hk (by rw [← he, π.apply_symm_apply])
      simpa using hx (π.symm k) hi
    · intro hx k hk
      simpa using hx (π k) (π.injective.ne hk)
  by_cases hleft : ∀ k ≠ i, x (π k) = y k
  · rw [if_pos hleft, if_pos (h.mp hleft)]
  · rw [if_neg hleft, if_neg (mt h.mpr hleft)]
theorem permU_commutes_Stot (π : Equiv.Perm (Fin n)) (a : Fin 3) :
    Commute (permU π) (Stot n a) := by
  change _ * _ = _ * _
  simp only [Stot, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, permU_local]
  exact congrArg _ (Equiv.sum_comp π (fun i ↦ pauliAt i a * permU π))
theorem permU_commutes_casimir (π : Equiv.Perm (Fin n)) :
    Commute (permU π) (S2tot n) := by
  unfold S2tot
  exact Commute.sum_right _ _ _ fun a _ ↦
    (permU_commutes_Stot π a).mul_right (permU_commutes_Stot π a)
theorem symmetry_unitary (U : Matrix.specialUnitaryGroup Bool ℂ) (π : Equiv.Perm (Fin n)) :
    tensorPow n U.val * permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  (Matrix.unitaryGroup _ _).mul_mem (tensorPow_unitary _ U.property.1) (permU_unitary π)
noncomputable def symmetryRep (n : ℕ) :
    Matrix.specialUnitaryGroup Bool ℂ × Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n → Bool) ℂ where
  toFun p := ⟨tensorPow n p.1.val * permU p.2, symmetry_unitary p.1 p.2⟩
  map_one' := by
    apply Subtype.ext
    change tensorPow n 1 * permU 1 = 1
    rw [tensorPow_one, permU_one, one_mul]
  map_mul' p q := by
    apply Subtype.ext
    change tensorPow n (p.1.val * q.1.val) * permU (p.2 * q.2) =
      (tensorPow n p.1.val * permU p.2) * (tensorPow n q.1.val * permU q.2)
    rw [← tensorPow_mul, ← permU_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (tensorPow n q.1.val), (tensorPow_commutes_permU q.1.val p.2).eq,
      mul_assoc]
end DaviesPort.SpinSymmetry
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis
theorem permutation_commutes_tensor (n : ℕ) (s : ℝ) (ℓ : ℕ) (q : ℤ) :
    Tsph n s ℓ q ∈ commSn n := by
  rw [commSn, Submodule.mem_iInf]
  intro π
  change permU π * Tsph n s ℓ q - Tsph n s ℓ q * permU π = 0
  apply sub_eq_zero.mpr
  change Commute (permU π) _
  have ht := SpinSymmetry.permU_commutes_Stot π
  have hp : Commute (permU π) (Phigh n s) := by
    unfold Phigh Pi
    simp only [HeisenbergPort.specProj_cfc]
    exact ((SpinSymmetry.permU_commutes_casimir π).symm.cfc_real _).symm.mul_right
      ((ht 2).symm.cfc_real _).symm
  have hm : Commute (permU π) (Sminus n) :=
    (ht 0).sub_right ((ht 1).smul_right _)
  have hplus : Commute (permU π) (Splus n) :=
    (ht 0).add_right ((ht 1).smul_right _)
  unfold Tsph
  apply Commute.smul_right
  apply Commute.sum_right
  intro a _
  apply Commute.sum_right
  intro b _
  apply Commute.smul_right
  exact (((hm.pow_right a).mul_right hp).mul_right (hplus.pow_right b)).smul_right _
theorem projector_tensor (n : ℕ) (s : spins n) (l : ℕ) (q : ℤ) :
    Pi n s * Tsph n s l q = Tsph n s l q := by
  have hc (a : Fin 3) : Commute (Pi n s) (Stot n a) := by
    rw [spinProj_eq_cfc]
    exact (casimir_commutes n a).cfc_real _
  have hm : Commute (Pi n s) (Sminus n) :=
    (hc 0).sub_right ((hc 1).smul_right _)
  have hi : Pi n s * Phigh n s = Phigh n s := by
    rw [Phigh, ← mul_assoc, ScalarSector.spin_proj_mul n s s, if_pos rfl]
  have he (a b : ℕ) : Pi n s * Eop n s a b = Eop n s a b := by
    unfold Eop
    rw [Matrix.mul_smul, ← mul_assoc, ← mul_assoc, (hm.pow_right a).eq,
      mul_assoc (Sminus n ^ a) (Pi n s), hi]
  unfold Tsph
  simp only [Matrix.mul_smul, Finset.mul_sum, he]
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis
private theorem ad_mul_weight {n : ℕ} (Z X Y : Op n) (a b : ℂ)
    (hx : Z*X-X*Z = a • X) (hy : Z*Y-Y*Z = b • Y) :
    Z*(X*Y)-(X*Y)*Z = (a+b) • (X*Y) := by
  calc _ = (Z*X-X*Z)*Y + X*(Z*Y-Y*Z) := by noncomm_ring
       _ = _ := by rw [hx,hy,Matrix.smul_mul,Matrix.mul_smul,add_smul]
private theorem ad_pow_weight {n : ℕ} (Z X : Op n) (a : ℂ)
    (h : Z*X-X*Z = a • X) (k : ℕ) :
    Z*X^k-X^k*Z = ((k : ℂ)*a) • X^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ad_mul_weight _ _ _ _ _ ih h, Nat.cast_succ, add_mul, one_mul]
private theorem ad_eop (n : ℕ) (s : ℝ) (a b : ℕ) :
    Stot n 2 * Eop n s a b - Eop n s a b * Stot n 2 =
      ((b : ℂ)-a) • Eop n s a b := by
  let Z := Stot n 2
  obtain ⟨_,hyz,hzx⟩ := Stot_commutators n
  have hm : Z*Sminus n-Sminus n*Z = (-1 : ℂ) • Sminus n := by
    dsimp only [Z,Sminus]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) hzx + Complex.I • hyz
  have hp : Z*Splus n-Splus n*Z = (1 : ℂ) • Splus n := by
    dsimp only [Z,Splus]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
    linear_combination (norm := (match_scalars <;> ring_nf <;> simp)) hzx - Complex.I • hyz
  have hc : Commute Z (Phigh n s) := by
    unfold Phigh Pi
    simp only [HeisenbergPort.specProj_cfc]
    exact ((casimir_commutes n 2).cfc_real _).symm.mul_right
      ((Commute.refl Z).cfc_real _).symm
  have hz : Z * Phigh n s - Phigh n s * Z = (0 : ℂ) • Phigh n s := by simp [hc.eq]
  have hprod := ad_mul_weight Z _ _ _ _ (ad_mul_weight Z _ _ _ _
    (ad_pow_weight Z (Sminus n) (-1) hm a) hz) (ad_pow_weight Z (Splus n) 1 hp b)
  unfold Eop
  change Z * _ - _ * Z = _
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hprod, smul_comm]
  congr 2
  ring
theorem tensor_weight (n : ℕ) (s : ℝ) (l : ℕ) (q : ℤ) :
    Stot n 2 * Tsph n s l q - Tsph n s l q * Stot n 2 = (q : ℂ) • Tsph n s l q := by
  unfold Tsph
  rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,smul_comm]
  congr 1
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ad_eop, smul_comm]
  by_cases h : q = (b : ℤ) - a
  · rw [h]
    push_cast
    rfl
  · have hzero : cgD (twoS s) ((twoS s : ℤ)-2*a) (twoS s) (-((twoS s : ℤ)-2*b))
        (2*l) (2*q) = 0 := by
      unfold cgD
      rw [if_neg]
      rintro ⟨hw,-⟩
      omega
    rw [hzero]
    simp
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis
private theorem trace_ad_shift {n : ℕ} {Z : Op n} (hZ : Z.IsHermitian) (X Y : Op n) :
    trace ((adL Z X)ᴴ * Y) = trace (Xᴴ * adL Z Y) := by
  change trace ((Z*X-X*Z)ᴴ*Y) = trace (Xᴴ*(Z*Y-Y*Z))
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hZ.eq,
    sub_mul,mul_sub,trace_sub,trace_sub,mul_assoc,trace_mul_cycle]
  simp only [mul_assoc]
  rw [← mul_assoc Y, Matrix.trace_mul_comm (Y*Z) Xᴴ]
private theorem spin_casimir_apply (n : ℕ) (X : Op n) :
    (-2 : ℂ) • Lsu2 n X = ∑ a : Fin 3, adL (Stot n a) (adL (Stot n a) X) := by
  simp [Lsu2, LinearMap.sum_apply,Finset.smul_sum,smul_smul]
private theorem trace_casimir_shift {n : ℕ} (X Y : Op n) :
    trace (((-2 : ℂ) • Lsu2 n X)ᴴ * Y) = trace (Xᴴ * ((-2 : ℂ) • Lsu2 n Y)) := by
  simp only [spin_casimir_apply,conjTranspose_sum,Finset.sum_mul,Finset.mul_sum,trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [trace_ad_shift (Stot_isHermitian _ _),trace_ad_shift (Stot_isHermitian _ _)]
theorem tensor_trace_orthogonal_of_rank (n : ℕ) (s t : spins n) (l k : ℕ) (q r : ℤ)
    (hd : ((s:ℝ),l,q) ≠ ((t:ℝ),k,r))
    (hx : (-2 : ℂ) • Lsu2 n (Tsph n s l q) = ((l*(l+1) : ℕ):ℂ) • Tsph n s l q)
    (hy : (-2 : ℂ) • Lsu2 n (Tsph n t k r) = ((k*(k+1) : ℕ):ℂ) • Tsph n t k r) :
    trace ((Tsph n s l q)ᴴ * Tsph n t k r) = 0 := by
  let X := Tsph n s l q
  let Y := Tsph n t k r
  change trace (Xᴴ*Y) = 0
  by_cases hst : s=t
  · subst t
    by_cases hl : l=k
    · subst k
      have hqr : q ≠ r := by intro he; subst r; exact hd rfl
      have hh := trace_ad_shift (Stot_isHermitian n 2) X Y
      change trace ((Stot n 2 * X - X * Stot n 2)ᴴ * Y) =
        trace (Xᴴ*(Stot n 2 * Y - Y * Stot n 2)) at hh
      rw [tensor_weight,tensor_weight] at hh
      simp only [conjTranspose_smul,starRingEnd_apply,star_intCast,Matrix.smul_mul,
        Matrix.mul_smul,trace_smul,smul_eq_mul] at hh
      have he : ((q:ℂ)-(r:ℂ)) * trace (Xᴴ*Y) = 0 := by rw [sub_mul,hh,sub_self]
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hqr))
    · have hne : l*(l+1) ≠ k*(k+1) := by intro he; rcases lt_or_gt_of_ne hl with h|h <;> nlinarith
      have hh := trace_casimir_shift X Y
      rw [hx,hy] at hh
      simp only [conjTranspose_smul,starRingEnd_apply,star_natCast,Matrix.smul_mul,
        Matrix.mul_smul,trace_smul,smul_eq_mul] at hh
      have he : (((l*(l+1):ℕ):ℂ)-((k*(k+1):ℕ):ℂ)) * trace (Xᴴ*Y) = 0 := by
        rw [sub_mul,hh,sub_self]
      exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))
  · have hX : Pi n s * X = X := projector_tensor n s l q
    have hY : Pi n t * Y = Y := projector_tensor n t k r
    have hP : (Pi n s).IsHermitian := by rw [spinProj_eq_cfc]; exact isSelfAdjoint_iff.mp (cfc_predicate _ _)
    rw [← hX,← hY,conjTranspose_mul,hP.eq,mul_assoc,← mul_assoc (Pi n s),
      ScalarSector.spin_proj_mul n s t,if_neg hst,zero_mul,mul_zero,trace_zero]
end DaviesPort.ExplicitTensors
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis
end DaviesPort.ExplicitTensors
end
section
namespace DaviesMissionPort
open Matrix Sl2StarRep MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace ComplexConjugate ComplexOrder
@[simp] private theorem adL_apply {d : Type} [Fintype d] [DecidableEq d] (A X : Matrix d d ℂ) :
    adL A X = A * X - X * A := rfl
private theorem variational_RankSpectrum_adjoint_commutator {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) :
    adL A ∘ₗ adL B - adL B ∘ₗ adL A =
      adL (A * B - B * A) := by
  ext1 X
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, adL_apply]
  noncomm_ring
private theorem variational_RankSpectrum_adjoint_smul {d : Type} [Fintype d] [DecidableEq d] (c : ℂ) (A : Matrix d d ℂ) :
    adL (c • A) = c • adL A := by
  ext1 X
  simp only [LinearMap.smul_apply, adL_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
private theorem variational_RankSpectrum_cartesian_starRep (X Y Z : Module.End ℂ E)
    (hx : X.IsSymmetric) (hy : Y.IsSymmetric) (hz : Z.IsSymmetric)
    (hxy : X ∘ₗ Y - Y ∘ₗ X = Complex.I • Z)
    (hyz : Y ∘ₗ Z - Z ∘ₗ Y = Complex.I • X)
    (hzx : Z ∘ₗ X - X ∘ₗ Z = Complex.I • Y) :
    IsSl2StarRep Z (X + Complex.I • Y) (X - Complex.I • Y) where
  sz_isSymmetric := hz
  sp_adjoint_sm u v := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, inner_add_left,
      inner_smul_left, inner_sub_right, inner_smul_right, Complex.conj_I, hx u v, hy u v]
    ring
  comm_sp_sm := by
    calc
      _ = (-2 * Complex.I) • (X ∘ₗ Y - Y ∘ₗ X) := by
        simp only [LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_sub,
          LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hxy, smul_smul]; simp [mul_assoc]
  comm_sz_sp := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) - Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module
  comm_sz_sm := by
    calc
      _ = (Z ∘ₗ X - X ∘ₗ Z) + Complex.I • (Y ∘ₗ Z - Z ∘ₗ Y) := by
        simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
        module
      _ = _ := by rw [hzx, hyz, smul_smul, Complex.I_mul_I]; module
private theorem variational_RankSpectrum_cartesian_casimir (X Y Z : Module.End ℂ E) :
    casimirOp Z (X + Complex.I • Y) (X - Complex.I • Y) = X ^ 2 + Y ^ 2 + Z ^ 2 := by
  rw [casimirOp_def]
  simp only [sq, Module.End.mul_eq_comp, LinearMap.add_comp, LinearMap.sub_comp, LinearMap.comp_add,
    LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul]
  match_scalars <;> ring_nf
  simp
end
def downCount {n : ℕ} (b : Fin n → Bool) : ℕ := (Finset.univ.filter fun i ↦ b i = true).card
namespace ObservableHilbert
noncomputable scoped instance instObservableNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixNormedAddCommGroup (1 : Op n) Matrix.PosDef.one
noncomputable scoped instance instObservableInnerProductSpace (n : ℕ) :
    InnerProductSpace ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Matrix.toMatrixInnerProductSpace (1 : Op n) Matrix.PosSemidef.one
end ObservableHilbert
open scoped ObservableHilbert
noncomputable abbrev adjointAxis (n : ℕ) (a : Fin 3) := adL (Stot n a)
theorem observableSl2StarRep (n : ℕ) :
    IsSl2StarRep (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) := by
  let J := fun a ↦ adL (Stot n a)
  have sym (a) : (J a).IsSymmetric := by
    intro A B
    change (B * 1 * (adL (Stot n a) A)ᴴ).trace =
      (adL (Stot n a) B * 1 * Aᴴ).trace
    simp only [adL_apply, mul_one, conjTranspose_sub, conjTranspose_mul,
      (Stot_isHermitian n a).eq, Matrix.mul_sub, Matrix.sub_mul, trace_sub]
    rw [← Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  obtain ⟨hxy, hyz, hzx⟩ := DaviesPort.Stot_commutators n
  exact variational_RankSpectrum_cartesian_starRep (J 0) (J 1) (J 2) (sym 0) (sym 1) (sym 2)
    (by dsimp only [J]; rw [variational_RankSpectrum_adjoint_commutator, hxy, variational_RankSpectrum_adjoint_smul])
    (by dsimp only [J]; rw [variational_RankSpectrum_adjoint_commutator, hyz, variational_RankSpectrum_adjoint_smul])
    (by dsimp only [J]; rw [variational_RankSpectrum_adjoint_commutator, hzx, variational_RankSpectrum_adjoint_smul])
theorem physical_adjoint_casimir (n : ℕ) :
    casimirOp (adjointAxis n 2) (adjointAxis n 0 + Complex.I • adjointAxis n 1)
      (adjointAxis n 0 - Complex.I • adjointAxis n 1) = (-2 : ℂ) • Lsu2 n := by
  rw [variational_RankSpectrum_cartesian_casimir, Lsu2, Finset.smul_sum, Fin.sum_univ_three]
  simp only [smul_smul, show (-2 : ℂ) * (-(1 / 2)) = 1 by norm_num, one_smul,
    pow_two, Module.End.mul_eq_comp,adjointAxis]
end DaviesMissionPort
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
open scoped DaviesMissionPort.ObservableHilbert
theorem lower_ad_eq (n : ℕ) :
    adjointAxis n 0 - Complex.I • adjointAxis n 1 = adL (Sminus n) := by
  ext1 X
  change (Stot n 0 * X - X * Stot n 0) - Complex.I • (Stot n 1 * X - X * Stot n 1) =
    (Stot n 0 - Complex.I • Stot n 1)*X - X*(Stot n 0 - Complex.I • Stot n 1)
  simp only [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  abel
theorem valid_weight_induction {l : ℕ} {P : ℤ → Prop} (ht : P l)
    (step : ∀ r, -(l:ℤ)<r → r≤l → P r → P (r-1)) (q : ℤ)
    (hmin : -(l:ℤ) ≤ q) (hmax : q ≤ l) : P q := by
  have hh (j : ℕ) (hj : (j:ℤ) ≤ 2*l) : P ((l:ℤ)-j) := by
    induction j with
    | zero => simpa only [Nat.cast_zero,sub_zero] using ht
    | succ j ih =>
      have h := step ((l:ℤ)-j) (by omega) (by omega) (ih (by omega))
      simpa only [Nat.cast_succ,sub_add_eq_sub_sub] using h
  simpa only [Int.toNat_of_nonneg (show (0:ℤ) ≤ l-q by omega),sub_sub_cancel] using
    hh ((l:ℤ)-q).toNat (by omega)
theorem tensor_rank_of_highest (n : ℕ) (s : spins n) (l : ℕ)
    (hl : l ≤ twoS s)
    (ht : (-2:ℂ) • Lsu2 n (Tsph n s l l) = ((l*(l+1):ℕ):ℂ) • Tsph n s l l)
    (q : ℤ) (hmin : -(l:ℤ) ≤ q) (hmax : q ≤ l) :
    (-2:ℂ) • Lsu2 n (Tsph n s l q) = ((l*(l+1):ℕ):ℂ) • Tsph n s l q := by
  let C := (-2:ℂ) • Lsu2 n
  let M := adL (Sminus n)
  let X := Tsph n s l
  let k : ℂ := (l*(l+1):ℕ)
  have hcomm := (observableSl2StarRep n).comm_casimirOp_sm
  rw [physical_adjoint_casimir,lower_ad_eq] at hcomm
  have step (r : ℤ) (hr : -(l:ℤ)<r) (hr' : r≤l) (h : C (X r) = k • X r) :
      C (X (r-1)) = k • X (r-1) := by
    have h1 : M (X r) = (-magneticStep l r : ℂ) • X (r-1) :=
      tensor_lower n s l r hl hr.le hr'
    have h2 : C (M (X r)) = M (C (X r)) := DFunLike.congr_fun hcomm (X r)
    rw [h,h1,map_smul,map_smul,h1,smul_comm k] at h2
    have hr1 : (0:ℝ) < l+r := by exact_mod_cast (show (0:ℤ)<l+r by omega)
    have hr2 : (0:ℝ) < l-r+1 := by exact_mod_cast (show (0:ℤ)<l-r+1 by omega)
    have hp : 0 < magneticStep l r := Real.sqrt_pos.mpr (mul_pos hr1 hr2)
    exact smul_right_injective _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hp.ne')) h2
  change C (X q) = k • X q
  apply valid_weight_induction (P := fun r ↦ C (X r) = k • X r) _ step q hmin hmax
  simpa only [C,k,X,LinearMap.smul_apply] using ht
open Sl2StarRep
open scoped InnerProductSpace
private theorem hs_self_trace (n : ℕ) (X : Op n) : ⟪X,X⟫_ℂ = trace (Xᴴ*X) := by
  change trace (X*1*Xᴴ) = trace (Xᴴ*X)
  rw [mul_one,trace_mul_comm]
theorem tensor_trace_of_highest (n : ℕ) (s : spins n) (l : ℕ) (hl : l ≤ twoS s)
    (hrank : ∀ r, -(l:ℤ)≤r → r≤l → (-2:ℂ) • Lsu2 n (Tsph n s l r) =
      ((l*(l+1):ℕ):ℂ) • Tsph n s l r)
    (ht : trace ((Tsph n s l l)ᴴ*Tsph n s l l) = 1)
    (q : ℤ) (hmin : -(l:ℤ) ≤ q) (hmax : q ≤ l) :
    trace ((Tsph n s l q)ᴴ*Tsph n s l q) = 1 := by
  let X := Tsph n s l
  apply valid_weight_induction (P := fun r ↦ trace ((X r)ᴴ*X r) = 1) ht _ q hmin hmax
  intro r hr hr' hnorm
  let Z := adjointAxis n 2
  let P := adjointAxis n 0 + Complex.I • adjointAxis n 1
  let M := adjointAxis n 0 - Complex.I • adjointAxis n 1
  have hmem : X r ∈ sector Z P M (2*l) (2*r) := by
    apply mem_sector_iff.mpr
    constructor
    · dsimp only [Z,P,M]
      rw [physical_adjoint_casimir,LinearMap.smul_apply,hrank r hr.le hr',casimirEigenvalue_def]
      congr 1
      push_cast
      ring
    · change (Stot n 2 * Tsph n s l r - Tsph n s l r * Stot n 2) = _
      rw [tensor_weight,szEigenvalue_def]
      congr 1
      push_cast
      ring
  have h1 : M (X r) = (-magneticStep l r : ℂ) • X (r-1) := by
    dsimp only [M]
    rw [lower_ad_eq]
    exact tensor_lower n s l r hl hr.le hr'
  have hp : (0:ℝ)<l+r := by exact_mod_cast (show (0:ℤ)<l+r by omega)
  have hp' : (0:ℝ)<l-r+1 := by exact_mod_cast (show (0:ℤ)<l-r+1 by omega)
  have hs : magneticStep l r ^ 2 = raiseCoeff (2*l) (2*r-2) := by
    rw [magneticStep,Real.sq_sqrt (mul_nonneg hp.le hp'.le),raiseCoeff_def]
    push_cast
    ring
  have hn : (magneticStep l r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hp hp')).ne'
  have hh : ⟪P (M (X r)),X r⟫_ℂ = ⟪M (X r),M (X r)⟫_ℂ :=
    (observableSl2StarRep n).sp_adjoint_sm _ _
  rw [(observableSl2StarRep n).sp_sm_eq_smul_of_mem_sector hmem,h1,
    inner_smul_left,inner_smul_left,inner_smul_right,hs_self_trace,hs_self_trace,hnorm,← hs] at hh
  simp only [map_neg,Complex.ofReal_pow,Complex.conj_ofReal,map_pow,mul_one,neg_mul,mul_neg,neg_neg] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination -hh
end DaviesPort.ExplicitTensors
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
open scoped ComplexOrder
private abbrev hs {d : Type*} [Fintype d] (A B : Matrix d d ℂ) := (Aᴴ * B).trace
section
variable {d : Type*} [Fintype d]
private theorem hs_comm (L A B : Matrix d d ℂ) :
    hs (spinAdjoint L A) B = hs A (spinAdjoint Lᴴ B) := by
  simp only [hs, spinAdjoint_apply, conjTranspose_sub, conjTranspose_mul, sub_mul, mul_sub,
    trace_sub, mul_assoc]
  rw [← Matrix.trace_mul_cycle' Aᴴ B Lᴴ]
private theorem hs_left (L A B : Matrix d d ℂ) : hs (L * A) B = hs A (Lᴴ * B) := by
  simp [hs, mul_assoc]
private theorem hs_right (Z A : Matrix d d ℂ) (hZ : Z.IsHermitian) :
    hs (A * Z) A = hs A (A * Z) := by
  simp only [hs, conjTranspose_mul, hZ.eq, mul_assoc]
  rw [← Matrix.trace_mul_cycle' Aᴴ A Z]
private theorem adj_mul (L A B : Matrix d d ℂ) :
    spinAdjoint L (A * B) = spinAdjoint L A * B + A * spinAdjoint L B := by
  simp only [spinAdjoint_apply]
  noncomm_ring
private theorem hs_coefficients (l : ℕ) (c : ℂ) (Z R T B : Matrix d d ℂ)
    (hZ : Z.IsHermitian) (hRT : R * T = B) (hcomm : spinAdjoint R T = 0)
    (hU : spinAdjoint Rᴴ B =
      (-(l + 1) : ℂ) • ((2 : ℂ) • (T * Z) + (l : ℂ) • T))
    (hUU : spinAdjoint R (spinAdjoint Rᴴ B) = ((2 : ℂ) * (l + 1)) • B)
    (hZT : Z * T = T * Z + (l : ℂ) • T)
    (hCas : Rᴴ * R * T = c • T - Z * (Z * T) - Z * T) :
    (2 * l + 3 : ℂ) * hs B B =
      ((l + 1) : ℂ) * (c - (l : ℂ) * (l + 2)/4) * 2 * hs T T := by
  have first := hs_comm Rᴴ B T
  rw [conjTranspose_conjTranspose, hcomm, hU] at first
  have second := hs_comm Rᴴ B (spinAdjoint Rᴴ B)
  rw [conjTranspose_conjTranspose, hUU, hU] at second
  have third : hs B B = hs T (c • T - Z * (Z * T) - Z * T) := by
    rw [← hCas, ← hRT, hs_left, mul_assoc]
  have hr := hs_right Z T hZ
  have hz2 : hs T (Z * (Z * T)) = hs (Z * T) (Z * T) := by
    rw [hs_left, hZ.eq]
  simp only [hs, neg_add_rev, smul_add, conjTranspose_add, conjTranspose_smul, star_add, star_neg,
    star_one, star_natCast, star_ofNat, conjTranspose_mul, add_mul, smul_mul, trace_add, trace_smul,
    smul_eq_mul, neg_mul,
    one_mul, mul_zero, trace_zero, mul_add, Matrix.mul_smul, mul_neg, neg_neg, mul_one]
    at first second
  simp only [hs, mul_sub, trace_sub, Matrix.mul_smul, trace_smul, smul_eq_mul] at third
  change (Tᴴ * (Z * (Z * T))).trace = _ at hz2
  rw [hz2] at third
  simp only [hZT, hs, conjTranspose_add, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    add_mul, mul_add, trace_add, trace_smul, star_natCast, smul_eq_mul] at third
  simp only [hs] at hr ⊢
  rw [hr] at third
  simp only [conjTranspose_mul] at third hr
  rw [hr] at first second
  have hl : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  apply mul_left_cancel₀ hl
  linear_combination (norm := ring) ((l : ℂ)+1)^2 * 2 * third - second / 2 + ((l : ℂ)+1)^2 * first
end
noncomputable def highestTowerNormSq (n : ℕ+) (u : SpinLevel n) (l : ℕ) : ℝ :=
  let T := spinLevelProjector n u * raisingSpin n ^ l
  (Tᴴ * T).trace.re
theorem highestTowerNormSq_succ (n : ℕ+) (u : SpinLevel n) (l : ℕ) :
    let j := (twiceSectorSpin n u : ℝ)
    (2 * l + 3) * highestTowerNormSq n u (l + 1) =
      (l + 1) * (j-l) * (j+l+2) / 2 * highestTowerNormSq n u l := by
  let P := spinLevelProjector n u
  let Z := collectiveSpin n 2
  let R := raisingSpin n
  let T (k : ℕ) := P * R ^ k
  let c := (((twiceSectorSpin n u / 2 : ℝ) * (twiceSectorSpin n u / 2 + 1) : ℝ) : ℂ)
  have hP (a : Fin 3) := spinLevelProjector_commute_axis n u a
  have hPR : Commute P R := by
    change _ * (_ + _ • _) = (_ + _ • _) * _
    simp only [P, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, (hP 0).eq, (hP 1).eq]
  have herm : Pᴴ = P := (spinProjector_isStarProjection n _).isSelfAdjoint
  have hPL : Rᴴ * P = P * Rᴴ := by
    simpa only [conjTranspose_mul, herm] using congrArg Matrix.conjTranspose hPR.eq
  have hsucc (k) : R * T k = T (k+1) := by
    dsimp [T]
    rw [← mul_assoc, ← hPR.eq, mul_assoc, ← pow_succ']
  have hRT (k) : spinAdjoint R (T k) = 0 := by
    rw [spinAdjoint_apply, hsucc]
    simp [T, pow_succ, mul_assoc]
  have hZ (k) : spinAdjoint Z (T k) = (k : ℂ) • T k := by
    dsimp only [T]
    have hzP : spinAdjoint Z P = 0 := sub_eq_zero.mpr (hP 2).symm.eq
    rw [adj_mul, hzP,
      zero_mul, zero_add, show spinAdjoint Z (R ^ k) = _ from raising_pow_comm_z n k,
      Matrix.mul_smul]
  have hU : spinAdjoint Rᴴ (T (l + 1)) = (-(l + 1) : ℂ) •
      ((2 : ℂ) • (T l * Z) + (l : ℂ) • T l) := by
    dsimp only [T]
    have hlP : spinAdjoint Rᴴ P = 0 := sub_eq_zero.mpr hPL
    rw [adj_mul, hlP, zero_mul, zero_add,
      show spinAdjoint Rᴴ (R ^ (l + 1)) = _ from lowering_comm_raising_pow n l]
    simp [R, Z, mul_add, mul_assoc]
  have hUU : spinAdjoint R (spinAdjoint Rᴴ (T (l + 1))) = (2 * ((l : ℂ)+1)) • T (l + 1) := by
    have jac : spinAdjoint R (spinAdjoint Rᴴ (T (l + 1))) =
        spinAdjoint (spinAdjoint R Rᴴ) (T (l + 1)) +
          spinAdjoint Rᴴ (spinAdjoint R (T (l + 1))) := by
      simp only [spinAdjoint_apply]
      noncomm_ring
    have hrl : spinAdjoint R Rᴴ = (2 : ℂ) • Z := by
      have hh := lowering_comm_raising n
      change spinAdjoint Rᴴ R = (-2 : ℂ) • Z at hh
      rw [spinAdjoint_apply] at hh ⊢
      rw [← neg_sub (Rᴴ * R), hh, neg_smul, neg_neg]
    rw [jac, hRT, map_zero, add_zero, hrl, spinAdjoint_apply, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_sub, ← spinAdjoint_apply, hZ, smul_smul, Nat.cast_succ]
  have hC : totalSpinSquared n * P = c • P := by
    have hC' : P * totalSpinSquared n = c • P := spinProjector_mul_casimir n _
    have hh := congrArg Matrix.conjTranspose hC'
    simpa [Matrix.conjTranspose_smul, herm, (totalSpinSquared_isHermitian n).eq, c] using hh
  have hCas : Rᴴ * R * T l = c • T l - Z * (Z * T l) - Z * T l := by
    rw [show Rᴴ * R = _ from lowering_mul_raising n]
    simp only [Z, T, sub_mul, pow_two, ← mul_assoc, hC, Matrix.smul_mul]
  have eq := hs_coefficients l c Z R (T l) (T (l + 1)) (collectiveSpin_isHermitian n 2)
    (hsucc l) (hRT l) hU hUU (sub_eq_iff_eq_add'.mp (hZ l)) hCas
  have realEq := congrArg Complex.re eq
  change _ * (hs (T (l + 1)) (T (l + 1))).re = _ * (hs (T l) (T l)).re
  simp [c, Complex.mul_re, Complex.mul_im] at realEq
  linear_combination realEq
theorem highestTowerNormSq_eq_zero_iff (n : ℕ+) (u : SpinLevel n) (l : ℕ) :
    highestTowerNormSq n u l = 0 ↔ spinLevelProjector n u * raisingSpin n ^ l = 0 := by
  let T := spinLevelProjector n u * raisingSpin n ^ l
  have hp := Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self T).trace_nonneg
  change (Tᴴ * T).trace.re = 0 ↔ T = 0
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := T)]
  exact ⟨fun h ↦ Complex.ext h hp.2.symm, fun h ↦ congrArg Complex.re h⟩
theorem projected_raising_eq_zero (n : ℕ+) (u : SpinLevel n) {l : ℕ}
    (hl : twiceSectorSpin n u < l) : spinLevelProjector n u * raisingSpin n ^ l = 0 := by
  let j := twiceSectorSpin n u
  have eq := highestTowerNormSq_succ n u j
  change (2 * (j : ℝ) + 3) * highestTowerNormSq n u (j+1) =
    ((j : ℝ)+1) * ((j : ℝ)-j) * ((j : ℝ)+j+2) / 2 * highestTowerNormSq n u j at eq
  have hz := (highestTowerNormSq_eq_zero_iff n u (j+1)).mp
    ((mul_eq_zero.mp (by simpa only [sub_self, mul_zero, zero_mul, zero_div] using eq)).resolve_left
      (by positivity : (2 * (j : ℝ) + 3) ≠ 0))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ l from hl)
  rw [hk, pow_add, ← mul_assoc, hz, zero_mul]
theorem highestTowerNormSq_zero (n : ℕ+) (u : SpinLevel n) :
    highestTowerNormSq n u 0 = spinSectorDimension u.val (twiceSectorSpin n u) := by
  simp only [highestTowerNormSq, pow_zero, mul_one,
    show (spinLevelProjector n u)ᴴ = spinLevelProjector n u from
      (spinProjector_isStarProjection n _).isSelfAdjoint, spinLevelProjector_mul, ite_true]
  rw [spinLevelProjector, trace_spinProjector_level, Complex.natCast_re]
theorem highestTowerNormSq_pos (n : ℕ+) (u : SpinLevel n) {l : ℕ}
    (h : l ≤ twiceSectorSpin n u) : 0 < highestTowerNormSq n u l := by
  have hn := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self
    (spinLevelProjector n u * raisingSpin n ^ l)).trace_nonneg).1
  exact lt_of_le_of_ne hn fun hz ↦ projected_raising_ne_zero n l ⟨u,h⟩
    ((highestTowerNormSq_eq_zero_iff n u l).mp hz.symm)
theorem highestTowerNormSq_adjacent (n : ℕ+) (s t : SpinLevel n)
    (h : twiceSectorSpin n t = twiceSectorSpin n s + 2) (l : ℕ) :
    let j := (twiceSectorSpin n s : ℝ)
    (highestTowerNormSq n t l * highestTowerNormSq n s 0) * ((j+1-l)*(j+2-l)*(j+3)) =
      (highestTowerNormSq n s l * highestTowerNormSq n t 0) * ((j+1)*(j+l+3)*(j+l+2)) := by
  intro j
  induction l with
  | zero => push_cast; ring
  | succ l ih =>
    let N := highestTowerNormSq n
    have hs := highestTowerNormSq_succ n s l
    have ht := highestTowerNormSq_succ n t l
    change (2*l+3 : ℝ) * N s (l+1) = (l+1) * (j-l) * (j+l+2) / 2 * N s l at hs
    have hcast : (twiceSectorSpin n t : ℝ) = j+2 := by
      change _ = (twiceSectorSpin n s : ℝ) + 2
      exact_mod_cast h
    dsimp only at ht
    rw [hcast] at ht
    change _ * N t (l+1) = _ * N t l at ht
    push_cast
    apply mul_left_cancel₀ (by positivity : (2*l+3 : ℝ) ≠ 0)
    linear_combination (norm := ring) N s 0 * (j-l) * (j+1-l) * (j+3) * ht -
      N t 0 * (j+1) * (j+l+4) * (j+l+3) * hs + (l+1 : ℝ) * (j-l) * (j+l+4) / 2 * ih
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
noncomputable def spinLevelDensity (n : ℕ+) (β : ℝ) (u : SpinLevel n) : ℝ :=
  Real.exp (-β * spinLevelEnergy n u) / thermalPartition (workingHamiltonian n) β
private noncomputable abbrev hsSq {d : Type*} [Fintype d] (A : Matrix d d ℂ) : ℝ :=
  (Aᴴ * A).trace.re
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix ComplexConjugate
open scoped ComplexOrder
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
noncomputable def highestHSVector (n : ℕ+) (l : ℕ) (u : SpinLevel n) : BitObs[(n : ℕ)] :=
  (((Real.sqrt (highestTowerNormSq n u l))⁻¹ : ℝ) : ℂ) •
    (spinLevelProjector n u * raisingSpin n ^ l)
noncomputable def highestKMSVector (n : ℕ+) (β : ℝ) (l : ℕ) (u : SpinLevel n) :
    BitObs[(n : ℕ)] :=
  (((Real.sqrt (spinLevelDensity n β u))⁻¹ : ℝ) : ℂ) • highestHSVector n l u
theorem highestHSVector_block (n : ℕ+) (l : ℕ) (u v : SpinLevel n) :
    spinLevelProjector n v * highestHSVector n l u =
        (if v = u then highestHSVector n l u else 0) ∧
      highestHSVector n l u * spinLevelProjector n v =
        (if v = u then highestHSVector n l u else 0) := by
  let P := spinLevelProjector n
  let R := raisingSpin n
  have hp : Commute (P v) R := (spinLevelProjector_commute_axis n v 0).add_right
    ((spinLevelProjector_commute_axis n v 1).smul_right Complex.I)
  constructor
  · simp only [highestHSVector, Matrix.mul_smul, ← mul_assoc, spinLevelProjector_mul]
    split_ifs with he <;> simp [he]
  · simp only [highestHSVector, Matrix.smul_mul, mul_assoc]
    rw [show raisingSpin n ^ l * spinLevelProjector n v = spinLevelProjector n v * raisingSpin n ^ l
      from (hp.pow_right l).eq.symm, ← mul_assoc, spinLevelProjector_mul]
    by_cases he : v = u
    · subst v
      simp
    · simp [he, Ne.symm he]
theorem highestHSVector_invalid (n : ℕ+) {l : ℕ} {u : SpinLevel n} (h : twiceSectorSpin n u < l) :
    highestHSVector n l u = 0 := by
  simp [highestHSVector, projected_raising_eq_zero n u h]
theorem highestHSVector_trace_self (n : ℕ+) (l : ℕ) (u : SpinLevel n)
    (hu : l ≤ twiceSectorSpin n u) :
    ((highestHSVector n l u)ᴴ * highestHSVector n l u).trace = 1 := by
  let A := spinLevelProjector n u * raisingSpin n ^ l
  let N := highestTowerNormSq n u l
  have hN : 0 < N := highestTowerNormSq_pos n u hu
  have hr : (Aᴴ * A).trace = (N : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).2.symm
  change (((((Real.sqrt N)⁻¹ : ℝ) : ℂ) • A)ᴴ * ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) • A)).trace = 1
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, hr,
    ← Complex.ofReal_mul, ← Complex.ofReal_one]
  congr 1
  rw [← mul_assoc, ← mul_inv, ← pow_two, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix NormedSpace Sl2StarRep
open scoped Matrix.Norms.Operator in
theorem deriv_rotation {d : Type*} [Fintype d] [DecidableEq d] (A X : Matrix d d ℂ)
    (hA : Aᴴ = -A) :
    HasDerivAt (fun t : ℝ ↦ exp (t • A) * X * (exp (t • A))ᴴ) (spinAdjoint A X) 0 := by
  have he (B : Matrix d d ℂ) : HasDerivAt (fun t : ℝ ↦ exp (t • B)) B 0 := by
    have h := hasDerivAt_exp_smul_const B (0 : ℝ)
    simp only [zero_smul, exp_zero, one_mul] at h
    exact h
  have hd := (he A).mul_const X |>.mul (he (-A))
  have hf : (fun t : ℝ ↦ exp (t • A) * X * (exp (t • A))ᴴ) =
      (fun t : ℝ ↦ exp (t • A) * X) * (fun t : ℝ ↦ exp (t • (-A))) := by
    funext t
    simp only [Pi.mul_apply, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
      star_trivial, hA]
  rw [hf]
  simp only [smul_neg, zero_smul, neg_zero, exp_zero, mul_one, one_mul, mul_neg] at hd
  simp only [smul_neg, spinAdjoint_apply, sub_eq_add_neg]
  exact hd
open scoped Matrix.Norms.Operator in
theorem rotation_covariant_adjointAxis (n : ℕ+)
    (L : Module.End ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ))
    (hc : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      let φ := Unitary.conjStarAlgAut ℂ _ (collectiveUnitary n U)
      φ (L X) = L (φ X))
    (a : Fin 3) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    L (adjointAxis n a X) = adjointAxis n a (L X) := by
  let A := (-Complex.I) • collectiveSpin n a
  have hA : Aᴴ = -A := by simp [A, (collectiveSpin_isHermitian n a).eq]
  have he := deriv_rotation A X hA
  let T := (L.restrictScalars ℝ).toContinuousLinearMap
  have hh := T.hasFDerivAt.comp_hasDerivAt 0 he
  have hf : (T ∘ (fun t : ℝ ↦ exp (t • A) * X * (exp (t • A))ᴴ)) =
      fun t : ℝ ↦ exp (t • A) * L X * (exp (t • A))ᴴ := by
    funext t
    have h := hc
      ⟨(axisRotation a t).val,
        Matrix.specialUnitaryGroup_le_unitaryGroup (axisRotation a t).property⟩ X
    change L (exp (t • ((-Complex.I) • collectiveSpin n a)) * X *
      (exp (t • ((-Complex.I) • collectiveSpin n a)))ᴴ) = _
    rw [← collective_axis n a t]
    let U := (collectiveSU2 n (axisRotation a t)).val
    change U * L X * Uᴴ = L (U * X * Uᴴ) at h
    exact h.symm
  rw [hf] at hh
  have hz := hh.unique (deriv_rotation A (L X) hA)
  change L (spinAdjoint A X) = spinAdjoint A (L X) at hz
  simp only [A, spinAdjoint_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, map_smul] at hz
  exact (smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero)) hz
theorem spinTwirl_adjointAxis (n : ℕ+) (a : Fin 3)
    (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    spinTwirl n (adjointAxis n a X) = adjointAxis n a (spinTwirl n X) :=
  rotation_covariant_adjointAxis n _ (collectiveUnitary_conj_spinTwirl n) a X
end Papers.arxiv_2607_21798
end
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
theorem collective_siteSpin_cyclic {n : ℕ} (i : Fin n) (a : Fin 3) :
    spinAdjoint (collectiveSpin n a) (siteSpin (a+1) i) = Complex.I • siteSpin (a+2) i ∧
    spinAdjoint (collectiveSpin n a) (siteSpin (a+2) i) = -Complex.I • siteSpin (a+1) i := by
  have hf (a b : Fin 3) : spinAdjoint (collectiveSpin n a) (siteSpin b i) =
      spinAdjoint (siteSpin a i) (siteSpin b i) := by
    simp only [spinAdjoint_apply, collectiveSpin]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hji
      exact sub_eq_zero.mpr (siteSpin_commute_of_ne a b hji).eq
    · simp
  have h (a : Fin 3) : spinAdjoint (siteSpin a i) (siteSpin (a+1) i) =
      Complex.I • siteSpin (a+2) i := by
    rw [spinAdjoint_apply, siteSpin_mul_cyclic, siteSpin_mul_anticyclic]
    module
  rw [hf, hf]
  refine ⟨h a, ?_⟩
  have h₁ : a + 2 + 1 = a := by fin_cases a <;> rfl
  have h₂ : a + 2 + 2 = a + 1 := by fin_cases a <;> rfl
  have hx := h (a+2)
  rw [h₁, h₂] at hx
  rw [show spinAdjoint (siteSpin a i) (siteSpin (a+2) i) =
    -spinAdjoint (siteSpin (a+2) i) (siteSpin a i)
    by simp only [spinAdjoint_apply]; abel, hx, neg_smul]
noncomputable def siteSpinBlock (n : ℕ+) (u v : SpinLevel n) (i : Fin (n : ℕ))
    (a : Fin 3) : BitObs[(n : ℕ)] := spinLevelProjector n v * siteSpin a i * spinLevelProjector n u
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Matrix
section
noncomputable def spinProposalCoefficient (n : ℕ+) (v u : SpinLevel n) : ℝ :=
  if v = u then if twiceSectorSpin n u = 0 then 0 else ((n : ℕ) + 2 : ℝ) / 4
  else spinJumpRate n 0 v u
theorem spinLevel_twirl (n : ℕ+) (v u : SpinLevel n) :
    spinLevelProjector n u * spinTwirl n (spinLevelProjector n v) =
      spinProposalCoefficient n v u • spinLevelProjector n u := by
  unfold spinProposalCoefficient
  by_cases he : v = u
  · subst v
    rw [if_pos rfl]
    have hu := twiceSectorSpin_add n u
    have hmem : twiceSectorSpin n u ∈ doubledSpins n :=
      mem_doubledSpins.mpr ⟨by omega, ⟨u.val, by omega⟩⟩
    by_cases h : twiceSectorSpin n u = 0
    · simp only [spinLevelProjector, h, spinProjector_mul_twirl_self_zero _ (h ▸ hmem), ite_true,
        zero_smul]
    · rw [if_neg h, spinLevelProjector, spinProjector_mul_twirl_self_pos _ _ hmem
        (Nat.pos_of_ne_zero h), ← Complex.coe_smul]
      push_cast
      rfl
  · simp [he, spinLevel_twirl_offdiag n he, spinJumpRate, spinAcceptance]
private theorem spinLevelProjector_hermitian (n : ℕ+) (u : SpinLevel n) :
    (spinLevelProjector n u)ᴴ = spinLevelProjector n u :=
  (spinProjector_isStarProjection n _).isSelfAdjoint
theorem siteSpinBlock_adjoint (n : ℕ+) (u v : SpinLevel n) (i : Fin (n : ℕ)) (a : Fin 3) :
    (siteSpinBlock n u v i a)ᴴ = siteSpinBlock n v u i a := by
  simp only [siteSpinBlock, Matrix.conjTranspose_mul, spinLevelProjector_hermitian,
    (siteSpin_isHermitian _ _).eq, mul_assoc]
theorem siteSpinBlock_gram (n : ℕ+) (u v : SpinLevel n) :
    let B := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpinBlock n u v k.2 k.1
    ∑ k, (B k)ᴴ * B k = spinProposalCoefficient n v u • spinLevelProjector n u := by
  intro B
  let P := spinLevelProjector n
  have he (a : Fin 3) (i : Fin (n : ℕ)) : (B (a,i))ᴴ * B (a,i) =
      P u * ((siteSpin a i)ᴴ * P v * siteSpin a i) * P u := by
    have hid : P v * P v = P v := by rw [spinLevelProjector_mul, if_pos rfl]
    dsimp only [B]
    rw [siteSpinBlock_adjoint]
    simp only [siteSpinBlock, (siteSpin_isHermitian _ _).eq]
    change (P u * siteSpin a i * P v) * (P v * siteSpin a i * P u) = _
    simp only [mul_assoc]
    rw [← mul_assoc (P v) (P v), hid]
  calc
    _ = P u * spinTwirl n (P v) * P u := by
      rw [spinTwirl_apply, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [he, Finset.mul_sum, Finset.sum_mul]
    _ = _ := by rw [spinLevel_twirl, Matrix.smul_mul, spinLevelProjector_mul, if_pos rfl]
noncomputable def radialTransitionMass (n : ℕ+) (u v : SpinLevel n) : ℂ :=
  (spinProposalCoefficient n v u : ℂ) * (spinLevelProjector n u).trace
theorem siteSpinBlock_total_trace (n : ℕ+) (u v : SpinLevel n) :
    let B := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpinBlock n u v k.2 k.1
    ∑ k, ((B k)ᴴ * B k).trace = radialTransitionMass n u v := by
  intro B
  rw [← Matrix.trace_sum, siteSpinBlock_gram, Matrix.trace_smul, Complex.real_smul]
  rfl
theorem radialTransitionMass_symm (n : ℕ+) (u v : SpinLevel n) :
    radialTransitionMass n u v = radialTransitionMass n v u := by
  rw [← siteSpinBlock_total_trace, ← siteSpinBlock_total_trace]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.trace_mul_comm, siteSpinBlock_adjoint, siteSpinBlock_adjoint]
end
end Papers.arxiv_2607_21798
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
local notation "Obs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
private theorem same_site_axis (n : ℕ) (i : Fin n) (a : Fin 3) :
    spinAdjoint (collectiveSpin n a) (siteSpin a i) = 0 := by
  simp only [collectiveSpin, spinAdjoint_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : j = i
  · subst j
    exact sub_self _
  · exact sub_eq_zero.mpr (siteSpin_commute_of_ne a a h).eq
theorem raising_siteSpin_cartesian (n : ℕ) (i : Fin n) :
    let D := spinAdjoint (raisingSpin n)
    let J := fun a ↦ siteSpin a i
    D (J 0) = J 2 ∧ D (J 1) = Complex.I • J 2 ∧ D (J 2) = -(J 0 + Complex.I • J 1) := by
  intro D J
  have hd (b : Fin 3) : D (J b) =
      spinAdjoint (collectiveSpin n 0) (J b) +
        Complex.I • spinAdjoint (collectiveSpin n 1) (J b) := by
    simp only [D, raisingSpin, spinAdjoint_apply, add_mul, mul_add, Matrix.smul_mul,
      Matrix.mul_smul]
    module
  obtain ⟨hxy, hxz⟩ := collective_siteSpin_cyclic i 0
  obtain ⟨hyz, hyx⟩ := collective_siteSpin_cyclic i 1
  change spinAdjoint (collectiveSpin n 0) (J 1) = Complex.I • J 2 at hxy
  change spinAdjoint (collectiveSpin n 0) (J 2) = -Complex.I • J 1 at hxz
  change spinAdjoint (collectiveSpin n 1) (J 2) = Complex.I • J 0 at hyz
  change spinAdjoint (collectiveSpin n 1) (J 0) = -Complex.I • J 2 at hyx
  have dx : D (J 0) = J 2 := by
    rw [hd, same_site_axis n i 0, zero_add, hyx, smul_smul]
    norm_num [J]
  have dy : D (J 1) = Complex.I • J 2 := by
    rw [hd, same_site_axis n i 1, smul_zero, add_zero, hxy]
  have dz : D (J 2) = -(J 0 + Complex.I • J 1) := by
    rw [hd, hxz, hyz, smul_smul, Complex.I_mul_I, neg_one_smul, neg_smul]
    change -(Complex.I • J 1) + -J 0 = -(J 0 + Complex.I • J 1)
    abel
  exact ⟨dx, dy, dz⟩
theorem raising_cube_siteSpin (n : ℕ) (i : Fin n) (a : Fin 3) :
    (spinAdjoint (raisingSpin n) ^ 3) (siteSpin a i) = 0 := by
  let D := spinAdjoint (raisingSpin n)
  let J := fun a ↦ siteSpin a i
  obtain ⟨dx,dy,dz⟩ := raising_siteSpin_cartesian n i
  change D (J 0) = J 2 at dx
  change D (J 1) = Complex.I • J 2 at dy
  change D (J 2) = -(J 0 + Complex.I • J 1) at dz
  have zero : D (D (J 2)) = 0 := by
    rw [dz, map_neg, map_add, map_smul, dx, dy, smul_smul, Complex.I_mul_I, neg_one_smul,
      add_neg_cancel, neg_zero]
  change D (D (D (J a))) = 0
  fin_cases a
  · change D (D (D (J 0))) = 0
    rw [dx, zero]
  · change D (D (D (J 1))) = 0
    rw [dy, map_smul, map_smul, zero, smul_zero]
  · change D (D (D (J 2))) = 0
    rw [zero, map_zero]
theorem spinTwirl_raising_third_difference (n l : ℕ) (P : Obs[n]) :
    let R := raisingSpin n
    spinTwirl n (P * R ^ (l+3)) =
      (3 : ℂ) • (spinTwirl n (P * R ^ (l+2)) * R) -
      (3 : ℂ) • (spinTwirl n (P * R ^ (l+1)) * R ^ 2) + spinTwirl n (P * R ^ l) * R ^ 3 := by
  intro R
  have localEq (i : Fin n) (a : Fin 3) :
      let J := siteSpin a i
      J * (P * R ^ (l+3)) * J =
        (3 : ℂ) • (J * (P * R ^ (l+2)) * J * R) -
        (3 : ℂ) • (J * (P * R ^ (l+1)) * J * R ^ 2) + J * (P * R ^ l) * J * R ^ 3 := by
    intro J
    have zero : spinAdjoint R (spinAdjoint R (spinAdjoint R J)) = 0 := raising_cube_siteSpin n i a
    have hh := congrArg (fun B ↦ (J * P * R ^ l) * B) zero
    simp only [spinAdjoint_apply, mul_zero, mul_sub, sub_mul, ← mul_assoc] at hh
    simp only [pow_succ, pow_zero, mul_one, ← mul_assoc]
    linear_combination (norm := module) hh
  simp only [spinTwirl_apply, (siteSpin_isHermitian _ _).eq, Finset.sum_mul, Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ localEq i a
theorem spinTwirl_mem_tensorSector (n : ℕ+) (l : ℕ) (q : ℤ) {X : Obs[(n : ℕ)]}
    (hX : X ∈ physicalTensorSector n l q) : spinTwirl n X ∈ physicalTensorSector n l q := by
  obtain ⟨V, hV, rfl⟩ := hX
  have hperm : spinTwirl n V.val ∈ permutationInvariant n := by
    apply (mem_permutationInvariant_iff _ _).mpr
    intro σ
    rw [sitePermutation_conj_spinTwirl, (mem_permutationInvariant_iff _ _).mp V.property σ]
  refine ⟨⟨spinTwirl n V.val, hperm⟩, (mem_invariantTensorSector_iff _).mpr ?_, rfl⟩
  obtain ⟨hc, hz⟩ := (mem_invariantTensorSector_iff _).mp hV
  have comm : observableCasimir n (spinTwirl n V.val) =
      spinTwirl n (observableCasimir n V.val) := by
    simp only [observableCasimir, LinearMap.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    change adjointAxis n a (adjointAxis n a (spinTwirl n V.val)) =
      spinTwirl n (adjointAxis n a (adjointAxis n a V.val))
    rw [spinTwirl_adjointAxis, spinTwirl_adjointAxis]
  exact ⟨by rw [comm, hc, map_smul], by rw [← spinTwirl_adjointAxis, hz, map_smul]⟩
theorem spinTwirl_tower_block_scalar (n : ℕ+) (u t : SpinLevel n) (l : ℕ)
    (ht : l ≤ twiceSectorSpin n t) :
    ∃ c : ℂ, spinLevelProjector n t * spinTwirl n (spinLevelProjector n u * raisingSpin n ^ l) =
      c • (spinLevelProjector n t * raisingSpin n ^ l) := by
  by_cases hu : l ≤ twiceSectorSpin n u
  · apply highestTensor_block_scalar n l ⟨t, ht⟩
    apply spinTwirl_mem_tensorSector
    rw [physicalTensorSector_highest]
    exact Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩
  · exact ⟨0, by rw [projected_raising_eq_zero n u (by omega), map_zero, mul_zero, zero_smul]⟩
theorem spinTwirl_tower_quadratic (n : ℕ+) (u t : SpinLevel n)
    (ht : 2 ≤ twiceSectorSpin n t) :
    ∃ a b : ℂ, ∀ l : ℕ, spinLevelProjector n t *
        spinTwirl n (spinLevelProjector n u * raisingSpin n ^ l) =
      ((spinProposalCoefficient n u t : ℂ) + l*a + (l : ℂ)^2*b) •
        (spinLevelProjector n t * raisingSpin n ^ l) := by
  let P := spinLevelProjector n t
  let Q := spinLevelProjector n u
  let R := raisingSpin n
  let c : ℂ := spinProposalCoefficient n u t
  obtain ⟨c₁, h₁⟩ := spinTwirl_tower_block_scalar n u t 1 (by omega)
  obtain ⟨c₂, h₂⟩ := spinTwirl_tower_block_scalar n u t 2 ht
  let b := (c₂ - 2*c₁ + c) / 2
  let a := c₁ - c - b
  let f (k : ℕ) : ℂ := c + k*a + (k : ℂ)^2*b
  refine ⟨a, b, ?_⟩
  change ∀ l : ℕ, P * spinTwirl n (Q * R ^ l) = f l • (P * R ^ l)
  intro l
  induction l using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp only [pow_zero, mul_one, f, Nat.cast_zero, zero_mul, add_zero,
        zero_pow (by decide : 2 ≠ 0)]
      exact spinLevel_twirl n u t
    | 1 =>
      rw [show f 1 = c₁ by dsimp [f,a]; ring]
      exact h₁
    | 2 =>
      rw [show f 2 = c₂ by dsimp [f,a,b]; ring]
      exact h₂
    | k+3 =>
      rw [spinTwirl_raising_third_difference]
      change P * ((3 : ℂ) • (spinTwirl n (Q * R ^ (k+2)) * R) -
        (3 : ℂ) • (spinTwirl n (Q * R ^ (k+1)) * R ^ 2) + spinTwirl n (Q * R ^ k) * R ^ 3) = _
      simp only [mul_add, mul_sub, Matrix.mul_smul, ← mul_assoc, ih k (by omega),
        ih (k+1) (by omega), ih (k+2) (by omega), Matrix.smul_mul, smul_smul]
      have hpower (i j : ℕ) : P * R ^ i * R ^ j = P * R ^ (i+j) := by rw [mul_assoc, pow_add]
      have hlast : P * R ^ (k+2) * R = P * R ^ (k+3) := by rw [mul_assoc, pow_succ R (k+2)]
      rw [hpower, hpower, hlast]
      simp only [f, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      module
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
open scoped ComplexOrder
local notation "Obs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
theorem spinTwirl_hs_selfAdjoint (n : ℕ) (A B : Obs[n]) :
    ((spinTwirl n A)ᴴ * B).trace = (Aᴴ * spinTwirl n B).trace := by
  simp only [spinTwirl_apply, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose,
    Finset.sum_mul, Finset.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  simp only [(siteSpin_isHermitian a i).eq, mul_assoc]
  rw [Matrix.trace_mul_comm (siteSpin a i) (Aᴴ * (siteSpin a i * B))]
  simp only [mul_assoc]
private theorem insert_projector (n : ℕ+) (u : SpinLevel n) (l : ℕ) (B : Obs[(n : ℕ)]) :
    let P := spinLevelProjector n u
    let A := P * raisingSpin n ^ l
    (Aᴴ * B).trace = (Aᴴ * (P * B)).trace := by
  intro P A
  have eq : P * A = A := by
    simp [A, P, ← mul_assoc, spinLevelProjector_mul]
  have hh := congrArg Matrix.conjTranspose eq
  have hp : Pᴴ = P := (spinProjector_isStarProjection n _).isSelfAdjoint
  rw [conjTranspose_mul, hp] at hh
  rw [← mul_assoc, hh]
private theorem norm_trace (n : ℕ+) (u : SpinLevel n) (l : ℕ) :
    let T := spinLevelProjector n u * raisingSpin n ^ l
    (Tᴴ * T).trace = (highestTowerNormSq n u l : ℂ) := by
  intro T
  change (Tᴴ * T).trace = ((Tᴴ * T).trace.re : ℂ)
  refine Complex.ext rfl ?_
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self T).trace_nonneg).2.symm
theorem spinTwirl_tower_reciprocity (n : ℕ+) (u v : SpinLevel n) (l : ℕ) (a b : ℂ)
    (hu : spinLevelProjector n v * spinTwirl n (spinLevelProjector n u * raisingSpin n ^ l) =
      a • (spinLevelProjector n v * raisingSpin n ^ l))
    (hv : spinLevelProjector n u * spinTwirl n (spinLevelProjector n v * raisingSpin n ^ l) =
      b • (spinLevelProjector n u * raisingSpin n ^ l)) :
    star a * highestTowerNormSq n v l = b * highestTowerNormSq n u l := by
  let T := fun u ↦ spinLevelProjector n u * raisingSpin n ^ l
  let W := spinTwirl (n : ℕ)
  have ins : ((W (T u))ᴴ * T v).trace =
      ((spinLevelProjector n v * W (T u))ᴴ * T v).trace := by
    have hid : spinLevelProjector n v * T v = T v := by
      simp [T, ← mul_assoc, spinLevelProjector_mul]
    simp only [conjTranspose_mul, show (spinLevelProjector n v)ᴴ = spinLevelProjector n v from
      (spinProjector_isStarProjection n _).isSelfAdjoint, mul_assoc, hid]
  have eq := spinTwirl_hs_selfAdjoint n (T u) (T v)
  change ((W (T u))ᴴ * T v).trace = ((T u)ᴴ * W (T v)).trace at eq
  rw [ins, insert_projector n u l (W (T v)), hu, hv] at eq
  simpa only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
    T, norm_trace] using eq
theorem spinTwirl_tower_absent (n : ℕ+) (l : ℕ) (u t : SpinLevel n)
    (ht : twiceSectorSpin n t < l) :
    spinLevelProjector n t * spinTwirl n (spinLevelProjector n u * raisingSpin n ^ l) = 0 := by
  classical
  by_cases hu : l ≤ twiceSectorSpin n u
  · have hm : spinLevelProjector n u * raisingSpin n ^ l ∈ physicalTensorSector n l l := by
      rw [physicalTensorSector_highest]
      exact Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩
    have h := spinTwirl_mem_tensorSector n l l hm
    rw [physicalTensorSector_highest, ← Fintype.range_linearCombination] at h
    obtain ⟨f, hf⟩ := h
    rw [← hf, Fintype.linearCombination_apply, Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro m _
    have hne : t ≠ m.val := fun he ↦ by rw [he] at ht; have := m.property; omega
    rw [Matrix.mul_smul, ← mul_assoc, spinLevelProjector_mul, if_neg hne, zero_mul, smul_zero]
  · rw [projected_raising_eq_zero n u (by omega), map_zero, mul_zero]
theorem spinTwirl_tower_nonadjacent (n : ℕ+) (l : ℕ) (u v : SpinLevel n)
    (he : twiceSectorSpin n v ≠ twiceSectorSpin n u)
    (hup : twiceSectorSpin n v + 2 ≠ twiceSectorSpin n u)
    (hdown : twiceSectorSpin n u + 2 ≠ twiceSectorSpin n v) :
    spinLevelProjector n v * spinTwirl n (spinLevelProjector n u * raisingSpin n ^ l) = 0 := by
  simp only [spinTwirl_apply, (siteSpin_isHermitian _ _).eq, Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro a _
  have h : spinLevelProjector n v * siteSpin a i * spinLevelProjector n u = 0 :=
    siteSpin_block_eq_zero_of_nonadjacent i a _ _ he hup hdown
  rw [h, zero_mul, zero_mul]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
noncomputable def adjacentTowerFactor (j l : ℕ) : ℝ :=
  let h := (j : ℝ) + 2
  Real.sqrt ((h^2 - (l : ℝ)^2) * (h^2 - ((l : ℝ)+1)^2) / (h^2 * (h^2-1)))
noncomputable def towerTwirlCoefficient (n : ℕ+) (l : ℕ) (u t : SpinLevel n) : ℝ :=
  let j := twiceSectorSpin n u
  let k := twiceSectorSpin n t
  if u = t then
    spinProposalCoefficient n u u * (1 - 2 * l * (l+1) / ((j : ℝ) * (j+2)))
  else if j+2 = k ∨ k+2 = j then
    Real.sqrt (spinProposalCoefficient n u t * spinProposalCoefficient n t u) *
      adjacentTowerFactor (min j k) l
  else 0
theorem spinProposalCoefficient_nonneg (n : ℕ+) (u t : SpinLevel n) :
    0 ≤ spinProposalCoefficient n u t := by
  unfold spinProposalCoefficient
  split
  · split <;> positivity
  · exact spinJumpRate_nonneg n 0 _ _
theorem towerTwirlCoefficient_nonneg_of_ne (n : ℕ+) (l : ℕ) {u t : SpinLevel n} (h : u ≠ t) :
    0 ≤ towerTwirlCoefficient n l u t := by
  simp only [towerTwirlCoefficient, if_neg h, adjacentTowerFactor]
  split <;> positivity
theorem adjacentTowerFactor_antitone {j a b : ℕ} (hab : a ≤ b) (hb : b ≤ j) :
    adjacentTowerFactor j b ≤ adjacentTowerFactor j a := by
  let h := (j : ℝ) + 2
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb' : (b : ℝ) ≤ j := by exact_mod_cast hb
  have hbig : (b : ℝ) + 1 ≤ h := by dsimp [h]; linarith
  have hbig' : (b : ℝ) ≤ h := by linarith
  have hden : 0 ≤ h^2 * (h^2-1) := by
    have hh : 2 ≤ h := by dsimp [h]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    nlinarith [sq_nonneg (h^2 - 1), sq_nonneg (h-1)]
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ hden
  apply mul_le_mul
  · exact sub_le_sub_left (sq_le_sq' (by linarith) hab') _
  · exact sub_le_sub_left (sq_le_sq' (by linarith) (by linarith : (a : ℝ)+1 ≤ b+1)) _
  · exact sub_nonneg.mpr (sq_le_sq' (by linarith) hbig)
  · exact sub_nonneg.mpr (sq_le_sq' (by linarith) (hab'.trans hbig'))
theorem towerTwirlCoefficient_antitone (n : ℕ+) (u t : SpinLevel n) {a b : ℕ}
    (hab : a ≤ b) (hu : b ≤ twiceSectorSpin n u) (ht : b ≤ twiceSectorSpin n t) :
    towerTwirlCoefficient n b u t ≤ towerTwirlCoefficient n a u t := by
  by_cases he : u = t
  · subst t
    simp only [towerTwirlCoefficient, ite_true]
    apply mul_le_mul_of_nonneg_left _ (spinProposalCoefficient_nonneg n u u)
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hr : (a : ℝ) ≤ b := by exact_mod_cast hab
    gcongr
  · simp only [towerTwirlCoefficient, if_neg he]
    split
    · exact mul_le_mul_of_nonneg_left (adjacentTowerFactor_antitone hab (le_min hu ht))
        (Real.sqrt_nonneg _)
    · rfl
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
theorem spinTwirl_tower_lower_input (n : ℕ+) (s t : SpinLevel n)
    (h : twiceSectorSpin n t = twiceSectorSpin n s + 2) (l : ℕ) :
    let j := (twiceSectorSpin n s : ℂ)
    spinLevelProjector n t * spinTwirl n (spinLevelProjector n s * raisingSpin n ^ l) =
      ((spinProposalCoefficient n s t : ℂ) * (j+1-l) * (j+2-l) / ((j+1)*(j+2))) •
        (spinLevelProjector n t * raisingSpin n ^ l) := by
  let j := twiceSectorSpin n s
  let c : ℂ := spinProposalCoefficient n s t
  obtain ⟨a,b,hQ⟩ := spinTwirl_tower_quadratic n s t (by omega)
  have zero (k : ℕ) (hk : j < k) (ht : k ≤ twiceSectorSpin n t) :
      c + k*a + (k : ℂ)^2*b = 0 := by
    have eq := hQ k
    rw [projected_raising_eq_zero n s hk, map_zero, mul_zero] at eq
    exact (smul_eq_zero.mp eq.symm).resolve_right (projected_raising_ne_zero n k ⟨t,ht⟩)
  have h₁ := zero (j+1) (by omega) (by omega)
  have h₂ := zero (j+2) (by omega) (by omega)
  push_cast at h₁ h₂
  rw [hQ]
  congr 1
  change c + l*a + (l : ℂ)^2*b = c*((j : ℂ)+1-l)*(j+2-l)/((j+1)*(j+2))
  have hpos (k : ℕ) (hk : 0 < k) : ((j : ℂ)+k) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.add_pos_right j hk))
  have den : ((j : ℂ)+1)*((j : ℂ)+2) ≠ 0 := by
    simpa using mul_ne_zero (hpos 1 (by decide)) (hpos 2 (by decide))
  apply (eq_div_iff den).mpr
  linear_combination (l : ℂ) * (j+2) * (j+2-l) * h₁ +
    (l : ℂ) * (j+1) * (l-j-1) * h₂
theorem spinProposalCoefficient_balance (n : ℕ+) (s t : SpinLevel n) :
    spinProposalCoefficient n s t * highestTowerNormSq n t 0 =
      spinProposalCoefficient n t s * highestTowerNormSq n s 0 := by
  simpa only [radialTransitionMass, spinLevelProjector, trace_spinProjector_level,
    highestTowerNormSq_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      using congrArg Complex.re (radialTransitionMass_symm n t s)
theorem adjacent_coeff_balance (n : ℕ+) (s t : SpinLevel n)
    (h : twiceSectorSpin n t = twiceSectorSpin n s + 2) (l : ℕ) :
    let j := (twiceSectorSpin n s : ℝ)
    spinProposalCoefficient n s t * (j+1-l) * (j+2-l) / ((j+1)*(j+2)) * highestTowerNormSq n t l =
      spinProposalCoefficient n t s * (j+l+2) * (j+l+3) / ((j+2)*(j+3)) *
        highestTowerNormSq n s l := by
  intro j
  let A := spinProposalCoefficient n s t
  let B := spinProposalCoefficient n t s
  let S := highestTowerNormSq n s
  let T := highestTowerNormSq n t
  have hb : A * T 0 = B * S 0 := spinProposalCoefficient_balance n s t
  have hn := highestTowerNormSq_adjacent n s t h l
  change (T l * S 0) * ((j+1-l)*(j+2-l)*(j+3)) =
    (S l * T 0) * ((j+1)*(j+l+3)*(j+l+2)) at hn
  have hS : S 0 ≠ 0 := (highestTowerNormSq_pos n s (Nat.zero_le _)).ne'
  have jp : 0 ≤ j := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  apply mul_left_cancel₀ hS
  change S 0 * ((A * (j+1-l) * (j+2-l) * T l) * ((j+2)*(j+3))) =
    S 0 * ((B * (j+l+2) * (j+l+3) * S l) * ((j+1)*(j+2)))
  linear_combination A*(j+2)*hn + S l*(j+1)*(j+2)*(j+l+2)*(j+l+3)*hb
theorem spinTwirl_tower_upper_input (n : ℕ+) (s t : SpinLevel n)
    (h : twiceSectorSpin n t = twiceSectorSpin n s + 2) (l : ℕ) :
    let j := (twiceSectorSpin n s : ℂ)
    spinLevelProjector n s * spinTwirl n (spinLevelProjector n t * raisingSpin n ^ l) =
      ((spinProposalCoefficient n t s : ℂ) * (j+l+2) * (j+l+3) / ((j+2)*(j+3))) •
        (spinLevelProjector n s * raisingSpin n ^ l) := by
  dsimp only
  by_cases hs : l ≤ twiceSectorSpin n s
  · obtain ⟨b,hb⟩ := spinTwirl_tower_block_scalar n t s l hs
    let j := (twiceSectorSpin n s : ℝ)
    let A := spinProposalCoefficient n s t * (j+1-l) * (j+2-l) / ((j+1)*(j+2))
    let B := spinProposalCoefficient n t s * (j+l+2) * (j+l+3) / ((j+2)*(j+3))
    have hf := spinTwirl_tower_lower_input n s t h l
    have hf' : spinLevelProjector n t * spinTwirl n (spinLevelProjector n s * raisingSpin n ^ l) =
        (A : ℂ) • (spinLevelProjector n t * raisingSpin n ^ l) := by
      simpa only [A, j, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]
        using hf
    have eq := spinTwirl_tower_reciprocity n s t l A b hf' hb
    have he : A * highestTowerNormSq n t l = B * highestTowerNormSq n s l :=
      adjacent_coeff_balance n s t h l
    have he' : (A : ℂ) * highestTowerNormSq n t l = (B : ℂ) * highestTowerNormSq n s l := by
      exact_mod_cast he
    have hn : ((highestTowerNormSq n s l : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (highestTowerNormSq_pos n s hs).ne'
    rw [Complex.star_def, Complex.conj_ofReal, he'] at eq
    have hb' := mul_right_cancel₀ hn eq.symm
    rw [hb, hb']
    simp only [B, j, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, Complex.ofReal_natCast]
  · have hh : twiceSectorSpin n s < l := by omega
    rw [spinTwirl_tower_absent n l t s hh, projected_raising_eq_zero n s hh, smul_zero]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
private theorem normalize_pair {a b c s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 0 < s) (ht : 0 < t) (hbal : a * t = b * s) (hc2 : c ^ 2 = a * b) :
    (Real.sqrt s)⁻¹ * a = c * (Real.sqrt t)⁻¹ ∧
      (Real.sqrt t)⁻¹ * b = c * (Real.sqrt s)⁻¹ := by
  have main {a b s t : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (ht : 0 < t)
      (hbal : a * t = b * s) (hc2 : c ^ 2 = a * b) :
      (Real.sqrt s)⁻¹ * a = c * (Real.sqrt t)⁻¹ := by
    have he : a * Real.sqrt t = c * Real.sqrt s := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow, mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hs.le, hc2]
      linear_combination a * hbal
    field_simp [(Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr ht).ne']
    linarith
  exact ⟨main ha hs ht hbal hc2, main hb ht hs hbal.symm (hc2.trans (mul_comm _ _))⟩
theorem adjacent_normalized (n : ℕ+) (s t : SpinLevel n) (l : ℕ)
    (h : twiceSectorSpin n t = twiceSectorSpin n s + 2) (hs : l ≤ twiceSectorSpin n s) :
    spinLevelProjector n t * spinTwirl n (highestHSVector n l s) =
      (towerTwirlCoefficient n l s t : ℂ) • highestHSVector n l t ∧
      spinLevelProjector n s * spinTwirl n (highestHSVector n l t) =
      (towerTwirlCoefficient n l t s : ℂ) • highestHSVector n l s := by
  let j := (twiceSectorSpin n s : ℝ)
  let p := spinProposalCoefficient n s t
  let q := spinProposalCoefficient n t s
  let a := p*(j+1-l)*(j+2-l)/((j+1)*(j+2))
  let b := q*(j+l+2)*(j+l+3)/((j+2)*(j+3))
  let c := towerTwirlCoefficient n l s t
  have he : s ≠ t := by rintro rfl; omega
  have hmin : twiceSectorSpin n s ≤ twiceSectorSpin n t := by omega
  have hc : c = Real.sqrt (p*q) * adjacentTowerFactor (twiceSectorSpin n s) l := by
    simp [c, towerTwirlCoefficient, he, h, p, q]
  have hsym : towerTwirlCoefficient n l t s = c := by
    rw [hc]
    simp [towerTwirlCoefficient, he.symm, h, p, q, mul_comm]
  have hp : 0 ≤ p := spinProposalCoefficient_nonneg n _ _
  have hq : 0 ≤ q := spinProposalCoefficient_nonneg n _ _
  have hj : 0 ≤ j := Nat.cast_nonneg _
  have hl : (l : ℝ) ≤ j := by
    change _ ≤ (twiceSectorSpin n s : ℝ)
    exact_mod_cast hs
  have ha : 0 ≤ a :=
    div_nonneg (mul_nonneg (mul_nonneg hp (by linarith)) (by linarith)) (by positivity)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc0 : 0 ≤ c := towerTwirlCoefficient_nonneg_of_ne n l he
  have r1 : 0 ≤ (j+2)^2 - (l : ℝ)^2 := sub_nonneg.mpr (sq_le_sq' (by linarith) (by linarith))
  have r2 : 0 ≤ (j+2)^2 - ((l : ℝ)+1)^2 :=
    sub_nonneg.mpr (sq_le_sq' (by linarith) (by linarith))
  have den : 0 < (j+2)^2-1 := by nlinarith [sq_nonneg j]
  have hc2 : c ^ 2 = a * b := by
    rw [hc, mul_pow, Real.sq_sqrt (mul_nonneg hp hq)]
    change p*q * (Real.sqrt (((j+2)^2-l^2)*((j+2)^2-(l+1)^2)/((j+2)^2*((j+2)^2-1))))^2 = _
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg r1 r2) (by positivity))]
    dsimp [a,b]
    field_simp
    ring
  have normed := normalize_pair ha hb hc0 (highestTowerNormSq_pos n s hs)
    (highestTowerNormSq_pos n t (hs.trans hmin)) (adjacent_coeff_balance n s t h l) hc2
  have castLow : spinLevelProjector n t * spinTwirl n (spinLevelProjector n s * raisingSpin n ^ l) =
      (a : ℂ) • (spinLevelProjector n t * raisingSpin n ^ l) := by
    simpa only [a, j, p, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast] using
      spinTwirl_tower_lower_input n s t h l
  have castHigh : spinLevelProjector n s *
      spinTwirl n (spinLevelProjector n t * raisingSpin n ^ l) =
      (b : ℂ) • (spinLevelProjector n s * raisingSpin n ^ l) := by
    simpa only [b, j, q, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, Complex.ofReal_natCast] using spinTwirl_tower_upper_input n s t h l
  rw [hsym]
  simp only [highestHSVector, map_smul, Matrix.mul_smul, castLow, castHigh, smul_smul]
  exact ⟨congrArg (fun x : ℂ ↦ x • _) (by exact_mod_cast normed.1),
    congrArg (fun x : ℂ ↦ x • _) (by exact_mod_cast normed.2)⟩
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
private theorem site_differences (n : ℕ) (i : Fin n) :
    let J := fun a ↦ siteSpin a i
    let D := spinAdjoint (raisingSpin n)
    (∑ a, J a * D (J a)) = -(J 0 + Complex.I • J 1) ∧
      (∑ a, J a * D (D (J a))) = 0 := by
  intro J D
  obtain ⟨dx,dy,dz⟩ := raising_siteSpin_cartesian n i
  change D (J 0) = J 2 at dx
  change D (J 1) = Complex.I • J 2 at dy
  change D (J 2) = -(J 0 + Complex.I • J 1) at dz
  have ddz : D (D (J 2)) = 0 := by
    rw [dz, map_neg, map_add, map_smul, dx, dy, smul_smul, Complex.I_mul_I, neg_one_smul,
      add_neg_cancel, neg_zero]
  have sqr (a : Fin 3) : J a * J a = (1/4 : ℂ) • 1 := by
    simpa only [pow_two] using siteSpin_sq a i
  have hxy : J 0 * J 1 = (Complex.I / 2) • J 2 := siteSpin_mul_cyclic 0 i
  have hyx : J 1 * J 0 = (-Complex.I / 2) • J 2 := siteSpin_mul_anticyclic 0 i
  have hyz : J 1 * J 2 = (Complex.I / 2) • J 0 := siteSpin_mul_cyclic 1 i
  have hzy : J 2 * J 1 = (-Complex.I / 2) • J 0 := siteSpin_mul_anticyclic 1 i
  have hzx : J 2 * J 0 = (Complex.I / 2) • J 1 := siteSpin_mul_cyclic 2 i
  have hxz : J 0 * J 2 = (-Complex.I / 2) • J 1 := siteSpin_mul_anticyclic 2 i
  constructor
  · rw [Fin.sum_univ_three, dx, dy, dz, mul_neg, mul_add, Matrix.mul_smul, Matrix.mul_smul,
      hyz, hzy, hzx, hxz]
    match_scalars <;> ring_nf
    norm_num
  · rw [Fin.sum_univ_three, ddz, dx, dy, map_smul, dz, mul_zero, add_zero]
    simp only [Matrix.mul_smul, mul_neg, mul_add, sqr, hxy, hyx]
    match_scalars <;> ring_nf
    norm_num
private theorem twirl_first_two (n : ℕ) :
    let R := raisingSpin n
    let c := (3 * n / 4 : ℂ)
    spinTwirl n R = (c-1) • R ∧ spinTwirl n (R^2) = (c-2) • (R^2) := by
  intro R c
  let F (k : ℕ) := ∑ i : Fin n, ∑ a : Fin 3, siteSpin a i * (spinAdjoint R ^ k) (siteSpin a i)
  have h₁ : F 1 = -R := by
    have h i : (∑ a : Fin 3, siteSpin a i * (spinAdjoint R ^ 1) (siteSpin a i)) =
        -(siteSpin 0 i + Complex.I • siteSpin 1 i) := (site_differences n i).1
    simp only [F, h, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
    rfl
  have h₂ : F 2 = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ (site_differences n i).2
  have h₀ : F 0 = c • 1 := by
    simpa only [F, pow_zero, Module.End.one_apply, spinTwirl_apply, one_mul, mul_one,
      (siteSpin_isHermitian _ _).eq] using spinTwirl_one n
  have d₁ : spinTwirl n R = F 0 * R + F 1 := by
    simp only [spinTwirl_apply, (siteSpin_isHermitian _ _).eq, F, pow_one, pow_zero,
      Module.End.one_apply, Finset.sum_mul, ← Finset.sum_add_distrib, spinAdjoint_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by noncomm_ring
  have d₂ : spinTwirl n (R^2) = F 0 * R^2 + (2 : ℂ) • (F 1 * R) + F 2 := by
    simp only [spinTwirl_apply, (siteSpin_isHermitian _ _).eq, F, pow_one, pow_zero,
      Module.End.one_apply, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    change _ = _ + (2 : ℂ) • (_ * spinAdjoint R (siteSpin a i) * R) +
      _ * spinAdjoint R (spinAdjoint R (siteSpin a i))
    rw [show (2 : ℂ) • (siteSpin a i * spinAdjoint R (siteSpin a i) * R) =
        (siteSpin a i * spinAdjoint R (siteSpin a i) * R) +
          (siteSpin a i * spinAdjoint R (siteSpin a i) * R) by module]
    simp only [spinAdjoint_apply]
    noncomm_ring
  rw [d₁, d₂, h₀, h₁, h₂, add_zero, Matrix.smul_mul, Matrix.smul_mul, one_mul, one_mul,
    neg_mul, ← pow_two]
  constructor <;> module
theorem spinTwirl_raising_pow (n l : ℕ) :
    spinTwirl n (raisingSpin n ^ l) = (3 * n / 4 - l : ℂ) • (raisingSpin n ^ l) := by
  let R := raisingSpin n
  let c := (3 * n / 4 : ℂ)
  change spinTwirl n (R ^ l) = (c-l) • (R ^ l)
  induction l using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simpa using spinTwirl_one n
    | 1 => simpa using (twirl_first_two n).1
    | 2 => simpa using (twirl_first_two n).2
    | k+3 =>
      have hh := spinTwirl_raising_third_difference n k 1
      simp only [one_mul] at hh
      change spinTwirl n (R ^ (k+3)) = (3 : ℂ) • (spinTwirl n (R ^ (k+2)) * R) -
        (3 : ℂ) • (spinTwirl n (R ^ (k+1)) * R^2) + spinTwirl n (R^k) * R^3 at hh
      rw [hh, ih (k+2) (by omega), ih (k+1) (by omega), ih k (by omega)]
      simp only [Matrix.smul_mul, smul_smul, ← pow_add, ← pow_succ]
      push_cast
      module
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
private theorem sum_predecessor {N : ℕ} {M : Type*} [AddCommMonoid M]
    (t : Fin (N + 1)) (A : M) (h : t.val = 0 → A = 0) :
    (∑ v : Fin (N + 1), if t.val = v.val+1 then A else 0) = A := by
  by_cases hz : t.val = 0
  · simp [h hz]
  let v : Fin (N + 1) := ⟨t.val-1, by have := t.isLt; omega⟩
  have hv : t.val = v.val+1 := by dsimp [v]; omega
  have hu (u : Fin (N + 1)) : t.val = u.val+1 ↔ u = v := by
    constructor
    · intro he
      apply Fin.ext
      omega
    · rintro rfl
      exact hv
  simp [hu]
private theorem sum_successor {N : ℕ} {M : Type*} [AddCommMonoid M]
    (t : Fin (N + 1)) (A : M) (h : t.val = N → A = 0) :
    (∑ v : Fin (N + 1), if v.val = t.val+1 then A else 0) = A := by
  by_cases hz : t.val = N
  · simp [h hz]
  let v : Fin (N + 1) := ⟨t.val+1, by have := t.isLt; omega⟩
  have hu (u : Fin (N + 1)) : u.val = t.val+1 ↔ u = v := by
    constructor
    · intro he
      exact Fin.ext (show u.val = v.val from he)
    · rintro rfl
      rfl
  simp [hu]
theorem spinTwirl_tower_diagonal (n : ℕ+) (t : SpinLevel n) (l : ℕ)
    (hl : l ≤ twiceSectorSpin n t) :
    spinLevelProjector n t * spinTwirl n (spinLevelProjector n t * raisingSpin n ^ l) =
      (towerTwirlCoefficient n l t t : ℂ) • (spinLevelProjector n t * raisingSpin n ^ l) := by
  by_cases hl0 : l = 0
  · subst l
    simpa [towerTwirlCoefficient] using spinLevel_twirl n t t
  let j := twiceSectorSpin n t
  let k := t.val
  let J := (j : ℂ)
  let K := (k : ℂ)
  let L := (l : ℂ)
  let R := raisingSpin n
  let P := spinLevelProjector n
  let X := P t * R ^ l
  let F := fun v : SpinLevel n ↦ P t * spinTwirl n (P v * R ^ l)
  let upper := K * (J+L+2) * (J+L+3) / (2*(J+1)*(J+2))
  let lower := (K+J+1) * (J-1-L) * (J-L) / (2*(J+1)*J)
  have ht := twiceSectorSpin_add n t
  have hj : j ≠ 0 := by change twiceSectorSpin n t ≠ 0; omega
  have hJ : J ≠ 0 := Nat.cast_ne_zero.mpr hj
  have hpos (z : ℕ) (hz : 0 < z) : ((j+z : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.add_pos_right j hz))
  have h₁ : J+1 ≠ 0 := by simpa [J] using hpos 1 (by decide)
  have h₂ : J+2 ≠ 0 := by simpa [J] using hpos 2 (by decide)
  have h₃ : J+3 ≠ 0 := by simpa [J] using hpos 3 (by decide)
  have ident (v : SpinLevel n) : F v =
      (if v = t then F t else 0) + (if t.val = v.val+1 then upper • X else 0) +
        (if v.val = t.val+1 then lower • X else 0) := by
    have hv := twiceSectorSpin_add n v
    by_cases he : v = t
    · subst v
      simp
    rw [if_neg he, zero_add]
    by_cases hU : t.val = v.val+1
    · have hD : v.val ≠ t.val+1 := by omega
      rw [if_pos hU, if_neg hD, add_zero]
      have hh : twiceSectorSpin n v = j+2 := by dsimp [j]; omega
      have hp := spinTwirl_tower_upper_input n t v hh l
      have hc : spinProposalCoefficient n v t = spinUpProposal k j := by
        simp only [k, j, spinProposalCoefficient, if_neg he, spinJumpRate_up n 0 v t hU,
          spinAcceptance, zero_mul, neg_zero, Real.exp_zero, min_self, mul_one]
      dsimp only [F, X, P, R]
      rw [hp, hc]
      congr 1
      dsimp only [spinUpProposal]
      push_cast
      change ((J+3)/(J+1)*K/2)*(J+L+2)*(J+L+3)/((J+2)*(J+3)) = upper
      dsimp only [upper]
      field_simp
    · rw [if_neg hU, zero_add]
      by_cases hD : v.val = t.val+1
      · rw [if_pos hD]
        have hh : j = twiceSectorSpin n v+2 := by dsimp [j]; omega
        have hp := spinTwirl_tower_lower_input n v t hh l
        have hc : spinProposalCoefficient n v t = spinDownProposal k j := by
          simp only [k, j, spinProposalCoefficient, if_neg he, spinJumpRate_down n 0 v t hD,
            spinAcceptance, zero_mul, neg_zero, Real.exp_zero, min_self, mul_one]
        dsimp only [F, X, P, R]
        rw [hp, hc]
        congr 1
        let b := twiceSectorSpin n v
        have hjb : (j : ℂ) = (b : ℂ)+2 := by exact_mod_cast hh
        dsimp only [lower, J, K, L, spinDownProposal]
        push_cast
        rw [hjb]
        change (((b : ℂ)+2-1)/((b : ℂ)+2+1)*((k : ℂ)+(b+2)+1)/2) *
          ((b : ℂ)+1-l)*(b+2-l)/((b+1)*(b+2)) = _
        have hB (z : ℕ) (hz : 0 < z) : ((b+z : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        have hb1 : (b : ℂ)+1 ≠ 0 := by simpa using hB 1 (by decide)
        have hb2 : (b : ℂ)+2 ≠ 0 := by simpa using hB 2 (by decide)
        have hb3 : (b : ℂ)+2+1 ≠ 0 := by
          rw [show (b : ℂ)+2+1 = b+3 by ring]
          simpa using hB 3 (by decide)
        field_simp
        ring
      · rw [if_neg hD]
        exact spinTwirl_tower_nonadjacent n l v t (by intro e; apply he; apply Fin.ext; omega)
          (by omega) (by omega)
  have hsum : (∑ v, F v) = (3 * (n : ℕ) / 4 - l : ℂ) • X := by
    simp only [F, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul, P, sum_spinLevelProjector,
      one_mul, R, spinTwirl_raising_pow, Matrix.mul_smul, X]
  rw [Finset.sum_congr rfl (fun v _ ↦ ident v)] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  rw [sum_predecessor, sum_successor] at hsum
  · have hN : ((n : ℕ) : ℂ) = 2*K+J := by
      dsimp [K,J,k,j]
      exact_mod_cast ht.symm
    have hcoeff : (3 * (n : ℕ) / 4 - l : ℂ) - upper - lower =
        (towerTwirlCoefficient n l t t : ℂ) := by
      have hj' : twiceSectorSpin n t ≠ 0 := hj
      simp only [towerTwirlCoefficient, ite_true, spinProposalCoefficient, if_neg hj']
      dsimp only [upper, lower, L]
      push_cast
      rw [hN]
      change _ = ((2*K+J+2)/4)*(1-2*l*(l+1)/(J*(J+2)))
      field_simp
      ring
    change F t = _ • X
    rw [← hcoeff, sub_smul, sub_smul, ← hsum]
    abel
  · intro hk
    have hj1 : j = 1 := by dsimp [j]; omega
    have hl1 : l = 1 := by dsimp [j] at hj1; omega
    simp [lower, J, L, hj1, hl1]
  · intro ht0
    simp [upper,K,k,ht0]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
theorem spinTwirl_highestHSVector (n : ℕ+) (l : ℕ) (u t : SpinLevel n)
    (hu : l ≤ twiceSectorSpin n u) :
    spinLevelProjector n t * spinTwirl n (highestHSVector n l u) =
      (towerTwirlCoefficient n l u t : ℂ) • highestHSVector n l t := by
  by_cases ht : l ≤ twiceSectorSpin n t
  · by_cases he : u = t
    · subst t
      simp only [highestHSVector, map_smul, Matrix.mul_smul, spinTwirl_tower_diagonal n u l hu,
        smul_smul]
      rw [mul_comm]
    by_cases h : twiceSectorSpin n u + 2 = twiceSectorSpin n t
    · exact (adjacent_normalized n u t l h.symm hu).1
    by_cases h' : twiceSectorSpin n t + 2 = twiceSectorSpin n u
    · exact (adjacent_normalized n t u l h'.symm ht).2
    have hne : twiceSectorSpin n t ≠ twiceSectorSpin n u := by
      have h₁ := twiceSectorSpin_add n u
      have h₂ := twiceSectorSpin_add n t
      intro eq
      apply he
      apply Fin.ext
      omega
    simp only [highestHSVector, map_smul, Matrix.mul_smul,
      spinTwirl_tower_nonadjacent n l u t hne h' h, smul_zero, towerTwirlCoefficient,
      if_neg he, if_neg (not_or_intro h h'), Complex.ofReal_zero, zero_smul]
  · have hlow : twiceSectorSpin n t < l := by omega
    simp only [highestHSVector, map_smul, Matrix.mul_smul, spinTwirl_tower_absent n l u t hlow,
      projected_raising_eq_zero n t hlow, smul_zero]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Matrix
local notation "BitObs[" n "]" => Matrix (Fin n → Bool) (Fin n → Bool) ℂ
noncomputable def towerLoss (n : ℕ+) (β : ℝ) (u : SpinLevel n) : ℝ :=
  ∑ v, spinAcceptance β (spinLevelEnergy n v - spinLevelEnergy n u) * spinProposalCoefficient n v u
noncomputable def towerGainWeight (n : ℕ+) (β : ℝ) (t u : SpinLevel n) : ℝ :=
  spinAcceptance β (spinLevelEnergy n u - spinLevelEnergy n t) *
    (Real.sqrt (spinLevelDensity n β t) / Real.sqrt (spinLevelDensity n β u))
noncomputable def towerDaviesMatrix (n : ℕ+) (β : ℝ) (l : ℕ) :
    Matrix (SpinLevel n) (SpinLevel n) ℝ :=
  Matrix.of fun t u ↦ (if t = u then towerLoss n β u else 0) -
    towerGainWeight n β t u * towerTwirlCoefficient n l u t
theorem workingDavies_single_block (n : ℕ+) (β : ℝ) (u : SpinLevel n) (X : BitObs[(n : ℕ)])
    (hl : spinLevelProjector n u * X = X) (hr : X * spinLevelProjector n u = X) :
    let P := spinLevelProjector n
    let E := spinLevelEnergy n
    workingDavies n β X = (∑ t, spinAcceptance β (E u - E t) • (P t * spinTwirl n X * P t)) -
      towerLoss n β u • X := by
  intro P E
  let J := fun k : Fin 3 × Fin (n : ℕ) ↦ siteSpin k.1 k.2
  have hstar (v) : (P v)ᴴ = P v := (spinProjector_isStarProjection n _).isSelfAdjoint
  have htw (Y : BitObs[(n : ℕ)]) : ∑ q, (J q)ᴴ * Y * J q = spinTwirl n Y := by
    rw [spinTwirl_apply, Fintype.sum_prod_type, Finset.sum_comm]
  have hc (v) : P u * (∑ q, (J q)ᴴ * P v * J q) * P u = spinProposalCoefficient n v u • P u := by
    rw [htw, spinLevel_twirl, Matrix.smul_mul, spinLevelProjector_mul, if_pos rfl]
  rw [workingDavies_spin_resolution]
  change sectorDavies E P J β X = _
  rw [sectorDavies_block E (spinLevelEnergy_injective n) P (sum_spinLevelProjector n) hstar
    (spinLevelProjector_mul n) J β u X hl hr (fun v ↦ spinProposalCoefficient n v u) hc]
  simp only [htw, spinAcceptance, towerLoss, E]
end Papers.arxiv_2607_21798
end
end
section
namespace DaviesPort.Spin
open Matrix MFHeisGibbs DaviesMFHeis Sl2StarRep Papers.arxiv_2607_21798
private noncomputable def grid (n : ℕ+) (u : SpinLevel n) : ℝ := (twiceSectorSpin n u : ℝ) / 2
private theorem grid_cast (n : ℕ+) (u : SpinLevel n) :
    ((grid n u * (grid n u + 1) : ℝ) : ℂ) = casimirEigenvalue (twiceSectorSpin n u) := by
  simp [grid, casimirEigenvalue_def]
theorem trace_Pi_grid (n : ℕ+) (u : SpinLevel n) :
    (Pi n ((twiceSectorSpin n u : ℝ) / 2)).trace =
      (spinSectorDimension u (twiceSectorSpin n u) : ℂ) := by
  rw [Pi, trace_specProj]
  change (Module.finrank ℂ (Module.End.eigenspace (toEuclideanLin (S2tot n))
    ((grid n u * (grid n u + 1) : ℝ) : ℂ)) : ℂ) = _
  rw [grid_cast]
  change (Module.finrank ℂ (physicalSpinSector n (twiceSectorSpin n u)) : ℂ) = _
  exact_mod_cast ((congrArg (fun m ↦ Module.finrank ℂ (physicalSpinSector m (twiceSectorSpin n u)))
    (twiceSectorSpin_add n u).symm).trans (finrank_physicalSpinSector_admissible _ _))
private theorem grid_inj (n : ℕ+) :
    Function.Injective (fun u : SpinLevel n => grid n u * (grid n u + 1)) := by
  intro u v h
  have he := congrArg Complex.ofReal h
  rw [grid_cast, grid_cast] at he
  have hj := casimirEigenvalue_inj he
  have hu := twiceSectorSpin_add n u
  have hv := twiceSectorSpin_add n v
  exact Fin.ext (by omega)
private theorem eigenvalues_in_grid (n : ℕ+) (i : Fin (n : ℕ) → Bool) :
    ∃ u : SpinLevel n, (S2tot_isHermitian n).eigenvalues i = grid n u * (grid n u + 1) := by
  classical
  let h := S2tot_isHermitian (n : ℕ)
  let r := h.eigenvalues i
  let T := toEuclideanLin (S2tot n)
  let v := h.eigenvectorBasis i
  have heig : v ∈ Module.End.eigenspace T (r : ℂ) := by
    apply Module.End.mem_eigenspace_iff.mpr
    ext x
    simpa [T, v, r, Matrix.toLpLin_apply, Complex.coe_smul] using congrFun (h.mulVec_eigenvectorBasis i) x
  by_contra hno
  have hperp : v ∈ (⨆ j, physicalSpinSector n j)ᗮ := by
    rw [← Submodule.iInf_orthogonal]
    apply (Submodule.mem_iInf _).mpr
    intro j w hw
    by_cases hvalid : j ≤ (n : ℕ) ∧ Even ((n : ℕ) - j)
    · have hdiff : casimirEigenvalue j ≠ (r : ℂ) := by
        intro hsame
        obtain ⟨hle, k, hk⟩ := hvalid
        let u : SpinLevel n := ⟨k, by omega⟩
        have hj : twiceSectorSpin n u = j := by
          have hu := twiceSectorSpin_add n u
          change 2 * k + _ = _ at hu
          omega
        apply hno
        refine ⟨u, Complex.ofReal_injective ?_⟩
        rw [grid_cast, hj]
        exact hsame.symm
      exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).orthogonalFamily_eigenspaces hdiff ⟨w, hw⟩ ⟨v, heig⟩
    · have hz : Module.finrank ℂ (physicalSpinSector n j) = 0 := by
        rw [finrank_physicalSpinSector, if_neg hvalid, mul_zero]
      have : w = 0 := by simpa [Submodule.finrank_eq_zero.mp hz] using hw
      simp [this]
  rw [iSup_physicalSpinSector, Submodule.top_orthogonal_eq_bot] at hperp
  exact (h.eigenvectorBasis.toBasis.ne_zero i) (by simpa [v] using hperp)
theorem sum_Pi_grid (n : ℕ+) :
    (∑ u : SpinLevel n, Pi n ((twiceSectorSpin n u : ℝ) / 2)) = 1 := by
  classical
  let h := S2tot_isHermitian (n : ℕ)
  let U : Matrix (Fin (n : ℕ) → Bool) (Fin (n : ℕ) → Bool) ℂ := h.eigenvectorUnitary
  change ∑ u : SpinLevel n, (U * Matrix.diagonal (fun i =>
    if h.eigenvalues i = grid n u * (grid n u + 1) then (1 : ℂ) else 0) * Uᴴ) = 1
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hdiag (i : Fin (n : ℕ) → Bool) :
      (∑ u : SpinLevel n, (if h.eigenvalues i = grid n u * (grid n u + 1) then (1 : ℂ) else 0)) = 1 := by
    obtain ⟨v,hv⟩ := eigenvalues_in_grid n i
    change h.eigenvalues i = _ at hv
    simp [hv, (grid_inj n).eq_iff]
  have hfun : (∑ u : SpinLevel n, (fun i => if h.eigenvalues i = grid n u * (grid n u + 1)
      then (1 : ℂ) else 0)) = (fun _ => (1 : ℂ)) := by funext i; simpa using hdiag i
  have hsum := map_sum (Matrix.diagonalAddMonoidHom (Fin (n : ℕ) → Bool) ℂ)
    (fun u : SpinLevel n => fun i => if h.eigenvalues i = grid n u * (grid n u + 1)
        then (1 : ℂ) else 0) Finset.univ
  change Matrix.diagonal _ = ∑ u : SpinLevel n, Matrix.diagonal _ at hsum
  rw [← hsum, hfun, Matrix.diagonal_one, mul_one]
  exact h.eigenvectorUnitary.property.2
end DaviesPort.Spin
end
section
open Papers.arxiv_2607_21798
namespace DaviesPort
end DaviesPort
end
section
namespace DaviesPort
open MFHeisGibbs DaviesMFHeis Matrix Papers.arxiv_2607_21798
noncomputable def gridSpin (n : ℕ+) (u : SpinLevel n) : ℝ := (twiceSectorSpin n u : ℝ) / 2
theorem gridSpin_eq (n : ℕ+) (u : SpinLevel n) :
    gridSpin n u = (n : ℝ) / 2 - u := by
  have h : 2 * (u : ℝ) + twiceSectorSpin n u = (n : ℝ) := by
    exact_mod_cast twiceSectorSpin_add n u
  unfold gridSpin
  linarith
end DaviesPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
end DaviesMissionPort
end
section
namespace DaviesPort.Radial
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
noncomputable abbrev spinLevelEnergy (n : ℕ+) (u : SpinLevel n) := energy n (gridSpin n u)
noncomputable abbrev spinLevelProjector (n : ℕ+) (u : SpinLevel n) := Pi n (gridSpin n u)
theorem spinLevelEnergy_injective (n : ℕ+) : Function.Injective (spinLevelEnergy n) := by
  intro u v h
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  change -(gridSpin n u * (gridSpin n u + 1)) / (n : ℕ) =
    -(gridSpin n v * (gridSpin n v + 1)) / (n : ℕ) at h
  have he := (div_left_inj' hn).mp h
  have hnnu : 0 ≤ gridSpin n u := by unfold gridSpin; positivity
  have hnnv : 0 ≤ gridSpin n v := by unfold gridSpin; positivity
  have hz : (gridSpin n u - gridSpin n v) * (gridSpin n u + gridSpin n v + 1) = 0 := by
    nlinarith only [he]
  have hspin := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by linarith))
  rw [gridSpin_eq, gridSpin_eq] at hspin
  apply Fin.ext
  exact_mod_cast (show (u : ℝ) = v by linarith)
theorem Hn_eigenspaceProj (n : ℕ+) (s : ℝ) :
    PaperLib.Matrix.eigenspaceProj (Hn n) (energy n s) = Pi n s := by
  let r : ℝ := -((n : ℕ) : ℝ)⁻¹
  have hr : r ≠ 0 := by dsimp [r]; exact neg_ne_zero.mpr (inv_ne_zero (by exact_mod_cast n.ne_zero))
  have hH : Hn n = r • S2tot n := by
    change (-((n : ℕ) : ℂ)⁻¹) • S2tot n = r • S2tot n
    rw [← Complex.coe_smul]
    simp [r]
  have hE : energy n s = r * (s * (s + 1)) := by unfold energy r; ring
  rw [PaperLib.Matrix.eigenspaceProj_def, hH, hE, spinProj_eq_cfc,
    ← cfc_comp_const_mul r _ _ (((S2tot n).finite_real_spectrum.image _).continuousOn _)
      (S2tot_isHermitian n).isSelfAdjoint]
  apply cfc_congr
  intro t _
  simp [Set.indicator, mul_right_inj' hr]
private theorem energyProjector_mul (n : ℕ+) (x y : ℝ) :
    PaperLib.Matrix.eigenspaceProj (Hn n) x * PaperLib.Matrix.eigenspaceProj (Hn n) y =
      if x = y then PaperLib.Matrix.eigenspaceProj (Hn n) x else 0 := by
  classical
  simp only [PaperLib.Matrix.eigenspaceProj_def]
  rw [← cfc_mul _ _ _ ((Hn n).finite_real_spectrum.continuousOn _)
    ((Hn n).finite_real_spectrum.continuousOn _)]
  split_ifs with he
  · subst y
    apply cfc_congr
    intro t _
    by_cases ht : t = x <;> simp [ht]
  · rw [← cfc_zero ℝ (Hn n)]
    apply cfc_congr
    intro t _
    by_cases ht : t = x <;> simp [ht, he]
theorem energy_mem_iff (n : ℕ+) (μ : ℝ) :
    μ ∈ energyLevels (Hn n) (Hn_isHermitian n) ↔ ∃ u, spinLevelEnergy n u = μ := by
  classical
  let H := Hn (n : ℕ)
  have hH : H.IsHermitian := Hn_isHermitian n
  change μ ∈ (energyLevels H hH : Set ℝ) ↔ _
  rw [energyLevels_eq_spectrum]
  constructor
  · intro hμ
    by_contra! hnone
    have hz : PaperLib.Matrix.eigenspaceProj H μ = 0 := by
      calc
        _ = PaperLib.Matrix.eigenspaceProj H μ * (∑ u : SpinLevel n, Pi n (gridSpin n u)) := by
          have hs : (∑ u : SpinLevel n, Pi n (gridSpin n u)) = 1 := Spin.sum_Pi_grid n
          rw [hs, mul_one]
        _ = 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_eq_zero
          intro u _
          change PaperLib.Matrix.eigenspaceProj (Hn n) μ * Pi n (gridSpin n u) = 0
          rw [← Hn_eigenspaceProj, energyProjector_mul, if_neg (Ne.symm (hnone u))]
    rw [PaperLib.Matrix.eigenspaceProj_def, ← cfc_zero ℝ H] at hz
    have he := cfc_eq_cfc_iff_eqOn (ha := hH.isSelfAdjoint)
      (hf := H.finite_real_spectrum.continuousOn _)
      (hg := H.finite_real_spectrum.continuousOn _) |>.mp hz
    simpa using he hμ
  · rintro ⟨u, rfl⟩
    by_contra hno
    have hz : PaperLib.Matrix.eigenspaceProj H (spinLevelEnergy n u) = 0 := by
      rw [PaperLib.Matrix.eigenspaceProj_def, ← cfc_zero ℝ H]
      apply cfc_congr
      intro x hx
      have hne : x ≠ spinLevelEnergy n u := by rintro rfl; exact hno hx
      simp [hne]
    change PaperLib.Matrix.eigenspaceProj (Hn n) (energy n (gridSpin n u)) = 0 at hz
    rw [Hn_eigenspaceProj] at hz
    have ht := Spin.trace_Pi_grid n u
    change (Pi n (gridSpin n u)).trace = _ at ht
    rw [hz, Matrix.trace_zero] at ht
    exact (Nat.cast_ne_zero.mpr (spinSectorDimension_pos u _).ne' : (spinSectorDimension u
      (twiceSectorSpin n u) : ℂ) ≠ 0) ht.symm
noncomputable def spinLevelEnergyEquiv (n : ℕ+) : SpinLevel n ≃ energyLevels (Hn n) (Hn_isHermitian n) :=
  Equiv.ofBijective (fun u ↦ ⟨spinLevelEnergy n u, (energy_mem_iff n _).mpr ⟨u, rfl⟩⟩)
    ⟨fun _ _ h ↦ spinLevelEnergy_injective n (congrArg Subtype.val h), fun μ ↦ by
      obtain ⟨u, hu⟩ := (energy_mem_iff n μ.val).mp μ.property
      exact ⟨u, Subtype.ext hu⟩⟩
end DaviesPort.Radial
end
section
namespace DaviesPort.Projected
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798 HeisenbergPort
open scoped Matrix.Norms.L2Operator
theorem projector_eq (n : ℕ+) (u : SpinLevel n) : Pi n (gridSpin n u) = spinLevelProjector n u := by
  rw [← Radial.Hn_eigenspaceProj, Hn_eq_workingHamiltonian]
  exact workingHamiltonian_eigenspaceProj_level n u
end DaviesPort.Projected
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis
theorem expand_of_highest {I : Type*} [DecidableEq I] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (l : ℕ) (S : Finset I) (u : I)
    (X : I → ℤ → V) (c : I → ℂ) (M F : V →ₗ[ℂ] V)
    (hcomm : ∀ x, F (M x) = M (F x))
    (lower : ∀ r, -(l:ℤ)<r → r≤l → ∀ i, i=u ∨ i ∈ S →
      M (X i r) = (-magneticStep l r : ℂ) • X i (r-1))
    (ht : F (X u l) = ∑ t ∈ S, c t • X t l)
    (q : ℤ) (hmin : -(l:ℤ) ≤ q) (hmax : q ≤ l) :
    F (X u q) = ∑ t ∈ S, c t • X t q := by
  apply valid_weight_induction ht _ q hmin hmax
  intro r hr hr' hh
  have H := hcomm (X u r)
  rw [lower r hr hr' u (Or.inl rfl),map_smul,hh,map_sum] at H
  have ht' (t : I) (ham : t ∈ S) : M (c t • X t r) =
      (-magneticStep l r : ℂ) • (c t • X t (r-1)) := by
    rw [map_smul,lower r hr hr' t (Or.inr ham),smul_comm]
  rw [Finset.sum_congr rfl ht',← Finset.smul_sum] at H
  have hp : (0:ℝ)<l+r := by exact_mod_cast (show (0:ℤ)<l+r by omega)
  have hp' : (0:ℝ)<l-r+1 := by exact_mod_cast (show (0:ℤ)<l-r+1 by omega)
  exact smul_right_injective _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (mul_pos hp hp')).ne')) H
theorem trace_coeff_of_expansion {I : Type*} [DecidableEq I] (n : ℕ) (S : Finset I)
    (X : I → Op n) (c : I → ℂ) (Y : Op n) (j : I)
    (h : Y = ∑ i ∈ S, c i • X i)
    (hortho : ∀ i ∈ S, trace ((X j)ᴴ*X i) = if i=j then 1 else 0) :
    trace ((X j)ᴴ*Y) = if j ∈ S then c j else 0 := by
  rw [h,Finset.mul_sum,trace_sum]
  simp only [Matrix.mul_smul,trace_smul,smul_eq_mul]
  calc _ = ∑ i ∈ S, c i * (if i=j then 1 else 0) := by
          exact Finset.sum_congr rfl fun i hi ↦ congrArg (c i * ·) (hortho i hi)
       _ = _ := by simp [mul_ite]
end DaviesPort.ExplicitTensors
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
noncomputable def hsDaviesCoefficient (n : ℕ+) (β : ℝ) (l : ℕ) (u t : SpinLevel n) : ℝ :=
  (if t=u then towerLoss n β u else 0) -
    spinAcceptance β (spinLevelEnergy n u - spinLevelEnergy n t) * towerTwirlCoefficient n l u t
theorem hsDaviesCoefficient_offdiag (n : ℕ+) (β : ℝ) (l : ℕ) {u t : SpinLevel n}
    (h : u ≠ t) : hsDaviesCoefficient n β l u t ≤ 0 := by
  rw [hsDaviesCoefficient,if_neg h.symm,zero_sub,neg_nonpos]
  exact mul_nonneg (le_min zero_le_one (Real.exp_nonneg _)) (towerTwirlCoefficient_nonneg_of_ne n l h)
theorem hsDaviesCoefficient_mono (n : ℕ+) (β : ℝ) {l k : ℕ} (hl : l ≤ k) (u t : SpinLevel n)
    (hu : k ≤ twiceSectorSpin n u) (ht : k ≤ twiceSectorSpin n t) :
    hsDaviesCoefficient n β l u t ≤ hsDaviesCoefficient n β k u t :=
  sub_le_sub_left (mul_le_mul_of_nonneg_left (towerTwirlCoefficient_antitone n u t hl hu ht)
    (le_min zero_le_one (Real.exp_nonneg _))) _
theorem highestHS_twirl (n : ℕ+) (l : ℕ) (u : SpinLevel n) (hu : l ≤ twiceSectorSpin n u) :
    spinTwirl n (highestHSVector n l u) =
      ∑ t, (towerTwirlCoefficient n l u t : ℂ) • highestHSVector n l t := by
  calc _ = (∑ t, spinLevelProjector n t) * spinTwirl n (highestHSVector n l u) := by
            rw [sum_spinLevelProjector,one_mul]
       _ = _ := by simp only [Finset.sum_mul,spinTwirl_highestHSVector n l u _ hu]
theorem highestHS_davies (n : ℕ+) (β : ℝ) (l : ℕ) (u : SpinLevel n)
    (hu : l ≤ twiceSectorSpin n u) :
    -(workingDavies n β (highestHSVector n l u)) =
      ∑ t, (hsDaviesCoefficient n β l u t : ℂ) • highestHSVector n l t := by
  let X := highestHSVector n l
  have hB (t : SpinLevel n) : spinLevelProjector n t * X t = X t ∧ X t * spinLevelProjector n t = X t := by
    simpa [X] using highestHSVector_block n l t t
  have h (t : SpinLevel n) : spinLevelProjector n t * spinTwirl n (X u) * spinLevelProjector n t =
      (towerTwirlCoefficient n l u t : ℂ) • X t := by
    rw [spinTwirl_highestHSVector n l u t hu,Matrix.smul_mul,(hB t).2]
  rw [workingDavies_single_block n β u (X u) (hB u).1 (hB u).2,neg_sub]
  change towerLoss n β u • X u -
    ∑ t, spinAcceptance β (spinLevelEnergy n u - spinLevelEnergy n t) •
      (spinLevelProjector n t * spinTwirl n (X u) * spinLevelProjector n t) = _
  simp only [h,hsDaviesCoefficient,Complex.ofReal_sub,sub_smul,Finset.sum_sub_distrib]
  congr 1
  · simp [apply_ite Complex.ofReal,ite_smul,X]
  · apply Finset.sum_congr rfl
    intro t _
    simp only [X,Complex.ofReal_mul,mul_smul,Complex.coe_smul]
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis
open Papers.arxiv_2607_21798.AngularSymbol
private theorem tensorCG_swap (d l : ℕ) (hl : l ≤ d) (q a b : ℤ) :
    tensorCG d l q b a = tensorCG d l (-q) a b := by
  have ht : triangle d d (2*l) := by unfold triangle; omega
  unfold tensorCG
  rw [show (2:ℤ)*l = ((2*l:ℕ):ℤ) by push_cast;ring]
  simp only [cgD_eq_angular _ _ _ _ _ _ ht,clebschGordan,sub_self,zero_add]
  have hp : phase (2*q/2) = phase (2*(-q)/2) := by
    unfold phase
    split_ifs <;> omega
  rw [hp]
  congr 1
  let x := (d:ℤ)-2*b
  let y := 2*a-(d:ℤ)
  let z := -(2*q)
  have h : threeJ d d (2*l) (-y) (-x) (-z) = threeJ d d (2*l) x y z := by
    rw [threeJ_neg,← threeJ_swap]
  convert h.symm using 2 <;> dsimp [x,y,z] <;> ring
private theorem csRow_swap (d l : ℕ) (hl : l ≤ d) (q : ℤ) (a b : ℕ) :
    csRow d l q b a = (phase q : ℝ) * csRow d l (-q) a b := by
  unfold csRow
  rw [tensorCG_swap d l hl]
  by_cases h : q = (a:ℤ)-b
  · have hh : phase b = phase (q+(a:ℤ)) := by
      unfold phase
      split_ifs <;> omega
    rw [phase_add,phase_nat,phase_nat] at hh
    have hh' : (-1:ℝ)^b = (phase q : ℝ) * (-1:ℝ)^a := by exact_mod_cast hh
    rw [hh',mul_assoc]
  · have hz : tensorCG d l (-q) a b = 0 := by
      rw [tensorCG,cgD,if_neg (by rintro ⟨he,_⟩; omega)]
    simp [hz]
theorem tensor_adjoint (n : ℕ) (s : spins n) (l : ℕ) (hl : l ≤ twoS s) (q : ℤ) :
    (Tsph n s l q)ᴴ = ((phase q : ℤ) : ℂ) • Tsph n s l (-q) := by
  rw [csRow_synthesis,csRow_synthesis]
  simp only [conjTranspose_smul,conjTranspose_sum,Complex.star_def,Complex.conj_ofReal,Eop_adjoint]
  rw [smul_comm ((phase q : ℤ):ℂ)]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [csRow_swap _ _ hl q a b,Complex.ofReal_mul,smul_smul]
  simp
theorem tensor_raise_top (n : ℕ) (s : spins n) (l : ℕ) (hl : l ≤ twoS s) :
    Splus n * Tsph n s l l - Tsph n s l l * Splus n = 0 := by
  have hh := tensor_lower n s l (-(l:ℤ)) hl le_rfl (by omega)
  have he : magneticStep l (-(l:ℤ)) = 0 := by simp [magneticStep]
  rw [he,Complex.ofReal_zero,neg_zero,zero_smul] at hh
  have ht := congrArg Matrix.conjTranspose hh
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,conjTranspose_zero,
    raised_adjoint,tensor_adjoint n s l hl,neg_neg,
    Matrix.smul_mul,Matrix.mul_smul,← smul_sub] at ht
  have hphase : ((phase (-(l:ℤ)) : ℤ):ℂ) ≠ 0 := by unfold phase;split <;> norm_num
  exact sub_eq_zero.mpr (sub_eq_zero.mp ((smul_eq_zero.mp ht).resolve_left hphase)).symm
end DaviesPort.ExplicitTensors
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort Sl2StarRep
open scoped DaviesMissionPort.ObservableHilbert
theorem tensor_rank_highest (n : ℕ) (s : spins n) (l : ℕ) (hl : l ≤ twoS s) :
    (-2:ℂ) • Lsu2 n (Tsph n s l l) = ((l*(l+1):ℕ):ℂ) • Tsph n s l l := by
  let Z := adjointAxis n 2
  let P := adjointAxis n 0 + Complex.I • adjointAxis n 1
  let M := adjointAxis n 0 - Complex.I • adjointAxis n 1
  let X := Tsph n s l l
  have hv : X ∈ sector Z P M (2*l) (2*l:ℕ) := by
    apply (observableSl2StarRep n).mem_sector_top_iff_sp_eq_zero.mpr
    constructor
    · have hh := tensor_raise_top n s l hl
      simp only [Splus,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul] at hh
      change (Stot n 0*X-X*Stot n 0) + Complex.I • (Stot n 1*X-X*Stot n 1) = 0
      dsimp only [X]
      rw [smul_sub]
      linear_combination (norm := abel) hh
    · change (2:ℂ) • (Stot n 2 * X - X * Stot n 2) = _
      rw [tensor_weight,smul_smul,Int.cast_natCast]
      norm_cast
  have hc := (mem_sector_iff.mp hv).1
  dsimp only [Z,P,M] at hc
  rw [physical_adjoint_casimir,LinearMap.smul_apply,casimirEigenvalue_def] at hc
  convert hc using 2 <;> push_cast <;> ring
theorem tensor_rank (n : ℕ) (s : ℝ) (l : ℕ) (q : ℤ) (hs : ValidLabel n s l q) :
    (-2:ℂ) • Lsu2 n (Tsph n s l q) = ((l*(l+1):ℕ):ℂ) • Tsph n s l q := by
  have hl : l ≤ twoS s := (Nat.le_floor hs.2.1)
  exact tensor_rank_of_highest n ⟨s,hs.1⟩ l hl (tensor_rank_highest n ⟨s,hs.1⟩ l hl) q
    (abs_le.mp hs.2.2).1 (abs_le.mp hs.2.2).2
end DaviesPort.ExplicitTensors
end
section
namespace Papers.arxiv_2607_21798
section
open Finset
variable {N : ℕ}
noncomputable def pathGeneratorNorm (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  univ.sup' univ_nonempty fun u ↦ ∑ v, |L u v|
noncomputable def pathPrefixConductance [NeZero N]
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (p : Fin (N + 1) → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i : Fin N ↦
    p i.castSucc * L i.succ i.castSucc /
      min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u)
private theorem path_energy_eq {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {p : Fin (N + 1) → ℝ} (hcol : ∀ u, ∑ v, L v u = 0)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (f : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, (p i.castSucc * L i.succ i.castSucc) * (f i.succ - f i.castSucc) ^ 2) =
      -(∑ u, p u * f u * ∑ v, L v u * f v) := by
  have hinc (u) : (∑ v, L v u * f v) = ∑ v, L v u * (f v - f u) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hcol, zero_mul, sub_zero]
  simp_rw [hinc, mul_sum]
  let T (u v) := p u * f u * (L v u * (f v - f u))
  have hed := path_sum_adjacent T (by
    intro u v h₁ h₂
    by_cases he : u = v
    · simp [T, he]
    · simp [T, hband u v he h₁ h₂])
  change _ = -(∑ u, ∑ v, T u v)
  rw [hed, ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  dsimp [T]
  linear_combination f i.succ * (f i.succ - f i.castSucc) * hrev i.castSucc i.succ
private theorem path_degree_eq {L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {p : Fin (N + 1) → ℝ} (hcol : ∀ u, ∑ v, L v u = 0)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (u : Fin (N + 1)) :
    (∑ i : Fin N, if u = i.castSucc ∨ u = i.succ then p i.castSucc * L i.succ i.castSucc else 0) =
      p u * (-L u u) := by
  let T (a b) := if u = a ∧ a ≠ b then p a * L b a else 0
  have hedge := path_sum_adjacent T (by
    intro a b h₁ h₂
    by_cases e : a = b
    · simp [T, e]
    · simp [T, hband a b e h₁ h₂])
  have hrow (a) : (∑ b, T a b) = (if u = a then p a * (-L a a) else 0) := by
    by_cases h : u = a
    · have hsplit (b) : L b a = (if a ≠ b then L b a else 0) + (if a = b then L b a else 0) := by
        by_cases e : a = b <;> simp [e]
      have hsum := sum_congr (s₁ := univ) rfl (fun b _ ↦ hsplit b)
      simp only [sum_add_distrib, hcol, sum_ite_eq, mem_univ, ite_true] at hsum
      have hneg : (∑ b, if a ≠ b then L b a else 0) = -L a a := by linarith only [hsum]
      rw [← hneg, mul_sum]
      simp [T, h, mul_ite]
    · simp [T, h]
  simp only [hrow, sum_ite_eq, mem_univ, ite_true] at hedge
  rw [← sum_add_distrib] at hedge
  rw [hedge]
  apply sum_congr rfl
  intro i _
  have hlr : i.castSucc ≠ i.succ := ne_of_lt Fin.castSucc_lt_succ
  simp only [T, hrev i.succ i.castSucc]
  by_cases he : u = i.castSucc <;> by_cases he' : u = i.succ <;> simp_all
theorem pathGenerator_poincare [NeZero N] (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) (hp : ∀ u, 0 < p u) (hnorm : ∑ u, p u = 1)
    (hcol : ∀ u, ∑ v, L v u = 0) (hoff : ∀ u v, u ≠ v → 0 ≤ L v u)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v) (f : Fin (N + 1) → ℝ) :
    pathPrefixConductance L p ^ 2 * (∑ u, p u * (f u - ∑ v, p v * f v) ^ 2) ≤
      2 * pathGeneratorNorm L * (-(∑ u, p u * f u * ∑ v, L v u * f v)) := by
  let c (i : Fin N) := p i.castSucc * L i.succ i.castSucc
  let t (i : Fin N) := min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u)
  let Φ := pathPrefixConductance L p
  let B := pathGeneratorNorm L
  have hc (i : Fin N) : 0 ≤ c i := mul_nonneg (hp _).le (hoff _ _ (ne_of_lt Fin.castSucc_lt_succ))
  have ht (i : Fin N) : 0 < t i := lt_min
    (sum_pos (fun u _ ↦ hp u) ⟨i.castSucc, mem_Iic.mpr le_rfl⟩)
    (sum_pos (fun u _ ↦ hp u) ⟨i.succ, mem_Ici.mpr le_rfl⟩)
  have hΦ : 0 ≤ Φ := le_inf' _ _ (fun i _ ↦ div_nonneg (hc i) (ht i).le)
  have hcut (i) : Φ * t i ≤ c i := (le_div_iff₀ (ht i)).mp
    (inf'_le (fun j : Fin N ↦ c j / t j) (mem_univ i))
  have hnormB (u) : -L u u ≤ B := calc
    _ ≤ |L u u| := neg_le_abs _
    _ ≤ ∑ v, |L u v| := single_le_sum (fun v _ ↦ abs_nonneg (L u v)) (mem_univ u)
    _ ≤ _ := le_sup' (fun x ↦ ∑ v, |L x v|) (mem_univ u)
  have hB : 0 ≤ B := (sum_nonneg (s := univ) (fun v _ ↦ abs_nonneg (L 0 v))).trans
    (le_sup' (fun x ↦ ∑ v, |L x v|) (mem_univ 0))
  have hCheeg := path_dirichlet_cheeger p c (fun u ↦ (hp u).le) hnorm hc hΦ hB hcut
    (fun u ↦ (path_degree_eq hcol hband hrev u).le.trans
      ((mul_le_mul_of_nonneg_left (hnormB u) (hp u).le).trans_eq (mul_comm ..))) f
  have henergy := path_energy_eq hcol hband hrev f
  rw [← henergy]
  exact hCheeg
end
end Papers.arxiv_2607_21798
end
section
namespace Papers.arxiv_2607_21798
open Finset
theorem pathGenerator_complex_bound {N : ℕ} [NeZero N]
    (L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (p : Fin (N + 1) → ℝ) (hp : ∀ u, 0 < p u) (hnorm : ∑ u, p u = 1)
    (hcol : ∀ u, ∑ v, L v u = 0) (hoff : ∀ u v, u ≠ v → 0 ≤ L v u)
    (hband : ∀ u v, u ≠ v → u.val ≠ v.val + 1 → v.val ≠ u.val + 1 → L v u = 0)
    (hrev : ∀ u v, p u * L v u = p v * L u v)
    (μ : ℂ) (hμ : μ ≠ 0) (x : Fin (N + 1) → ℂ) (hx : x ≠ 0)
    (he : ∀ u, ∑ v, (L u v : ℂ) * x v = μ * x u) :
    pathPrefixConductance L p ^ 2 / (2 * pathGeneratorNorm L) ≤ -μ.re := by
  classical
  let f (u) := x u / (p u : ℂ)
  have hpf (u) : (p u : ℂ) * f u = x u := mul_div_cancel₀ _ (by exact_mod_cast (hp u).ne')
  have hzero : ∑ u, x u = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hμ
    rw [mul_sum]
    simp_rw [← he, sum_comm (f := fun u v ↦ (L u v : ℂ) * x v), ← sum_mul,
      ← Complex.ofReal_sum, hcol, Complex.ofReal_zero, zero_mul, sum_const_zero]
  have center := hzero
  simp_rw [← hpf] at center
  have hR := congrArg Complex.re center
  have hI := congrArg Complex.im center
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hR
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at hI
  have back (u) : ∑ v, (L v u : ℂ) * f v = μ * f u := by
    have ht (v) : (L u v : ℂ) * x v = (p u : ℂ) * ((L v u : ℂ) * f v) := by
      rw [← hpf v, ← mul_assoc, ← mul_assoc, mul_comm (L u v : ℂ), ← Complex.ofReal_mul,
        ← hrev u v, Complex.ofReal_mul]
    have h := he u
    simp only [ht, ← mul_sum] at h
    rw [← hpf u, mul_left_comm] at h
    exact mul_left_cancel₀ (by exact_mod_cast (hp u).ne') h
  have br (u) := congrArg Complex.re (back u)
  have bi (u) := congrArg Complex.im (back u)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at br
  simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at bi
  let Q := fun (g : Fin (N+1) → ℝ) ↦ ∑ u, p u * g u ^ 2
  have obs := pathGenerator_poincare L p hp hnorm hcol hoff hband hrev
  have r := obs (fun u ↦ (f u).re)
  have i := obs (fun u ↦ (f u).im)
  simp only [hR, sub_zero, br] at r
  simp only [hI, sub_zero, bi] at i
  have energy :
      -(∑ u, p u * (f u).re * (μ.re * (f u).re - μ.im * (f u).im)) +
      -(∑ u, p u * (f u).im * (μ.re * (f u).im + μ.im * (f u).re)) =
      -μ.re * (Q (fun u ↦ (f u).re) + Q (fun u ↦ (f u).im)) := by
    simp only [Q, ← sum_neg_distrib, mul_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  have bound := add_le_add r i
  rw [← mul_add, ← mul_add, energy, ← mul_assoc] at bound
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
  have hfu : f u ≠ 0 := div_ne_zero hu (by exact_mod_cast (hp u).ne')
  have hq : 0 < Q (fun v ↦ (f v).re) + Q (fun v ↦ (f v).im) := by
    simp only [Q, ← sum_add_distrib, ← mul_add]
    apply sum_pos' (fun v _ ↦ mul_nonneg (hp v).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    refine ⟨u, mem_univ _, mul_pos (hp u) ?_⟩
    simpa only [pow_two, Complex.normSq_apply] using Complex.normSq_pos.mpr hfu
  have hB : 0 < pathGeneratorNorm L := by
    by_contra! h
    have hz (a b) : L a b = 0 := by
      apply abs_nonpos_iff.mp
      exact (single_le_sum (fun j _ ↦ abs_nonneg (L a j)) (mem_univ b)).trans
        ((le_sup' (fun z ↦ ∑ j, |L z j|) (mem_univ a)).trans h)
    have hc := he u
    simp only [hz, Complex.ofReal_zero, zero_mul, sum_const_zero] at hc
    exact (mul_ne_zero hμ hu) hc.symm
  exact (div_le_iff₀ (mul_pos two_pos hB)).mpr
    ((le_of_mul_le_mul_right bound hq).trans_eq (mul_comm ..))
end Papers.arxiv_2607_21798
end
section
open Finset Papers.arxiv_2607_21798
namespace DaviesPort
private theorem adjacent_sum_le {N : ℕ} (u : Fin (N + 1)) (f : Fin (N + 1) → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ v, f v ≤ B)
    (hzero : ∀ v, v.val ≠ u.val + 1 → u.val ≠ v.val + 1 → f v = 0) : ∑ v, f v ≤ 2 * B := by
  have step (P : Fin (N + 1) → Prop) [DecidablePred P]
      (hq : ∀ j k, P j → P k → j = k) : (∑ v, if P v then f v else 0) ≤ B := by
    by_cases hw : ∃ j, P j
    · obtain ⟨j, hj⟩ := hw
      rw [sum_eq_single j]
      · simpa [hj] using hb j
      · intro b _ hne
        simp [show ¬P b from fun hh ↦ hne (hq b j hh hj)]
      · simp
    · push Not at hw
      simpa [hw] using hB
  have hs (v) : f v = (if v.val = u.val + 1 then f v else 0) +
      (if u.val = v.val + 1 then f v else 0) := by
    split_ifs with h₁ h₂ <;> first | omega | simp_all
  rw [sum_congr rfl (fun v _ ↦ hs v), sum_add_distrib]
  have h₁ := step (fun v ↦ v.val = u.val + 1) (fun j k hj hk ↦ Fin.ext (by omega))
  have h₂ := step (fun v ↦ u.val = v.val + 1) (fun j k hj hk ↦ Fin.ext (by omega))
  linarith
private theorem spinRate_norm_le (n : ℕ+) (β : ℝ) :
    pathGeneratorNorm (Matrix.of (spinRate n β)) ≤ 4 * (n : ℝ) := by
  have hz (u v : SpinLevel n) (h : u.val ≠ v.val + 1) (h' : v.val ≠ u.val + 1) :
      spinJumpRate n β u v = 0 := by simp [spinJumpRate, h, h']
  have hinc (u : SpinLevel n) : (∑ v, spinJumpRate n β u v) ≤ 2 * (n : ℝ) :=
    adjacent_sum_le _ _ _ (by positivity) (fun _ ↦ spinJumpRate_le_size ..) (fun v h h' ↦ hz u v h' h)
  have hdec (u : SpinLevel n) : (∑ v, spinJumpRate n β v u) ≤ 2 * (n : ℝ) :=
    adjacent_sum_le _ _ _ (by positivity) (fun _ ↦ spinJumpRate_le_size ..) (fun v h h' ↦ hz v u h h')
  apply sup'_le
  intro u _
  calc
    ∑ v, |Matrix.of (spinRate n β) u v| ≤ ∑ v, (spinJumpRate n β u v +
        if u = v then ∑ w, spinJumpRate n β w u else 0) := by
      apply sum_le_sum
      intro v _
      by_cases huv : u = v
      · subst v
        have h := abs_sub (spinJumpRate n β u u) (∑ w, spinJumpRate n β w u)
        simpa [spinRate, abs_of_nonneg (spinJumpRate_nonneg ..),
          abs_of_nonneg (sum_nonneg (fun w _ ↦ spinJumpRate_nonneg n β w u))] using h
      · simp [spinRate, huv, abs_of_nonneg (spinJumpRate_nonneg ..)]
    _ ≤ _ := by simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true]; linarith [hinc u, hdec u]
theorem spinRate_complex_eigenvalue_lower {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+) (μ : ℂ), μ ≠ 0 → ∀ x : SpinLevel n → ℂ, x ≠ 0 →
    (∀ u, ∑ v, (spinRate n β u v : ℂ) * x v = μ * x u) →
      c * (if β = 2 then (Real.sqrt n)⁻¹ else 1) ≤ -μ.re := by
  obtain ⟨a, ha, hcut⟩ := spinEdgeCapacity_lower hβ
  refine ⟨a ^ 2 / 8, by positivity, fun n μ hμ x hx he ↦ ?_⟩
  by_cases hn : (n : ℕ) / 2 = 0
  · have hz (v u : SpinLevel n) : spinJumpRate n β v u = 0 := by
      have huv := u.isLt
      have hvu := v.isLt
      simp [spinJumpRate, show u.val ≠ v.val + 1 by omega, show v.val ≠ u.val + 1 by omega]
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
    have h := he u
    simp [spinRate, hz] at h
    exact (h.elim hμ hu).elim
  let : NeZero ((n : ℕ) / 2) := ⟨hn⟩
  let L := Matrix.of (spinRate n β)
  let p := spinProbability n β
  have hp : ∀ u, 0 < p u := fun _ ↦ spinProbability_pos ..
  have hΦ : a * n / spinCDFWidth n β 1 ≤ pathPrefixConductance L p := by
    apply le_inf'
    intro i _
    have ht : 0 < min (∑ u ∈ Iic i.castSucc, p u) (∑ u ∈ Ici i.succ, p u) := lt_min
      (sum_pos (fun u _ ↦ hp u) ⟨i.castSucc, mem_Iic.mpr le_rfl⟩)
      (sum_pos (fun u _ ↦ hp u) ⟨i.succ, mem_Ici.mpr le_rfl⟩)
    exact (le_div_iff₀ ht).mpr (hcut n i)
  have hl := pathGenerator_complex_bound L p hp (spinProbability_sum ..) (spinRate_column_sum n β)
    (fun u v h ↦ by simp [L, spinRate, h.symm, spinJumpRate_nonneg])
    (fun u v h h₁ h₂ ↦ by simp [L, spinRate, spinJumpRate, h.symm, h₁, h₂])
    (spinProbability_detailed_balance n β) μ hμ x hx he
  have hnorm : 0 < pathGeneratorNorm L := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hx
    by_contra! h
    have hz (i j) : L i j = 0 := abs_nonpos_iff.mp <|
      (single_le_sum (fun v _ ↦ abs_nonneg (L i v)) (mem_univ j)).trans
        ((le_sup' (fun z ↦ ∑ v, |L z v|) (mem_univ i)).trans h)
    have he' : ∑ v, (L u v : ℂ) * x v = μ * x u := he u
    simp [hz] at he'
    exact he'.elim hμ hu
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hw : 0 < spinCDFWidth n β 1 := by unfold spinCDFWidth; positivity
  have hsq := pow_le_pow_left₀ (show 0 ≤ a * (n : ℝ) / spinCDFWidth n β 1 by positivity) hΦ 2
  have hbd : (a * n / spinCDFWidth n β 1) ^ 2 / (8 * (n : ℝ)) ≤ -μ.re := by
    apply le_trans _ hl
    exact div_le_div₀ (sq_nonneg _) hsq (mul_pos two_pos hnorm)
      (by linarith [spinRate_norm_le n β] : 2 * pathGeneratorNorm L ≤ 8 * (n : ℝ))
  have hs : (spinCDFWidth n β 1) ^ 2 = (n : ℝ) * (if β = 2 then Real.sqrt n else 1) := by
    unfold spinCDFWidth
    split_ifs <;> simp only [one_mul, mul_one]
    · rw [← Real.rpow_mul_natCast hnpos.le, Real.sqrt_eq_rpow,
        show (3 / 4 : ℝ) * (2 : ℕ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hnpos.ne']
      ring
    · rw [← Real.rpow_mul_natCast hnpos.le]
      norm_num
  convert hbd using 1
  rw [div_pow, hs]
  split_ifs <;> field_simp
end DaviesPort
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
noncomputable def spinLabelEquiv (n : ℕ+) : SpinLevel n ≃ spins n := by
  classical
  let e (u : SpinLevel n) : spins n := ⟨gridSpin n u,
    Finset.mem_image.mpr ⟨u.val, Finset.mem_range.mpr u.isLt, (gridSpin_eq n u).symm⟩⟩
  apply Equiv.ofBijective e
  constructor
  · intro i j h
    have he := congrArg Subtype.val h
    change gridSpin n i = gridSpin n j at he
    simp only [gridSpin_eq, sub_right_inj] at he
    apply Fin.ext
    exact_mod_cast he
  · intro s
    obtain ⟨k, hk, hks⟩ := Finset.mem_image.mp s.property
    refine ⟨⟨k, Finset.mem_range.mp hk⟩, Subtype.ext ?_⟩
    change gridSpin _ _ = _
    exact (gridSpin_eq _ _).trans hks
@[simp] theorem spinLabelEquiv_apply (n : ℕ+) (u : SpinLevel n) :
    (spinLabelEquiv n u : ℝ) = gridSpin n u := rfl
theorem physical_matGap_of_rates (β : ℝ) (hβ : 0 ≤ β) :
    ∃ c > 0, ∀ (n : ℕ+),
      (∀ u v : SpinLevel n, Lcg β n (gridSpin n u) (gridSpin n v) = (spinRate n β u v : ℂ)) →
      ((c * (if β = 2 then (Real.sqrt (n : ℝ))⁻¹ else 1) : ℝ) : EReal) ≤ matGap (LcgMat β n) := by
  obtain ⟨c, hc, h⟩ := spinRate_complex_eigenvalue_lower hβ
  refine ⟨c, hc, fun n hL ↦ ?_⟩
  apply le_sInf
  rintro _ ⟨μ, ⟨⟨x, _, hx, he⟩, hμ⟩, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  let e := spinLabelEquiv n
  apply h n μ hμ (x ∘ e)
  · intro hz
    apply hx
    ext i
    obtain ⟨u, rfl⟩ := e.surjective i
    exact congrFun hz u
  · intro u
    have h' := congrFun he (e u)
    change (∑ v : spins n, Lcg β n (e u) v * x v) = μ * x (e u) at h'
    rw [← Equiv.sum_comp e (fun v ↦ Lcg β n (e u) v * x v)] at h'
    simpa only [e, spinLabelEquiv_apply, hL, Function.comp_apply] using h'
end DaviesPort
end
section
section
namespace Papers.arxiv_2607_21798
noncomputable def highestRaiseScale (d l : ℕ) : ℝ :=
  Real.sqrt (((d-l).factorial : ℝ) * (2*l+1).factorial /
    (l.factorial^2 * (d+l+1).factorial))
theorem highestRaiseScale_pos (d l : ℕ) : 0 < highestRaiseScale d l := by
  unfold highestRaiseScale
  positivity
end Papers.arxiv_2607_21798
end
end
section
namespace DaviesPort.ExplicitTensors
open Finset PaperLib.RepresentationTheory.SU2 Papers.arxiv_2607_21798
noncomputable def raiseAmplitude (d l i : ℕ) : ℝ :=
  Real.sqrt (((d-i).factorial : ℝ) * (i+l).factorial / (i.factorial * (d-i-l).factorial))
private abbrev f (t : ℕ) : ℝ := t.factorial
theorem highest_racah (d l i : ℕ) (h : i + l ≤ d) :
    racahCoefficient d d (d-l) i (d-(i+l)) 0 =
      (-1 : ℝ)^i * (highestRaiseScale d l * raiseAmplitude d l i) := by
  rw [racahCoefficient, if_pos ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩]
  dsimp only
  rw [Finset.sum_eq_single i]
  · rw [if_pos ⟨by omega, by omega, by omega, by omega⟩]
    simp only [show d+d-2*(d-l)=2*l by omega, show d-(d-l)=l by omega,
      show d+d-(d-l)+1=d+l+1 by omega, show d-(i+l)=d-i-l by omega,
      show d-(d-i-l)=i+l by omega, show d-l-i=d-i-l by omega, show i+l-i=l by omega,
      show d+i-(d-l+i)=l by omega, show d-i-l+i-(d-l)=0 by omega, Nat.sub_self, Nat.sub_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    let X : ℝ := (2*l+1 : ℝ) * f (d-l)*f l*f l / f (d+l+1) *
      (f (d-i)*f i*f (i+l)*f (d-i-l)*f (2*l))
    let D : ℝ := f i*f (d-i-l)*f l*f l
    change Real.sqrt X * ((-1 : ℝ)^i / D) = _
    have hD : 0 < D := by dsimp [D,f]; positivity
    have hX : 0 ≤ X := by dsimp [X,f]; positivity
    have hpos : Real.sqrt X / D = highestRaiseScale d l * raiseAmplitude d l i := by
      apply (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) hD.le)
        (mul_nonneg (highestRaiseScale_pos _ _).le (Real.sqrt_nonneg _))).mp
      conv_rhs => rw [mul_pow]
      rw [div_pow, Real.sq_sqrt hX, highestRaiseScale,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.factorial_succ (2*l),
        Nat.cast_mul, Nat.cast_succ, Nat.cast_mul, Nat.cast_ofNat]
      dsimp [X,D,f]
      field_simp (disch := positivity)
    rw [← hpos]
    ring
  · intro k hk hne
    rw [if_neg (by omega)]
  · intro hk
    simp only [Finset.mem_range] at hk
    omega
private theorem choose_convolution (l k : ℕ) :
    ∑ i ∈ range (k+1), ((l+i).choose l : ℝ) * ((l+(k-i)).choose l : ℝ) =
      ((2*l+1+k).choose (2*l+1) : ℝ) := by
  have H := congrArg (fun u : (PowerSeries ℝ)ˣ => PowerSeries.coeff k (u.val))
    (PowerSeries.invOneSubPow_add ℝ (l+1) (l+1))
  change PowerSeries.coeff k _ = PowerSeries.coeff k _ at H
  simpa only [show l+1+(l+1) = (2*l+1)+1 by omega, Units.val_mul,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mul,
    PowerSeries.coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using H.symm
private theorem choose_factor (l i : ℕ) : (((l+i).choose l : ℕ) : ℝ) =
    ((l+i).factorial : ℝ) / (l.factorial * i.factorial) := by
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast (by simpa [Nat.mul_assoc] using
    (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right l i)) :
      (l+i).choose l * (l.factorial*i.factorial) = (l+i).factorial)
theorem highest_coeff_square (d l i : ℕ) (h : i+l ≤ d) :
    (highestRaiseScale d l * raiseAmplitude d l i)^2 =
      (((l+i).choose l : ℝ) * ((l+(d-l-i)).choose l : ℝ)) /
        (((2*l+1+(d-l)).choose (2*l+1) : ℕ) : ℝ) := by
  rw [mul_pow, highestRaiseScale, raiseAmplitude, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), choose_factor, choose_factor, choose_factor]
  rw [show l+i=i+l by omega, show l+(d-l-i)=d-i by omega,
    show 2*l+1+(d-l)=d+l+1 by omega, show d-l-i=d-i-l by omega]
  field_simp (disch := positivity) <;> ring
theorem highest_coeff_norm (d l : ℕ) (h : l ≤ d) :
    ∑ i ∈ range (d-l+1), (highestRaiseScale d l * raiseAmplitude d l i)^2 = 1 := by
  calc
    _ = ∑ i ∈ range (d-l+1), (((l+i).choose l : ℝ) * ((l+(d-l-i)).choose l : ℝ)) /
          (((2*l+1+(d-l)).choose (2*l+1) : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact highest_coeff_square d l i (by have := Finset.mem_range.mp hi; omega)
    _ = 1 := by
      rw [← Finset.sum_div, choose_convolution, div_self]
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right (2*l+1) (d-l))).ne'
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798 Finset
noncomputable def coeff (d l a b : ℕ) : ℝ :=
  (-1:ℝ)^a * cgD d ((d:ℤ)-2*a) d (-((d:ℤ)-2*b)) (2*l) (2*l)
theorem coeff_eq (d l a b : ℕ) (hl : l ≤ d) (hb : b ≤ d) :
    coeff d l a b = if b=a+l then highestRaiseScale d l * raiseAmplitude d l a else 0 := by
  unfold coeff
  split_ifs with h
  · subst b
    have hk := cgD_eq_racah d d (d-l) a (d-(a+l)) 0 (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have he : (d+d-2*(d-l):ℕ) = 2*l := by omega
    simp only [he,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,mul_zero,sub_zero] at hk
    rw [Nat.cast_add, show -((d:ℤ)-2*(a+l)) = (d:ℤ)-2*(d-(a+l):ℕ) by omega,hk,highest_racah _ _ _ hb,
      ← mul_assoc, ← pow_add, show a+a=2*a by omega, pow_mul,neg_one_sq,one_pow,one_mul]
  · rw [cgD,if_neg (by rintro ⟨he,_⟩; omega),mul_zero]
theorem highest_coeff_grid_norm {d l : ℕ} (hl : l ≤ d) :
    ∑ a ∈ range (d+1), ∑ b ∈ range (d+1), coeff d l a b ^2 = 1 := by
  have row (a : ℕ) : (∑ b ∈ range (d+1), coeff d l a b ^2) =
      if a ∈ range (d-l+1) then (highestRaiseScale d l * raiseAmplitude d l a)^2 else 0 := by
    calc
      _ = ∑ b ∈ range (d+1), if b=a+l then (highestRaiseScale d l * raiseAmplitude d l a)^2 else 0 := by
        apply sum_congr rfl
        intro b hb
        rw [coeff_eq _ _ _ _ hl (by have := mem_range.mp hb; omega)]
        split_ifs <;> simp_all
      _ = _ := by
        simp only [sum_ite_eq',mem_range]
        split_ifs <;> first | rfl | omega
  simp_rw [row]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (range_mono (by omega))]
  exact highest_coeff_norm d l hl
theorem highest_tensor_trace_norm_of_trace_pos (n : ℕ) (s : spins n) (l : ℕ) (hl : l ≤ twoS s)
    (htr : 0 < (Pi n s).trace.re) :
    trace ((Tsph n s l l)ᴴ * Tsph n s l l) = 1 := by
  let d := twoS s
  let I := range (d+1)
  have hd : (twoS s : ℝ) = 2*s := by linarith [twoS_half_spin s.property]
  let c (a b : ℕ) : ℂ := (coeff d l a b : ℂ)
  let X := ∑ a ∈ I, ∑ b ∈ I, c a b • Eop n s a b
  have hx : Tsph n s l l = (aS n s:ℂ) • X := rfl
  have hrow (a b : ℕ) (ha : a ∈ I) (hb : b ∈ I) :
      trace ((c a b • Eop n s a b)ᴴ * X) = c a b ^2 * (Phigh n s).trace
      := by
    have hc : star (c a b) = c a b := by simp [c]
    have entry (i j : ℕ) :
        trace ((c a b • Eop n s a b)ᴴ * (c i j • Eop n s i j)) =
        c i j * (c a b * trace ((Eop n s a b)ᴴ * Eop n s i j)) := by
      rw [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, trace_smul,hc] <;> rfl
    simp only [X, Finset.mul_sum, trace_sum, entry]
    have eqsum (i : ℕ) : (∑ j ∈ I, c i j * (c a b * trace ((Eop n s a b)ᴴ * Eop n s i j))) =
        if a=i then c a b^2 * (Phigh n s).trace else 0 := by
      calc
        _ = ∑ j ∈ I, if b=j ∧ a=i then c a b^2 * (Phigh n s).trace else 0 := by
          apply sum_congr rfl
          intro j hj
          rw [Eop_trace_gram n s (by have := mem_range.mp ha; omega) (by have := mem_range.mp hj; omega) hd]
          by_cases hi : a=i <;> by_cases hh : b=j <;> simp_all [pow_two,mul_assoc]
        _ = _ := by by_cases hi : a=i <;> simp [hi,hb]
    simp_rw [eqsum]
    simp [ha]
  have hnorm : trace (Xᴴ * X) = (Phigh n s).trace := by
    change trace ((∑ a ∈ I, ∑ b ∈ I, c a b • Eop n s a b)ᴴ * X) = _
    simp only [conjTranspose_sum, Finset.sum_mul,trace_sum]
    calc
      _ = ∑ a ∈ I, ∑ b ∈ I, c a b ^ 2 * (Phigh n s).trace := by
        apply sum_congr rfl
        intro a ha
        exact sum_congr rfl fun b hb => hrow a b ha hb
      _ = (↑(∑ a ∈ I, ∑ b ∈ I, coeff d l a b ^2) : ℂ) * (Phigh n s).trace := by
        push_cast; simp only [Finset.sum_mul, c]
      _ = _ := by rw [highest_coeff_grid_norm hl]; simp
  rw [hx,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,hnorm,
    trace_Phigh]
  let D : ℝ := (Pi n s).trace.re / (d+1)
  have hD : 0 < D := div_pos htr (by positivity)
  have ht : (Pi n s).trace / ((twoS s:ℂ)+1) = (D:ℂ) := by
    dsimp [D,d]
    push_cast
    congr 1
    have hP : (Pi n s).IsHermitian := by
      rw [spinProj_eq_cfc]; exact isSelfAdjoint_iff.mp (cfc_predicate _ _)
    exact (Complex.conj_eq_iff_re.mp (by
      change star (Pi n s).trace = (Pi n s).trace
      rw [← trace_conjTranspose, hP.eq])).symm
  rw [ht]
  have hreal : (Real.sqrt D)⁻¹ * ((Real.sqrt D)⁻¹ * D) = 1 := by
    have hroot := (Real.sqrt_pos.mpr hD).ne'
    field_simp [hroot] <;> nlinarith [Real.sq_sqrt hD.le]
  change star (↑((Real.sqrt D)⁻¹) : ℂ) * (↑((Real.sqrt D)⁻¹) * (D:ℂ)) = 1
  rw [Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast hreal
theorem highest_tensor_trace_norm (n : ℕ+) (s : spins n) (l : ℕ) (hl : l ≤ twoS s) :
    trace ((Tsph n s l l)ᴴ * Tsph n s l l) = 1 := by
  apply highest_tensor_trace_norm_of_trace_pos n s l hl
  obtain ⟨u, rfl⟩ := (spinLabelEquiv n).surjective s
  rw [spinLabelEquiv_apply]
  change 0 < (Pi n ((twiceSectorSpin n u : ℝ) / 2)).trace.re
  rw [Spin.trace_Pi_grid]
  exact_mod_cast spinSectorDimension_pos u (twiceSectorSpin n u)
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.ScalarSector
open Matrix MFHeisGibbs DaviesMFHeis
def permutationInvariant (n : ℕ) : Submodule ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    where
  carrier := {X | ∀ (σ : Equiv.Perm (Fin n)) x y, X (x ∘ σ) (y ∘ σ) = X x y}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy σ x y := congrArg₂ (· + ·) (hx σ x y) (hy σ x y)
  smul_mem' c _ hX σ x y := congrArg (c * ·) (hX σ x y)
theorem commSn_eq_permutationInvariant (n : ℕ) : commSn n = permutationInvariant n := by
  apply Submodule.ext
  intro X
  simp only [commSn, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ σ, permU σ * X - X * permU σ = 0) ↔
    ∀ (σ : Equiv.Perm (Fin n)) x y, X (x ∘ σ) (y ∘ σ) = X x y
  simp only [sub_eq_zero]
  constructor
  · intro h σ x y
    have he := congr_fun₂ (h σ) x (y ∘ σ)
    simpa [SpinSymmetry.permU_mul_left, SpinSymmetry.permU_mul_right, Function.comp_assoc] using he
  · intro h σ
    ext x y
    simpa [SpinSymmetry.permU_mul_left, SpinSymmetry.permU_mul_right, Function.comp_assoc] using
      h σ x (y ∘ σ.symm)
abbrev EntryProfile (n : ℕ) := {c : Bool × Bool → ℕ // ∑ p, c p = n}
instance (n : ℕ) : Finite (EntryProfile n) := by
  let f (c : EntryProfile n) (p : Bool × Bool) : Fin (n + 1) :=
    ⟨c.val p, Nat.lt_succ_of_le ((Finset.single_le_sum (fun q _ ↦ Nat.zero_le (c.val q))
      (Finset.mem_univ p)).trans_eq c.property)⟩
  exact Finite.of_injective f (fun c d h ↦ Subtype.ext (funext fun p ↦
    congrArg Fin.val (congrFun h p)))
private def chain_SpinOrbits_bitPairs {n : ℕ} (x y : Fin n → Bool) (i : Fin n) : Bool × Bool := (x i, y i)
def entryProfile {n : ℕ} (x y : Fin n → Bool) : EntryProfile n :=
  ⟨fun p ↦ Fintype.card {i // chain_SpinOrbits_bitPairs x y i = p}, by
    simpa using (Fintype.card_congr (Equiv.sigmaFiberEquiv (chain_SpinOrbits_bitPairs x y)))⟩
theorem entryProfile_eq_iff {n : ℕ} (x y z w : Fin n → Bool) :
    entryProfile x y = entryProfile z w ↔
      ∃ σ : Equiv.Perm (Fin n), x = z ∘ σ ∧ y = w ∘ σ := by
  classical
  constructor
  · intro h
    have he (p : Bool × Bool) : {i // chain_SpinOrbits_bitPairs x y i = p} ≃ {i // chain_SpinOrbits_bitPairs z w i = p} :=
      Fintype.equivOfCardEq (congrFun (congrArg Subtype.val h) p)
    exact ⟨Equiv.ofFiberEquiv he, funext (fun i ↦
      congrArg Prod.fst (Equiv.ofFiberEquiv_map he i).symm),
      funext (fun i ↦ congrArg Prod.snd (Equiv.ofFiberEquiv_map he i).symm)⟩
  · rintro ⟨σ, rfl, rfl⟩
    apply Subtype.ext
    funext p
    exact Fintype.card_congr (σ.subtypeEquiv (p := fun i ↦ chain_SpinOrbits_bitPairs (z ∘ σ) (w ∘ σ) i = p)
      (q := fun i ↦ chain_SpinOrbits_bitPairs z w i = p) (fun _ ↦ Iff.rfl))
theorem exists_entryProfile (n : ℕ) (c : EntryProfile n) :
    ∃ x y : Fin n → Bool, entryProfile x y = c := by
  classical
  let e : Fin n ≃ Σ p : Bool × Bool, Fin (c.val p) :=
    Fintype.equivOfCardEq (by simpa using c.property.symm)
  refine ⟨fun i ↦ (e i).1.1, fun i ↦ (e i).1.2, Subtype.ext (funext fun p ↦ ?_)⟩
  change Fintype.card {i : Fin n // (e i).1 = p} = c.val p
  have f : {i : Fin n // (e i).1 = p} ≃ Fin (c.val p) :=
    (e.subtypeEquiv (q := fun v ↦ v.1 = p) (fun _ ↦ Iff.rfl)).trans
      { toFun := fun v ↦ v.property ▸ v.val.2
        invFun := fun j ↦ ⟨⟨p, j⟩, rfl⟩
        left_inv := by rintro ⟨⟨p', j⟩, rfl⟩; rfl
        right_inv := fun _ ↦ rfl }
  simpa using Fintype.card_congr f
noncomputable def invariantProfileEquiv (n : ℕ) :
    (EntryProfile n → ℂ) ≃ₗ[ℂ] permutationInvariant n := by
  classical
  let F : (EntryProfile n → ℂ) →ₗ[ℂ] permutationInvariant n :=
    { toFun := fun f ↦ ⟨fun x y ↦ f (entryProfile x y), fun σ x y ↦
        congrArg f ((entryProfile_eq_iff _ _ _ _).mpr ⟨σ, rfl, rfl⟩)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply LinearEquiv.ofBijective F
  constructor
  · intro f g h
    funext c
    obtain ⟨x, y, rfl⟩ := exists_entryProfile n c
    exact congr_fun₂ (congrArg Subtype.val h) x y
  · intro X
    choose x y hxy using exists_entryProfile n
    refine ⟨fun c ↦ X.val (x c) (y c), Subtype.ext (Matrix.ext fun a b ↦ ?_)⟩
    obtain ⟨σ, h, h'⟩ := (entryProfile_eq_iff _ _ _ _).mp (hxy (entryProfile a b))
    change X.val (x (entryProfile a b)) (y (entryProfile a b)) = X.val a b
    rw [h, h']
    exact X.property σ a b
def profileWeight {n : ℕ} (c : EntryProfile n) : ℤ :=
  (c.val (false, true) : ℤ) - c.val (true, false)
private theorem chain_SpinOrbits_profile_sum {n : ℕ} (c : EntryProfile n) :
    c.val (false, false) + c.val (false, true) + c.val (true, false) + c.val (true, true) = n := by
  have h := c.property
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h
  omega
private def chain_SpinOrbits_profileOfFour (a b c d : ℕ) : Bool × Bool → ℕ
  | (false, false) => a
  | (false, true) => b
  | (true, false) => c
  | (true, true) => d
private def chain_SpinOrbits_weightProfileEquiv (n q : ℕ) :
    {c : EntryProfile n // profileWeight c = (q : ℤ)} ≃
      Σ r : Fin (n + 1), Fin (n + 1 - (q + 2 * (r : ℕ))) where
  toFun c := by
    let h := chain_SpinOrbits_profile_sum c.val
    have hw := c.property
    dsimp only [profileWeight] at hw
    refine ⟨⟨c.val.val (true, false), by omega⟩, ⟨c.val.val (false, false), ?_⟩⟩
    change c.val.val (false, false) < n + 1 - (q + 2 * c.val.val (true, false))
    omega
  invFun rd := by
    let r := rd.1.val
    let a := rd.2.val
    have ha : a < n + 1 - (q + 2 * r) := rd.2.isLt
    refine ⟨⟨chain_SpinOrbits_profileOfFour a (r + q) r (n - (a + 2 * r + q)), ?_⟩, ?_⟩
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, chain_SpinOrbits_profileOfFour]
      omega
    · simp [profileWeight, chain_SpinOrbits_profileOfFour]
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    have hw := c.property
    dsimp only [profileWeight] at hw
    have hs := chain_SpinOrbits_profile_sum c.val
    obtain ⟨i, j⟩ := p
    cases i <;> cases j <;> dsimp only [chain_SpinOrbits_profileOfFour] <;> omega
  right_inv rd := by cases rd; rfl
end DaviesPort.ScalarSector
end
section
namespace DaviesPort.TensorCoordinates
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798 HeisenbergPort
theorem commutant_eq (n : ℕ) : commSn n = permutationInvariant n := by
  rw [ScalarSector.commSn_eq_permutationInvariant]
  rfl
theorem casimir_eq (n : ℕ) : (-2 : ℂ) • Lsu2 n = observableCasimir n := by
  simp only [Lsu2, observableCasimir, Finset.smul_sum, smul_smul,
    Stot_eq_collectiveSpin, adL, spinAdjoint, pow_two]
  norm_num
  rfl
theorem rank_mem {n l : ℕ} (X : Op n) : X ∈ Asec n l ↔
    X ∈ permutationInvariant n ∧ X ∈ rotationalRankSpace n l := by
  change (X ∈ commSn n ∧
    (((-2 : ℂ) • Lsu2 n - ((l * (l + 1) : ℕ) : ℂ) • (LinearMap.id : Module.End ℂ (Op n)) : Module.End ℂ (Op n)) X = 0)) ↔ _
  rw [commutant_eq, casimir_eq, LinearMap.sub_apply, sub_eq_zero]
  simp [rotationalRankSpace, Module.End.mem_eigenspace_iff]
theorem sector_eq (n l : ℕ) (q : ℤ) : Asec2 n l q = physicalTensorSector n l q := by
  ext X
  change (X ∈ Asec n l ∧ ((adL (Stot n 2) - (q : ℂ) • (LinearMap.id : Module.End ℂ (Op n)) : Module.End ℂ (Op n)) X = 0)) ↔ _
  rw [rank_mem, LinearMap.sub_apply, sub_eq_zero]
  constructor
  · rintro ⟨⟨hp, hc⟩, hz⟩
    let v : permutationInvariant n := ⟨X, hp⟩
    refine ⟨v, (mem_invariantTensorSector_iff v).2 ⟨Module.End.mem_eigenspace_iff.mp hc, ?_⟩, rfl⟩
    simpa [v, adL, adjointAxis, spinAdjoint, Stot_eq_collectiveSpin] using hz
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hc, hz⟩ := (mem_invariantTensorSector_iff v).1 hv
    refine ⟨⟨v.property, Module.End.mem_eigenspace_iff.mpr hc⟩, ?_⟩
    simpa [adL, adjointAxis, spinAdjoint, Stot_eq_collectiveSpin] using hz
end DaviesPort.TensorCoordinates
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798 HeisenbergPort
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
end DaviesPort.ExplicitTensors
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798 HeisenbergPort Sl2StarRep
open scoped Papers.arxiv_2607_21798.ObservableHilbert
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis
theorem tensor_norm (n : ℕ+) (s : ℝ) (l : ℕ) (q : ℤ) (hs : ValidLabel n s l q) :
    trace ((Tsph n s l q)ᴴ*Tsph n s l q) = 1 := by
  let t : spins n := ⟨s,hs.1⟩
  have hl : l ≤ twoS s := Nat.le_floor hs.2.1
  exact tensor_trace_of_highest n t l hl (fun r hr hr' ↦ tensor_rank n s l r
    ⟨hs.1,hs.2.1,abs_le.mpr ⟨hr,hr'⟩⟩) (highest_tensor_trace_norm n t l hl) q
    (abs_le.mp hs.2.2).1 (abs_le.mp hs.2.2).2
open Classical in
theorem tensor_gram (n : ℕ+) (s t : ℝ) (l k : ℕ) (q r : ℤ)
    (hs : ValidLabel n s l q) (ht : ValidLabel n t k r) :
    trace ((Tsph n s l q)ᴴ*Tsph n t k r) = if (s,l,q)=(t,k,r) then 1 else 0 := by
  split_ifs with h
  · rcases Prod.mk.inj h with ⟨rfl,h'⟩
    rcases Prod.mk.inj h' with ⟨rfl,rfl⟩
    exact tensor_norm n s l q hs
  · exact tensor_trace_orthogonal_of_rank n ⟨s,hs.1⟩ ⟨t,ht.1⟩ l k q r h
      (tensor_rank n s l q hs) (tensor_rank n t k r ht)
end DaviesPort.ExplicitTensors
end
section
namespace DaviesMissionPort.Infinitesimal
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
private theorem deriv_mul {d : Type} [Fintype d] [DecidableEq d] (S X Y : Matrix d d ℂ) :
    adL S (X*Y) = adL S X * Y + X * adL S Y := by
  change S * (X * Y) - (X * Y) * S = (S * X - X * S) * Y + X * (S * Y - Y * S)
  noncomm_ring
private theorem deriv_star {d : Type} [Fintype d] [DecidableEq d] {S : Matrix d d ℂ}
    (hS : S.IsHermitian) (X : Matrix d d ℂ) : adL S Xᴴ = -(adL S X)ᴴ := by
  change S * Xᴴ - Xᴴ * S = -(S * X - X * S)ᴴ
  simp only [conjTranspose_sub,conjTranspose_mul,hS.eq,neg_sub]
private theorem triple {d : Type} [Fintype d] [DecidableEq d] {S : Matrix d d ℂ}
    (hS : S.IsHermitian) (A B C X : Matrix d d ℂ)
    (hA : adL S A = 0) (hB : adL S B = Complex.I • C) (hC : adL S C = (-Complex.I) • B) :
    adL S (Aᴴ*X*A + Bᴴ*X*B + Cᴴ*X*C) =
      Aᴴ*adL S X*A + Bᴴ*adL S X*B + Cᴴ*adL S X*C := by
  have ha : adL S Aᴴ = 0 := by rw [deriv_star hS,hA]; simp
  have hb : adL S Bᴴ = Complex.I • Cᴴ := by rw [deriv_star hS,hB,conjTranspose_smul]; simp
  have hc : adL S Cᴴ = (-Complex.I) • Bᴴ := by rw [deriv_star hS,hC,conjTranspose_smul]; simp
  simp only [map_add, deriv_mul, ha,hb,hc,hA,hB,hC, zero_mul,mul_zero,zero_add,add_zero,
    Matrix.smul_mul, Matrix.mul_smul, add_mul, neg_smul, neg_mul, mul_neg]
  abel
private theorem local_axis (i : Fin n) (a b c : Fin 3) (z : ℂ)
    (h : pauli a * pauli b - pauli b * pauli a = (2 * z) • pauli c) :
    adL (Stot n a) (spinAt i b) = z • spinAt i c := by
  have hsame : pauliAt i a * pauliAt i b - pauliAt i b * pauliAt i a =
      (2 * z) • pauliAt i c := by
    change siteOp i _ * siteOp i _ - siteOp i _ * siteOp i _ = _
    rw [DaviesPort.siteOp_mul, DaviesPort.siteOp_mul]
    ext x y
    have hxy := congrFun (congrFun h (x i)) (y i)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hxy
    simp only [siteOp, pauliAt, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp_all
  have hsum : ∑ j, (pauliAt j a * pauliAt i b - pauliAt i b * pauliAt j a) =
      (2 * z) • pauliAt i c := by
    rw [Finset.sum_eq_single i]
    · exact hsame
    · intro j _ hji
      exact sub_eq_zero.mpr (DaviesPort.siteOp_commute hji _ _).eq
    · simp
  change Stot n a * spinAt i b - spinAt i b * Stot n a = _
  simp only [spinAt_eq_half, Stot, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← smul_sub, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, hsum, smul_smul]
  congr 1
  ring
private theorem filter_deriv {d : Type} [Fintype d] [DecidableEq d] {H S : Matrix d d ℂ}
    (hH : H.IsHermitian) (hc : Commute H S) (J : Matrix d d ℂ) (ω : ℝ) :
    adL S (bohrComp hH J ω) = bohrComp hH (adL S J) ω := by
  have hp (r : ℝ) : adL S (specProj hH r) = 0 := by
    change S * specProj hH r - specProj hH r * S = 0
    rw [sub_eq_zero, HeisenbergPort.specProj_cfc]
    exact (hc.cfc_real _).symm.eq
  unfold bohrComp
  simp only [map_sum]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  split_ifs <;> simp only [map_zero,deriv_mul,hp,zero_mul,mul_zero,zero_add,add_zero]
private theorem filter_smul {d : Type} [Fintype d] [DecidableEq d] {H : Matrix d d ℂ}
    (hH : H.IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) (z : ℂ) :
    bohrComp hH (z • J) ω = z • bohrComp hH J ω := by
  simp only [bohrComp, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  split_ifs <;> simp
private theorem gain_axis (i : Fin n) (a : Fin 3) (ω : ℝ) (X : Op n) :
    let B := fun j ↦ bohrComp (Hn_isHermitian n) (spinAt i j) ω
    adL (Stot n a) (∑ j, (B j)ᴴ * X * B j) = ∑ j, (B j)ᴴ * adL (Stot n a) X * B j := by
  intro B
  let b := a+1
  let c := a+2
  have hrot (q r : Fin 3) (z : ℂ) (h : pauli a * pauli q - pauli q * pauli a = (2*z) • pauli r) :
      adL (Stot n a) (B q) = z • B r := by
    have hh : Commute (Hn n) (Stot n a) := (DaviesPort.casimir_commutes n a).smul_left _
    calc
      _ = bohrComp (Hn_isHermitian n) (adL (Stot n a) (spinAt i q)) ω :=
        filter_deriv (Hn_isHermitian n) hh _ _
      _ = bohrComp (Hn_isHermitian n) (z • spinAt i r) ω := by rw [local_axis i a q r z h]
      _ = _ := filter_smul (Hn_isHermitian n) _ _ _
  have hA : adL (Stot n a) (B a) = 0 := by simpa using hrot a a 0 (by simp)
  have hB : adL (Stot n a) (B b) = Complex.I • B c := by
    apply hrot
    dsimp [b,c]
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    have h12 : (1 : Fin 3) + 2 = 0 := by decide
    have h21 : (2 : Fin 3) + 1 = 0 := by decide
    have h22 : (2 : Fin 3) + 2 = 1 := by decide
    fin_cases a <;> change (pauli _ * pauli _ - _ = (2 * _) • pauli _)
    all_goals
      simp only [zero_add,h11,h12,h21,h22,Fin.reduceFinMk]
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool,
        Complex.I_mul_I, mul_assoc] <;> ring
  have hC : adL (Stot n a) (B c) = (-Complex.I) • B b := by
    apply hrot
    dsimp [b,c]
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    have h12 : (1 : Fin 3) + 2 = 0 := by decide
    have h21 : (2 : Fin 3) + 1 = 0 := by decide
    have h22 : (2 : Fin 3) + 2 = 1 := by decide
    fin_cases a <;> change (pauli _ * pauli _ - _ = (2 * _) • pauli _)
    all_goals
      simp only [zero_add,h11,h12,h21,h22,Fin.reduceFinMk]
      ext x y
      cases x <;> cases y <;> norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool,
        Complex.I_mul_I, mul_assoc] <;> ring
  have h := triple (Stot_isHermitian n a) (B a) (B b) (B c) X hA hB hC
  have hs (Y : Op n) : ∑ j, (B j)ᴴ * Y * B j = (B a)ᴴ*Y*B a + (B b)ᴴ*Y*B b + (B c)ᴴ*Y*B c := by
    let f := fun j ↦ (B j)ᴴ * Y * B j
    change ∑ j, f j = _
    rw [← Equiv.sum_comp (Equiv.addLeft a) f, Fin.sum_univ_three]
    change f (a + 0) + f (a + 1) + f (a + 2) = f a + f b + f c
    rw [add_zero]
  simpa only [hs] using h
private theorem dissipators_eq {d J : Type} [Fintype d] [DecidableEq d] [Fintype J] (A : J → Matrix d d ℂ) (X : Matrix d d ℂ) :
    (∑ j, dissipator (A j)) X = jumpTwirl A X -
      (1 / 2 : ℂ) • (jumpTwirl A 1 * X + X * jumpTwirl A 1) := by
  simp only [LinearMap.sum_apply, dissipator, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.add_apply,
    jumpTwirl, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_one, mul_assoc]
theorem Lloc_adL (n : ℕ) (β : ℝ) (a : Fin 3) (X : Op n) :
    adL (Stot n a) (Lloc β n X) = Lloc β n (adL (Stot n a) X) := by
  let S := Stot n a
  let B (ω : ℝ) (k : Fin n × Fin 3) := bohrComp (Hn_isHermitian n) (spinAt k.1 k.2) ω
  have hg (ω : ℝ) (Y : Op n) : adL S (jumpTwirl (B ω) Y) = jumpTwirl (B ω) (adL S Y) := by
    simp only [jumpTwirl, Fintype.sum_prod_type, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simpa only [map_sum] using gain_axis i a ω Y
  have hl (ω : ℝ) : adL S (jumpTwirl (B ω) 1) = 0 := by
    rw [hg, show adL S 1 = 0 by change S * 1 - 1 * S = 0; simp]
    simp [jumpTwirl]
  have freq (ω : ℝ) : adL S ((∑ j, dissipator (B ω j)) X) = (∑ j, dissipator (B ω j)) (adL S X) := by
    rw [dissipators_eq, dissipators_eq, map_sub, map_smul, map_add, deriv_mul, deriv_mul, hg, hl]
    simp
  unfold Lloc daviesGen
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [LinearMap.smul_apply, map_smul]
  congr 1
  exact freq ω
end DaviesMissionPort.Infinitesimal
end
section
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798 HeisenbergPort
noncomputable def gridTensor (n : ℕ+) (l : ℕ) (u : SpinLevel n) (q : ℤ) : Op n :=
  if l ≤ twiceSectorSpin n u then Tsph n (gridSpin n u) l q else 0
theorem twoS_grid (n : ℕ+) (u : SpinLevel n) : twoS (gridSpin n u) = twiceSectorSpin n u := by
  unfold twoS gridSpin
  rw [show 2*((twiceSectorSpin n u:ℝ)/2) = (twiceSectorSpin n u:ℝ) by ring,Nat.floor_natCast]
theorem gridTensor_lower (n : ℕ+) (l : ℕ) (u : SpinLevel n) (q : ℤ)
    (hr : -(l:ℤ) ≤ q) (hr' : q ≤ l) :
    adL (Sminus n) (gridTensor n l u q) = (-magneticStep l q : ℂ) • gridTensor n l u (q-1) := by
  by_cases h : l ≤ twiceSectorSpin n u
  · simp only [gridTensor,if_pos h]
    exact tensor_lower n (spinLabelEquiv n u) l q (by simpa only [spinLabelEquiv_apply,twoS_grid] using h) hr hr'
  · simp [gridTensor,h]
private theorem native_twirl (n : ℕ) : pauliTwirl n = spinTwirl n := by
  ext1 X
  simp only [pauliTwirl,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply,spinTwirl_apply,spinAt_eq_siteSpin,(siteSpin_isHermitian _ _).eq,mul_assoc]
private theorem native_spin_adj (n : ℕ) (a : Fin 3) : DaviesMissionPort.adjointAxis n a =
    Papers.arxiv_2607_21798.adjointAxis n a := by
  rw [DaviesMissionPort.adjointAxis,Stot_eq_collectiveSpin]
  rfl
private theorem twirl_lower_commute (n : ℕ+) (X : Op n) :
    pauliTwirl n (adL (Sminus n) X) = adL (Sminus n) (pauliTwirl n X) := by
  rw [← lower_ad_eq,native_twirl]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,native_spin_adj,spinTwirl_adjointAxis]
private theorem davies_lower_commute (n : ℕ) (β : ℝ) (X : Op n) :
    (-Lloc β n) (adL (Sminus n) X) = adL (Sminus n) ((-Lloc β n) X) := by
  rw [← lower_ad_eq]
  simp only [LinearMap.neg_apply,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
    DaviesMissionPort.adjointAxis,DaviesMissionPort.Infinitesimal.Lloc_adL,map_neg,smul_neg]
  abel
theorem grid_expansions (n : ℕ+) (β : ℝ) (l : ℕ) (u : SpinLevel n)
    (hu : l ≤ twiceSectorSpin n u)
    (highest : ∀ t, l ≤ twiceSectorSpin n t → Tsph n (gridSpin n t) l l = highestHSVector n l t)
    (q : ℤ) (hmin : -(l:ℤ) ≤ q) (hmax : q ≤ l) :
    -(Lloc β n (gridTensor n l u q)) =
      ∑ t, (hsDaviesCoefficient n β l u t : ℂ) • gridTensor n l t q ∧
    pauliTwirl n (gridTensor n l u q) =
      ∑ t, (towerTwirlCoefficient n l u t : ℂ) • gridTensor n l t q := by
  have he (t : SpinLevel n) : gridTensor n l t l = highestHSVector n l t := by
    by_cases h : l ≤ twiceSectorSpin n t
    · simpa [gridTensor,h] using highest t h
    · simp [gridTensor,h,highestHSVector_invalid n (lt_of_not_ge h)]
  have H (F : Module.End ℂ (Op n)) (C : SpinLevel n → ℂ)
      (hF : ∀ x, F (adL (Sminus n) x) = adL (Sminus n) (F x))
      (hT : F (highestHSVector n l u) = ∑ t, C t • highestHSVector n l t) :
      F (gridTensor n l u q) = ∑ t, C t • gridTensor n l t q :=
    expand_of_highest l Finset.univ u (gridTensor n l) C _ F hF
      (fun r hr hr' i _ ↦ gridTensor_lower n l i r hr.le hr')
      (by simpa only [he] using hT) q hmin hmax
  refine ⟨H (-Lloc β n) _ (davies_lower_commute n β) ?_,H (pauliTwirl n) _ (twirl_lower_commute n) ?_⟩
  · simpa only [LinearMap.neg_apply,Lloc_eq_workingDavies] using highestHS_davies n β l u hu
  · simpa only [native_twirl] using highestHS_twirl n l u hu
end DaviesPort.ExplicitTensors
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
theorem grid_valid (n : ℕ+) (u : SpinLevel n) (l : ℕ) (q : ℤ)
    (hl : l ≤ twiceSectorSpin n u) (hq : |q| ≤ l) : ValidLabel n (gridSpin n u) l q := by
  refine ⟨(spinLabelEquiv n u).property,?_,hq⟩
  have h : (l:ℝ) ≤ twiceSectorSpin n u := by exact_mod_cast hl
  unfold gridSpin
  linarith
theorem grid_hs_gram (n : ℕ+) (l : ℕ) (t i : SpinLevel n) (ht : l ≤ twiceSectorSpin n t) :
    trace ((gridTensor n l t 0)ᴴ*gridTensor n l i 0) = if i=t then 1 else 0 := by
  by_cases hi : l ≤ twiceSectorSpin n i
  · rw [gridTensor,gridTensor,if_pos ht,if_pos hi,
      tensor_gram n _ _ _ _ _ _ (grid_valid n t l 0 ht (by simp)) (grid_valid n i l 0 hi (by simp))]
    have h : gridSpin n t = gridSpin n i ↔ i=t := by
      constructor
      · intro he
        exact ((spinLabelEquiv n).injective (Subtype.ext he)).symm
      · rintro rfl; rfl
    simp [h]
  · have hne : i≠t := by rintro rfl;exact hi ht
    simp [gridTensor,hi,hne]
theorem coefficient_formulas (n : ℕ+) (β : ℝ) (l : ℕ) (u t : SpinLevel n)
    (hu : l ≤ twiceSectorSpin n u) (ht : l ≤ twiceSectorSpin n t)
    (highest : ∀ v, l ≤ twiceSectorSpin n v → Tsph n (gridSpin n v) l l = highestHSVector n l v) :
    dcoef β n l (gridSpin n u) (gridSpin n t) = (hsDaviesCoefficient n β l u t : ℂ) ∧
    dtcoef n l (gridSpin n u) (gridSpin n t) = (towerTwirlCoefficient n l u t : ℂ) := by
  obtain ⟨hd,hp⟩ := grid_expansions n β l u hu highest 0 (by omega) (by omega)
  have gram := fun i (_ : i ∈ (Finset.univ : Finset (SpinLevel n))) ↦ grid_hs_gram n l t i ht
  have h₁ := trace_coeff_of_expansion n Finset.univ (fun i ↦ gridTensor n l i 0)
    (fun i ↦ (hsDaviesCoefficient n β l u i : ℂ)) _ t hd gram
  have h₂ := trace_coeff_of_expansion n Finset.univ (fun i ↦ gridTensor n l i 0)
    (fun i ↦ (towerTwirlCoefficient n l u i : ℂ)) _ t hp gram
  simpa only [dcoef,dtcoef,gridTensor,if_pos hu,if_pos ht,Finset.mem_univ,if_true] using And.intro h₁ h₂
end DaviesPort.ExplicitTensors
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
end DaviesPort.ExplicitTensors
namespace DaviesPort.ExplicitTensors
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
private theorem valid_grid_rank (n : ℕ+) (l : ℕ) (u : SpinLevel n)
    (h : (l:ℝ) ≤ 2*gridSpin n u) : l ≤ twiceSectorSpin n u := by
  have he : (l:ℝ) ≤ twiceSectorSpin n u := by unfold gridSpin at h;linarith
  exact_mod_cast he
theorem public_signs (n : ℕ+) (β : ℝ)
    (highest : ∀ l v, l ≤ twiceSectorSpin n v → Tsph n (gridSpin n v) l l = highestHSVector n l v) :
    (∀ l : ℕ, ∀ s ∈ spins n, ∀ t ∈ spins n, (l:ℝ) ≤ 2*s → (l:ℝ) ≤ 2*t →
      (dcoef β n l s t).im = 0 ∧ (t ≠ s → (dcoef β n l s t).re ≤ 0)) ∧
    (∀ l : ℕ, ∀ s ∈ spins n, ∀ t ∈ spins n, ((l+1:ℕ):ℝ) ≤ 2*s → ((l+1:ℕ):ℝ) ≤ 2*t →
      (dcoef β n l s t).re ≤ (dcoef β n (l+1) s t).re) := by
  constructor
  · intro l s hs t ht hls hlt
    obtain ⟨u,hu⟩ := (spinLabelEquiv n).surjective ⟨s,hs⟩
    obtain ⟨v,hv⟩ := (spinLabelEquiv n).surjective ⟨t,ht⟩
    have eu : gridSpin n u=s := congrArg Subtype.val hu
    have ev : gridSpin n v=t := congrArg Subtype.val hv
    subst s
    subst t
    rw [(coefficient_formulas n β l u v (valid_grid_rank n l u hls) (valid_grid_rank n l v hlt) (highest l)).1]
    exact ⟨Complex.ofReal_im _,fun hne ↦ hsDaviesCoefficient_offdiag n β l (fun he ↦ hne (he ▸ rfl))⟩
  · intro l s hs t ht hls hlt
    obtain ⟨u,hu⟩ := (spinLabelEquiv n).surjective ⟨s,hs⟩
    obtain ⟨v,hv⟩ := (spinLabelEquiv n).surjective ⟨t,ht⟩
    have eu : gridSpin n u=s := congrArg Subtype.val hu
    have ev : gridSpin n v=t := congrArg Subtype.val hv
    subst s
    subst t
    have hl := valid_grid_rank n (l+1) u hls
    have hk := valid_grid_rank n (l+1) v hlt
    rw [(coefficient_formulas n β l u v (by omega) (by omega) (highest l)).1,
      (coefficient_formulas n β (l+1) u v hl hk (highest (l+1))).1]
    exact hsDaviesCoefficient_mono n β (by omega) u v hl hk
end DaviesPort.ExplicitTensors
end
section
namespace DaviesPort.ExplicitTensors
open Matrix Finset MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped ComplexOrder
private theorem lowering_power_column (n : ℕ) (s : spins n) (l a : ℕ) (hb : a+l ≤ twoS s) :
    Sminus n ^ l * magneticColumn n s a =
      ((nuK s (a+l) / nuK s a : ℝ) : ℂ) • magneticColumn n s (a+l) := by
  dsimp only [magneticColumn]
  rw [Matrix.mul_smul, ← mul_assoc, ← pow_add, Nat.add_comm l a, smul_smul]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (nuK_pos hb).ne',
    Complex.ofReal_ne_zero.mpr (nuK_pos (show a ≤ twoS s by omega)).ne']
theorem highest_overlap_nonnegative (n : ℕ) (s : spins n) (l : ℕ) (hl : l ≤ twoS s) :
    0 ≤ trace (Sminus n ^ l * Tsph n s l l) := by
  let I := range (twoS s+1)
  change 0 ≤ trace (Sminus n ^ l * ((aS n s : ℂ) •
    ∑ a ∈ I, ∑ b ∈ I, (coeff (twoS s) l a b : ℂ) • Eop n s a b))
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, Finset.mul_sum, trace_sum]
  refine sum_nonneg fun a ha ↦ sum_nonneg fun b hb ↦ ?_
  apply mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hbd : b ≤ twoS s := by have := mem_range.mp hb; omega
  rw [coeff_eq _ _ _ _ hl hbd]
  split_ifs with h
  · subst b
    apply mul_nonneg (Complex.zero_le_real.mpr (mul_nonneg (highestRaiseScale_pos _ _).le (Real.sqrt_nonneg _)))
    rw [Eop_eq_columns, ← mul_assoc, lowering_power_column _ _ _ _ hbd,
      Matrix.smul_mul, trace_smul, smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg
  · simp
private theorem unit_matrices_eq {m : Type} [Fintype m] {X Y : Matrix m m ℂ}
    (hx : trace (Xᴴ*X) = 1) (hy : trace (Yᴴ*Y) = 1) (hp : 0 ≤ trace (Yᴴ*X))
    (hline : ∃ c : ℂ, X = c • Y) : X = Y := by
  obtain ⟨c,rfl⟩ := hline
  simp only [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul,hy,mul_one] at hx hp
  have hc := Complex.nonneg_iff.mp hp
  have he : c = (c.re : ℂ) := Complex.ext rfl hc.2.symm
  rw [he] at hx ⊢
  simp only [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_one,
    Complex.ofReal_inj] at hx
  have hr : c.re = 1 := by nlinarith [hc.1]
  simp [hr]
theorem highest_tensor_eq_of_sector (n : ℕ+) (l : ℕ) (u : SpinLevel n)
    (hl : l ≤ twiceSectorSpin n u)
    (hmem : Tsph n (gridSpin n u) l l ∈ Asec2 n l l) :
    Tsph n (gridSpin n u) l l = highestHSVector n l u := by
  let s : spins n := ⟨gridSpin n u, (spinLabelEquiv n u).property⟩
  let X := Tsph n s l l
  let P := spinLevelProjector n u
  let R := raisingSpin n
  let N := (Real.sqrt (highestTowerNormSq n u l))⁻¹
  have hp : P * X = X := by
    dsimp only [P,X]
    rw [← Projected.projector_eq]
    exact projector_tensor n s l l
  have hs : twoS s = twiceSectorSpin n u := by
    have h := twoS_half_spin s.property
    change (twoS s : ℝ)/2 = (twiceSectorSpin n u : ℝ)/2 at h
    exact_mod_cast (show (twoS s : ℝ) = (twiceSectorSpin n u : ℝ) by linarith)
  have hl' : l ≤ twoS s := hs.symm ▸ hl
  apply unit_matrices_eq (highest_tensor_trace_norm n s l hl') (highestHSVector_trace_self n l u hl)
  · have hP : Pᴴ = P := (spinProjector_isStarProjection n _).isSelfAdjoint
    have hR : Rᴴ = Sminus n := by
      have h : Splus n = R := by simp only [Splus, R, raisingSpin, HeisenbergPort.Stot_eq_collectiveSpin]
      rw [← h, ← raised_adjoint, conjTranspose_conjTranspose]
    change 0 ≤ trace (((N : ℂ) • (P * R ^ l))ᴴ * X)
    simp only [conjTranspose_smul, conjTranspose_mul, conjTranspose_pow, hP,hR,
      Matrix.smul_mul, mul_assoc, hp, trace_smul, smul_eq_mul, Complex.star_def,Complex.conj_ofReal]
    exact mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (highest_overlap_nonnegative n s l hl')
  · rw [TensorCoordinates.sector_eq] at hmem
    obtain ⟨c,hc⟩ := highestTensor_block_scalar n l ⟨u,hl⟩ hmem
    change P * X = c • (P * R ^ l) at hc
    rw [hp] at hc
    have hn : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (inv_pos.mpr (Real.sqrt_pos.mpr (highestTowerNormSq_pos n u hl))).ne'
    refine ⟨c / N, ?_⟩
    change X = (c / (N : ℂ)) • (N : ℂ) • (P * R ^ l)
    rw [smul_smul, div_mul_cancel₀ _ hn, hc]
theorem highest_tensor_eq (n : ℕ+) (l : ℕ) (u : SpinLevel n) (hl : l ≤ twiceSectorSpin n u) :
    Tsph n (gridSpin n u) l l = highestHSVector n l u := by
  apply highest_tensor_eq_of_sector n l u hl
  have hs : ValidLabel n (gridSpin n u) l l := by
    refine ⟨(spinLabelEquiv n u).property, ?_, by simp⟩
    have hr : (l : ℝ) ≤ (twiceSectorSpin n u : ℝ) := by exact_mod_cast hl
    unfold gridSpin
    linarith
  exact ⟨⟨permutation_commutes_tensor _ _ _ _, sub_eq_zero.mpr (tensor_rank _ _ _ _ hs)⟩,
    sub_eq_zero.mpr (tensor_weight _ _ _ _)⟩
end DaviesPort.ExplicitTensors
end
section
open Matrix MFHeisGibbs DaviesMFHeis Set
theorem solution (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) :
    (∀ ℓ : ℕ, ∀ s ∈ spins n, ∀ s' ∈ spins n, (ℓ : ℝ) ≤ 2 * s → (ℓ : ℝ) ≤ 2 * s' →
      (dcoef β n ℓ s s').im = 0 ∧ (s' ≠ s → (dcoef β n ℓ s s').re ≤ 0)) ∧
    (∀ ℓ : ℕ, ∀ s ∈ spins n, ∀ s' ∈ spins n, ((ℓ + 1 : ℕ) : ℝ) ≤ 2 * s →
      ((ℓ + 1 : ℕ) : ℝ) ≤ 2 * s' → (dcoef β n ℓ s s').re ≤ (dcoef β n (ℓ + 1) s s').re) := by
  let m : ℕ+ := ⟨n,hn⟩
  exact DaviesPort.ExplicitTensors.public_signs m β (DaviesPort.ExplicitTensors.highest_tensor_eq m)
end
