-- Prove2me | solution 1 for APSCounting893.Main.selected_basis_crt_dyadic_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:32:04.487134+00:00
-- url     : https://prove2.me/submissions/d2d8fcdb-ea13-4e51-8823-58d1af4e3ccb

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main

lemma fractional_part_bounded_approximation (r : ℤ) (x u delta : ℚ)
    (hx : 0 ≤ x) (hdelta : 0 ≤ delta) (hupper : x+delta<1)
    (hlo : (r : ℚ)+x-delta ≤ u) (hhi : u ≤ (r : ℚ)+x) :
    x ≤ Int.fract (u+delta) ∧ Int.fract (u+delta) ≤ x+delta := by
  have hf : Int.floor (u+delta)=r := by
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num only [Int.cast_add,Int.cast_one] <;> linarith
  rw [Int.fract,hf]
  constructor <;> linarith

lemma fractional_part_margin_comparison (r s : ℤ) (x y u v delta : ℚ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hdelta : 0 ≤ delta)
    (hxu : x+delta<1) (hyu : y+delta<1)
    (hulo : (r : ℚ)+x-delta ≤ u) (huhi : u ≤ (r : ℚ)+x)
    (hvlo : (s : ℚ)+y-delta ≤ v) (hvhi : v ≤ (s : ℚ)+y)
    (hsep : x<y → x+2*delta<y) :
    Int.fract (u+delta)+delta<Int.fract (v+delta) ↔ x<y := by
  obtain ⟨hux,hxu'⟩ := fractional_part_bounded_approximation r x u delta hx hdelta hxu hulo huhi
  obtain ⟨hvy,hyv⟩ := fractional_part_bounded_approximation s y v delta hy hdelta hyu hvlo hvhi
  constructor
  · intro h;linarith
  · intro h
    have hs := hsep h
    linarith

lemma rational_grid_fractional_comparison (M X Y : ℕ) (hM : 0 < M)
    (hX : X < M) (hY : Y < M) (r s : ℤ) (u v delta : ℚ)
    (hd0 : 0 ≤ delta) (hd : 2*(M : ℚ)*delta<1)
    (hulo : (r : ℚ)+(X : ℚ)/M-delta ≤ u) (huhi : u ≤ (r : ℚ)+(X : ℚ)/M)
    (hvlo : (s : ℚ)+(Y : ℚ)/M-delta ≤ v) (hvhi : v ≤ (s : ℚ)+(Y : ℚ)/M) :
    Int.fract (u+delta)+delta<Int.fract (v+delta) ↔ X<Y := by
  have hMq : (0 : ℚ)<M := by exact_mod_cast hM
  have hXq : (X : ℚ)+1≤M := by exact_mod_cast hX
  have hYq : (Y : ℚ)+1≤M := by exact_mod_cast hY
  have hx : (X : ℚ)/M+delta<1 := by
    have hh : (X : ℚ)+delta*M<(1 : ℚ)*M := by nlinarith
    have hh' : ((X : ℚ)+delta*M)/M<1 := (div_lt_iff₀ hMq).mpr hh
    simpa only [add_div,mul_div_cancel_right₀ delta hMq.ne'] using hh'
  have hy : (Y : ℚ)/M+delta<1 := by
    have hh : (Y : ℚ)+delta*M<(1 : ℚ)*M := by nlinarith
    have hh' : ((Y : ℚ)+delta*M)/M<1 := (div_lt_iff₀ hMq).mpr hh
    simpa only [add_div,mul_div_cancel_right₀ delta hMq.ne'] using hh'
  have he := fractional_part_margin_comparison r s ((X : ℚ)/M) ((Y : ℚ)/M) u v delta
    (by positivity) (by positivity) hd0 hx hy hulo huhi hvlo hvhi (by
      intro h
      have hXY : X<Y := by exact_mod_cast (div_lt_div_iff_of_pos_right hMq).mp h
      have hXYq : (X : ℚ)+1≤Y := by exact_mod_cast hXY
      have hh : (X : ℚ)+(2*delta)*M<Y := by nlinarith
      have ht := (div_lt_div_iff_of_pos_right hMq).mpr hh
      simpa only [add_div,mul_div_cancel_right₀ (2*delta) hMq.ne'] using ht)
  rw [he]
  constructor
  · intro h;exact_mod_cast (div_lt_div_iff_of_pos_right hMq).mp h
  · intro h;apply (div_lt_div_iff_of_pos_right hMq).mpr;exact_mod_cast h

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma crt_fractional_sum_identity {ι : Type} [Fintype ι]
    (M X : ℕ) (hM : 0 < M) (p C a h : ι → ℕ)
    (hp : ∀ i,0 < p i) (hC : ∀ i,p i*C i=M)
    (hres : (∑ i,a i*h i*C i)%M=X) :
    ∃ r : ℕ,(∑ i,((a i*h i : ℕ) : ℚ)/(p i : ℚ))=(r : ℚ)+(X : ℚ)/M := by
  let S := ∑ i,a i*h i*C i
  have he : (∑ i,((a i*h i : ℕ) : ℚ)/(p i : ℚ))=(S : ℚ)/M := by
    rw [show (S : ℚ)=∑ i,((a i*h i*C i : ℕ) : ℚ) by simp [S],Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hpi : (p i : ℚ)≠0 := by exact_mod_cast (hp i).ne'
    have hMi : (M : ℚ)≠0 := by exact_mod_cast hM.ne'
    have hCi : (p i : ℚ)*(C i : ℚ)=M := by exact_mod_cast hC i
    simp only [Nat.cast_mul]
    field_simp
    rw [←hCi]
    ring
  refine ⟨S/M,?_⟩
  rw [he]
  have hSM : S%M=X := hres
  have hx := Nat.mod_add_div S M
  rw [hSM] at hx
  have hxq : (S : ℚ)=(X : ℚ)+(M : ℚ)*(S/M : ℕ) := by exact_mod_cast hx.symm
  rw [hxq]
  have hMn : (M : ℚ)≠0 := by exact_mod_cast hM.ne'
  field_simp
  <;> ring

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma rational_binary_truncation_bounds (b p H : ℕ) (hp : 0 < p) :
    0 ≤ (b : ℚ)/p-((b*2^H/p : ℕ) : ℚ)/(2^H : ℕ) ∧
      (b : ℚ)/p-((b*2^H/p : ℕ) : ℚ)/(2^H : ℕ) < 1/((2^H : ℕ) : ℚ) := by
  let Q := b*2^H/p
  have hscale : (0 : ℚ)<(2^H : ℕ) := by positivity
  have hpq : (0 : ℚ)<p := by exact_mod_cast hp
  have hlo : (Q : ℚ)*(p : ℚ) ≤ (b : ℚ)*((2^H : ℕ) : ℚ) := by
    exact_mod_cast Nat.div_mul_le_self (b*2^H) p
  have hhi : (b : ℚ)*((2^H : ℕ) : ℚ) < ((Q : ℚ)+1)*(p : ℚ) := by
    have h := Nat.lt_mul_div_succ (b*2^H) hp
    dsimp only [Q]
    exact_mod_cast (by nlinarith : b*2^H<(b*2^H/p+1)*p)
  have hl : (Q : ℚ)/((2^H : ℕ) : ℚ) ≤ (b : ℚ)/p :=
    (div_le_div_iff₀ hscale hpq).mpr hlo
  have hu : (b : ℚ)/p < ((Q : ℚ)+1)/((2^H : ℕ) : ℚ) :=
    (div_lt_div_iff₀ hpq hscale).mpr hhi
  rw [add_div] at hu
  exact ⟨sub_nonneg.mpr hl,by linarith⟩

lemma rational_binary_sum_truncation_bounds {ι : Type} [Fintype ι]
    (b p : ι → ℕ) (H : ℕ) (hp : ∀ i,0 < p i) :
    0 ≤ (∑ i,(b i : ℚ)/(p i : ℚ))-
      ((∑ i,b i*2^H/p i : ℕ) : ℚ)/((2^H : ℕ) : ℚ) ∧
    (∑ i,(b i : ℚ)/(p i : ℚ))-((∑ i,b i*2^H/p i : ℕ) : ℚ)/((2^H : ℕ) : ℚ) <
      ((Fintype.card ι : ℚ)+1)/((2^H : ℕ) : ℚ) := by
  have he : (∑ i,(b i : ℚ)/(p i : ℚ))-((∑ i,b i*2^H/p i : ℕ) : ℚ)/((2^H : ℕ) : ℚ)=
      ∑ i,((b i : ℚ)/(p i : ℚ)-((b i*2^H/p i : ℕ) : ℚ)/((2^H : ℕ) : ℚ)) := by
    rw [Nat.cast_sum,Finset.sum_div,Finset.sum_sub_distrib]
  rw [he]
  constructor
  · exact Finset.sum_nonneg (fun i _ => (rational_binary_truncation_bounds _ _ H (hp i)).1)
  · have hh := Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => (rational_binary_truncation_bounds (b i) (p i) H (hp i)).2.le)
    have hpos : (0 : ℚ)<1/((2^H : ℕ) : ℚ) := by positivity
    have hcard : (∑ _i : ι,(1 : ℚ)/((2^H : ℕ) : ℚ))=(Fintype.card ι : ℚ)/((2^H : ℕ) : ℚ) := by simp [div_eq_mul_inv]
    rw [hcard] at hh
    apply hh.trans_lt
    rw [add_div]
    linarith

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma fractional_part_nat_ratio (N D : ℕ) (hD : 0 < D) :
    Int.fract ((N : ℚ)/D)=((N%D : ℕ) : ℚ)/D := by
  exact Int.fract_div_natCast_eq_div_natCast_mod

lemma dyadic_fractional_margin_comparison (A B D K : ℕ) (hD : 0 < D) :
    (Int.fract (((A : ℚ)+(K : ℚ))/D)+(K : ℚ)/D<
      Int.fract (((B : ℚ)+(K : ℚ))/D)) ↔
      (A+K)%D+K<(B+K)%D := by
  have hDq : (0 : ℚ)<D := by exact_mod_cast hD
  rw [show (A : ℚ)+(K : ℚ)=((A+K : ℕ) : ℚ) by push_cast;rfl,
    show (B : ℚ)+(K : ℚ)=((B+K : ℕ) : ℚ) by push_cast;rfl,
    fractional_part_nat_ratio _ _ hD,fractional_part_nat_ratio _ _ hD,←add_div]
  rw [div_lt_div_iff_of_pos_right hDq]
  exact_mod_cast Iff.rfl

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma crt_dyadic_comparison {ι : Type} [Fintype ι]
    (M X Y H : ℕ) (hM : 0 < M) (hX : X<M) (hY : Y<M)
    (p C a b h : ι → ℕ) (hp : ∀ i,0 < p i) (hC : ∀ i,p i*C i=M)
    (hresX : (∑ i,a i*h i*C i)%M=X) (hresY : (∑ i,b i*h i*C i)%M=Y)
    (hprecision : 2*M*(Fintype.card ι+1)<2^H) :
    let A := ∑ i,(a i*h i)*2^H/p i
    let B := ∑ i,(b i*h i)*2^H/p i
    let K := Fintype.card ι+1
    X<Y ↔ (A+K)%2^H+K<(B+K)%2^H := by
  classical
  let A := ∑ i,(a i*h i)*2^H/p i
  let B := ∑ i,(b i*h i)*2^H/p i
  let K := Fintype.card ι+1
  let D := 2^H
  let delta : ℚ := (K : ℚ)/D
  let u : ℚ := (A : ℚ)/D
  let v : ℚ := (B : ℚ)/D
  have hD : 0<D := by dsimp [D];positivity
  have hDq : (0 : ℚ)<D := by exact_mod_cast hD
  obtain ⟨r,hr⟩ := crt_fractional_sum_identity M X hM p C a h hp hC hresX
  obtain ⟨s,hs⟩ := crt_fractional_sum_identity M Y hM p C b h hp hC hresY
  obtain ⟨hxlo,hxhi⟩ := rational_binary_sum_truncation_bounds (fun i => a i*h i) p H hp
  obtain ⟨hylo,hyhi⟩ := rational_binary_sum_truncation_bounds (fun i => b i*h i) p H hp
  change 0≤(∑ i,((a i*h i : ℕ) : ℚ)/(p i : ℚ))-u at hxlo
  change 0≤(∑ i,((b i*h i : ℕ) : ℚ)/(p i : ℚ))-v at hylo
  have hK : ((Fintype.card ι : ℚ)+1)/((2^H : ℕ) : ℚ)=delta := by simp [delta,K,D]
  rw [hr] at hxlo hxhi
  rw [hs] at hylo hyhi
  rw [hK] at hxhi hyhi
  have hd0 : 0≤delta := by dsimp [delta];positivity
  have hd : 2*(M : ℚ)*delta<1 := by
    dsimp only [delta]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ hDq).mpr
    norm_num only [one_mul]
    exact_mod_cast hprecision
  have hc := rational_grid_fractional_comparison M X Y hM hX hY (r : ℤ) (s : ℤ) u v delta
    hd0 hd (by simp only [Int.cast_natCast];linarith) (by simp only [Int.cast_natCast];linarith)
    (by simp only [Int.cast_natCast];linarith) (by simp only [Int.cast_natCast];linarith)
  have hu : u+delta=((A : ℚ)+(K : ℚ))/D := by dsimp [u,delta];ring
  have hv : v+delta=((B : ℚ)+(K : ℚ))/D := by dsimp [v,delta];ring
  rw [hu,hv] at hc
  exact hc.symm.trans (dyadic_fractional_margin_comparison A B D K hD)

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma modEq_finset_product {ι : Type} [DecidableEq ι] (p : ι → ℕ) (T : Finset ι)
    (hco : ∀ i ∈ T,∀ j ∈ T,i≠j → Nat.Coprime (p i) (p j)) (a b : ℕ) :
    Nat.ModEq (∏ i ∈ T,p i) a b ↔ ∀ i ∈ T,Nat.ModEq (p i) a b := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert i T hi ih =>
    have hc : Nat.Coprime (p i) (∏ j ∈ T,p j) := Nat.Coprime.prod_right (fun j hj =>
      hco i (by simp) j (by simp [hj]) (fun he => hi (by simpa only [he] using hj)))
    have ht : ∀ k ∈ T,∀ j ∈ T,k≠j → Nat.Coprime (p k) (p j) :=
      fun k hk j hj hkj => hco k (by simp [hk]) j (by simp [hj]) hkj
    rw [Finset.prod_insert hi,←Nat.modEq_and_modEq_iff_modEq_mul hc,ih ht]
    simp

lemma chinese_remainder_reconstruction {ι : Type} [Fintype ι] [DecidableEq ι]
    (p h : ι → ℕ) (hco : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (X : ℕ) (hX : X < ∏ i,p i)
    (hinv : ∀ i,((∏ j ∈ Finset.univ.erase i,p j)*h i)%(p i)=1%(p i)) :
    (∑ i,(X%p i)*h i*(∏ j ∈ Finset.univ.erase i,p j))%(∏ i,p i)=X := by
  let S := ∑ i,(X%p i)*h i*(∏ j ∈ Finset.univ.erase i,p j)
  have hs (i : ι) : Nat.ModEq (p i) S X := by
    have hz : (S : ZMod (p i))=(X : ZMod (p i)) := by
      dsimp only [S]
      rw [Nat.cast_sum,Finset.sum_eq_single i]
      · have hi : ((∏ j ∈ Finset.univ.erase i,p j : ℕ) : ZMod (p i))*(h i : ZMod (p i))=1 := by
          have hh := (ZMod.natCast_eq_natCast_iff' _ _ (p i)).mpr (hinv i)
          simpa only [Nat.cast_mul,Nat.cast_one] using hh
        simp only [Nat.cast_mul,ZMod.natCast_mod]
        calc
          _ = (X : ZMod (p i))*(((∏ j ∈ Finset.univ.erase i,p j : ℕ) : ZMod (p i))*(h i : ZMod (p i))) := by ring
          _ = _ := by rw [hi,mul_one]
      · intro j hj hji
        have hd : p i ∣ ∏ k ∈ Finset.univ.erase j,p k := Finset.dvd_prod_of_mem _
          (by simp only [Finset.mem_erase,Finset.mem_univ,and_true];exact hji.symm)
        have hz : ((∏ k ∈ Finset.univ.erase j,p k : ℕ) : ZMod (p i))=0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hd
        simp only [Nat.cast_mul,hz,mul_zero]
      · simp
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
  have hh := (modEq_finset_product p Finset.univ (fun i _ j _ hij => hco hij) S X).mpr (fun i _ => hs i)
  change S%(∏ i,p i)=X%(∏ i,p i) at hh
  exact hh.trans (Nat.mod_eq_of_lt hX)

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma crt_basis_dyadic_comparison {ι : Type} [Fintype ι] [DecidableEq ι]
    (p h : ι → ℕ) (hp : ∀ i,0 < p i)
    (hco : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (hinv : ∀ i,((∏ j ∈ Finset.univ.erase i,p j)*h i)%(p i)=1%(p i))
    (X Y H : ℕ) (hX : X<∏ i,p i) (hY : Y<∏ i,p i)
    (hprecision : 2*(∏ i,p i)*(Fintype.card ι+1)<2^H) :
    let A := ∑ i,((X%p i)*h i)*2^H/p i
    let B := ∑ i,((Y%p i)*h i)*2^H/p i
    let K := Fintype.card ι+1
    X<Y ↔ (A+K)%2^H+K<(B+K)%2^H := by
  have hM : 0<∏ i,p i := Finset.prod_pos (fun i _ => hp i)
  have hC : ∀ i,p i*(∏ j ∈ Finset.univ.erase i,p j)=∏ i,p i := by
    intro i
    exact Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  exact crt_dyadic_comparison _ X Y H hM hX hY p
    (fun i => ∏ j ∈ Finset.univ.erase i,p j) (fun i => X%p i) (fun i => Y%p i) h hp hC
    (chinese_remainder_reconstruction p h hco X hX hinv)
    (chinese_remainder_reconstruction p h hco Y hY hinv) hprecision

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

def selectedPrimeModulus {N : ℕ} (S : Finset ℕ) (i : Fin N) : ℕ := if i.val ∈ S then i.val else 1

lemma selectedPrimeModulus_pos {N : ℕ} (S : Finset ℕ) (hP : ∀ p ∈ S,p.Prime) (i : Fin N) :
    0 < selectedPrimeModulus S i := by
  unfold selectedPrimeModulus
  split_ifs with hi
  · exact (hP i.val hi).pos
  · decide

lemma selectedPrimeModulus_coprime {N : ℕ} (S : Finset ℕ) (hP : ∀ p ∈ S,p.Prime) :
    Pairwise (fun i j : Fin N => Nat.Coprime (selectedPrimeModulus S i) (selectedPrimeModulus S j)) := by
  intro i j hij
  unfold selectedPrimeModulus
  split_ifs with hi hj hj
  · have hpi := hP i.val hi
    have hpj := hP j.val hj
    apply hpi.coprime_iff_not_dvd.mpr
    intro hd
    have he : i.val=j.val := (hpj.eq_one_or_self_of_dvd i.val hd).resolve_left hpi.ne_one
    exact hij (Fin.ext he)
  · exact Nat.coprime_one_right _
  · exact Nat.coprime_one_left _
  · decide

lemma selectedPrimeModulus_product (S : Finset ℕ) (N : ℕ) (hBound : ∀ p ∈ S,p < N) :
    (∏ i : Fin N,selectedPrimeModulus S i)=∏ p ∈ S,p := by
  classical
  unfold selectedPrimeModulus
  rw [Fin.prod_univ_eq_prod_range (fun q : ℕ => if q ∈ S then q else 1) N,←Finset.prod_filter]
  have hs : (Finset.range N).filter (fun q => q ∈ S)=S := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h => h.2,fun h => ⟨hBound q h,h⟩⟩
  rw [hs]

lemma selectedPrimeModulus_cofactor {N : ℕ} (S : Finset ℕ) (hP : ∀ p ∈ S,p.Prime)
    (hBound : ∀ p ∈ S,p < N) (i : Fin N) (hi : i.val ∈ S) :
    (∏ j ∈ Finset.univ.erase i,selectedPrimeModulus S j)=∏ p ∈ S.erase i.val,p := by
  have hp : 0 < i.val := (hP i.val hi).pos
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    i.val*(∏ j ∈ Finset.univ.erase i,selectedPrimeModulus S j)=
        selectedPrimeModulus S i*(∏ j ∈ Finset.univ.erase i,selectedPrimeModulus S j) := by
          rw [selectedPrimeModulus,if_pos hi]
    _ = ∏ j : Fin N,selectedPrimeModulus S j := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
    _ = ∏ p ∈ S,p := selectedPrimeModulus_product S N hBound
    _ = i.val*(∏ p ∈ S.erase i.val,p) := (Finset.mul_prod_erase S (fun p => p) hi).symm

lemma selected_basis_crt_dyadic_comparison (S : Finset ℕ) (N H X Y : ℕ)
    (hP : ∀ p ∈ S,p.Prime) (hBound : ∀ p ∈ S,p < N) (h : Fin N → ℕ)
    (hinv : ∀ i : Fin N,i.val ∈ S → ((∏ p ∈ S.erase i.val,p)*h i)%i.val=1%i.val)
    (hX : X < ∏ p ∈ S,p) (hY : Y < ∏ p ∈ S,p)
    (hprecision : 2*(∏ p ∈ S,p)*(N+1) < 2^H) :
    let A := ∑ i : Fin N,if i.val ∈ S then ((X%i.val)*h i)*2^H/i.val else 0
    let C := ∑ i : Fin N,if i.val ∈ S then ((Y%i.val)*h i)*2^H/i.val else 0
    X < Y ↔ (A+(N+1))%2^H+(N+1) < (C+(N+1))%2^H := by
  classical
  let p := selectedPrimeModulus (N:=N) S
  have hp : ∀ i,0 < p i := selectedPrimeModulus_pos S hP
  have hco : Pairwise (fun i j : Fin N => Nat.Coprime (p i) (p j)) := selectedPrimeModulus_coprime S hP
  have hprod : (∏ i : Fin N,p i)=∏ p ∈ S,p := selectedPrimeModulus_product S N hBound
  have hi : ∀ i,((∏ j ∈ Finset.univ.erase i,p j)*h i)%p i=1%p i := by
    intro i
    by_cases hm : i.val ∈ S
    · rw [selectedPrimeModulus_cofactor S hP hBound i hm]
      simpa only [p,selectedPrimeModulus,if_pos hm] using hinv i hm
    · simp only [p,selectedPrimeModulus,if_neg hm,Nat.mod_one]
  have hsum (Z : ℕ) :
      (∑ i : Fin N,((Z%p i)*h i)*2^H/p i)=
        ∑ i : Fin N,if i.val ∈ S then ((Z%i.val)*h i)*2^H/i.val else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hm : i.val ∈ S
    · simp only [p,selectedPrimeModulus,if_pos hm]
    · simp only [p,selectedPrimeModulus,if_neg hm,Nat.mod_one,zero_mul,Nat.zero_div]
  have hh := crt_basis_dyadic_comparison p h hp hco hi X Y H
    (by simpa only [hprod] using hX) (by simpa only [hprod] using hY)
    (by simpa only [hprod,Fintype.card_fin] using hprecision)
  simpa only [hsum,Fintype.card_fin] using hh

end APSCounting893.Main
end Component_7

open APSCounting893.Main
theorem solution (S : Finset ℕ) (N H X Y : ℕ)
    (hP : ∀ p ∈ S,p.Prime) (hBound : ∀ p ∈ S,p < N) (h : Fin N → ℕ)
    (hinv : ∀ i : Fin N,i.val ∈ S → ((∏ p ∈ S.erase i.val,p)*h i)%i.val=1%i.val)
    (hX : X < ∏ p ∈ S,p) (hY : Y < ∏ p ∈ S,p)
    (hprecision : 2*(∏ p ∈ S,p)*(N+1) < 2^H) :
    let A := ∑ i : Fin N,if i.val ∈ S then ((X%i.val)*h i)*2^H/i.val else 0
    let C := ∑ i : Fin N,if i.val ∈ S then ((Y%i.val)*h i)*2^H/i.val else 0
    X < Y ↔ (A+(N+1))%2^H+(N+1) < (C+(N+1))%2^H := by
  exact selected_basis_crt_dyadic_comparison S N H X Y hP hBound h hinv hX hY hprecision
