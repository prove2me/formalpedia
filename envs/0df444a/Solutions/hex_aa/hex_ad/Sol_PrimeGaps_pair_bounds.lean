-- Prove2me | solution 1 for PrimeGaps.pair_bounds
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:55:46.758854+00:00
-- url     : https://prove2.me/submissions/7917201f-bd51-45ec-b31a-8b97f97d670b

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
import Theorems.hex_b2.hex_18.Thm_PrimeGaps_density_transfer

set_option autoImplicit false
section
/-! Common definitions. A finite set of integers has no repeated entries.
Residues are represented by natural numbers from 0 to p - 1. -/
namespace PrimeGaps
open Finset



private theorem res_lt {p : ℕ} (hp : 0 < p) (x : ℤ) : res p x < p := by
  have h := Int.emod_lt_of_pos x (show (0:ℤ) < p by omega)
  unfold res
  omega











end PrimeGaps
end

section
/-! Difference-set transfer and quantitative lower density.
The uniform inequality with a fixed error D implies the stated lower
Banach density without any interchange of limits. -/
namespace PrimeGaps
open Finset
variable {E T : ℕ → Prop} {r q : ℕ}





















private theorem mem_window {n b L : ℕ} : n ∈ window E b L ↔ (b < n ∧ n ≤ b+L) ∧ E n := by
  classical
  simp only [window, mem_filter, mem_Ioc]










end PrimeGaps
end

section
/-! Congruence construction. Each new exclusion refines an arithmetic
progression by a fresh prime. Bézout's identity supplies the refinement.
No primality-distribution hypothesis is used in this file. -/
namespace PrimeGaps
open Finset





private theorem res_eq_iff {p : ℕ} (hp : 0 < p) (x y : ℤ) :
    res p x = res p y ↔ (p : ℤ) ∣ x-y := by
  have h1 := Int.emod_nonneg x (by omega : (p:ℤ) ≠ 0)
  have h2 := Int.emod_nonneg y (by omega : (p:ℤ) ≠ 0)
  have hh : x % (p:ℤ) = y % (p:ℤ) ↔ (p:ℤ) ∣ x-y := by
    rw [eq_comm]; exact Int.modEq_iff_dvd
  rw [← hh]
  unfold res
  omega












end PrimeGaps
end

section
/-! Plausible pairs. Counting each row to the left and right gives an
explicit O(N) error without summing a triangular array of floors. -/
namespace PrimeGaps
open Finset



variable {A : ℤ → ℤ → Prop}

private theorem Plausible.meets (h : Plausible A) : Meets 50 (fun d => A 0 (d:ℤ)) := by
  intro s hc ha
  obtain ⟨x,hx,y,hy,he,hA⟩ := h.hit s hc ha
  rcases lt_or_gt_of_ne he with hl | hl
  · refine ⟨x,hx,y,hy,hl,?_⟩
    convert h.shift x y (-x) hA using 1 <;> omega
  · refine ⟨y,hy,x,hx,hl,?_⟩
    convert h.shift y x (-y) (h.swap _ _ hA) using 1 <;> omega

private theorem Plausible.prefix_bound (h : Plausible A) (N : ℕ) :
    N / 294 ≤ (window (fun d => A 0 (d:ℤ)) 0 N).card := by
  have hh := (density_transfer h.meets (q:=1) (r:=295) (by unfold Threshold; decide)).2.1 N
  unfold scaled at hh
  simpa only [one_mul] using hh





private theorem box_card (N : ℕ) : (box N).card = 2*N+1 := by
  unfold box
  rw [Int.card_Icc]
  omega

private theorem Plausible.row_lower (h : Plausible A) {N : ℕ} {x : ℤ} (hx : x ∈ box N) :
    2*N ≤ 294 * (row A N x).card + 586 := by
  classical
  obtain ⟨hxl,hxr⟩ := mem_Icc.mp hx
  let L := window (fun d => A 0 (d:ℤ)) 0 (x+N).toNat
  let R := window (fun d => A 0 (d:ℤ)) 0 ((N:ℤ)-x).toNat
  let U := L.image (fun d : ℕ => x - d)
  let V := R.image (fun d : ℕ => x + d)
  have ul : U.card = L.card := card_image_of_injective _ (fun a b e => by omega)
  have vr : V.card = R.card := card_image_of_injective _ (fun a b e => by omega)
  have hu (z : ℤ) (hz : z ∈ U) : z < x ∧ z ∈ row A N x := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨hl,hr⟩,he⟩ := mem_window.mp hd
    refine ⟨by omega, mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩⟩
    convert h.shift d 0 (x-d) (h.swap _ _ he) using 1 <;> omega
  have hv (z : ℤ) (hz : z ∈ V) : x < z ∧ z ∈ row A N x := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨hl,hr⟩,he⟩ := mem_window.mp hd
    refine ⟨by omega, mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩⟩
    convert h.shift 0 d x he using 1 <;> omega
  have dis : Disjoint U V := disjoint_left.mpr fun z a b =>
    (not_lt_of_ge (hu z a).1.le) (hv z b).1
  have hs : U ∪ V ⊆ row A N x :=
    union_subset (fun z hz => (hu z hz).2) (fun z hz => (hv z hz).2)
  have hc := card_le_card hs
  rw [card_union_of_disjoint dis,ul,vr] at hc
  have ha : (x+N).toNat / 294 ≤ L.card := h.prefix_bound _
  have hb : ((N:ℤ)-x).toNat / 294 ≤ R.card := h.prefix_bound _
  omega

private theorem Plausible.square_lower (h : Plausible A) (N : ℕ) :
    (2*N+1)*(2*N) ≤ 294*square A N + (2*N+1)*586 := by
  have e := sum_le_sum (s:=box N) (fun x hx => h.row_lower hx)
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, ← mul_sum,
      sum_const, nsmul_eq_mul, Nat.cast_id, box_card] at e
  exact e



private theorem res_dvd_abs {p : ℕ} (hp : 0 < p) {x y : ℤ} (h : res p x = res p y) :
    p ∣ (x-y).natAbs := by
  have hd := Int.natAbs_dvd_natAbs.mpr ((res_eq_iff hp x y).mp h)
  simpa only [Int.natAbs_natCast] using hd

private theorem congr210_plausible : Plausible congr210 := by
  constructor
  · intro x y t h
    unfold congr210 at *
    rwa [show x+t-(y+t) = x-y by ring]
  · intro x y h
    unfold congr210 at *
    rw [show y-x = -(x-y) by ring]
    exact dvd_neg.mpr h
  · intro s hs ha
    obtain ⟨a,ha1,ha2⟩ := ha 2 (by decide)
    obtain ⟨b,hb1,hb2⟩ := ha 3 (by decide)
    obtain ⟨c,hc1,hc2⟩ := ha 5 (by decide)
    obtain ⟨d,hd1,hd2⟩ := ha 7 (by decide)
    let T := ((range 2).erase a) ×ˢ ((range 3).erase b) ×ˢ
      ((range 5).erase c) ×ˢ ((range 7).erase d)
    have hT : T.card < s.card := by
      unfold T
      rw [card_product,card_product,card_product,card_erase_of_mem (mem_range.mpr ha1),
        card_erase_of_mem (mem_range.mpr hb1),card_erase_of_mem (mem_range.mpr hc1),
        card_erase_of_mem (mem_range.mpr hd1),hs]
      simp
    let f := fun x => (res 2 x,res 3 x,res 5 x,res 7 x)
    have maps (x : ℤ) (hx : x ∈ s) : f x ∈ T := by
      exact mem_product.mpr ⟨mem_erase.mpr ⟨ha2 x hx,mem_range.mpr (res_lt (by decide) x)⟩,
        mem_product.mpr ⟨mem_erase.mpr ⟨hb2 x hx,mem_range.mpr (res_lt (by decide) x)⟩,
        mem_product.mpr ⟨mem_erase.mpr ⟨hc2 x hx,mem_range.mpr (res_lt (by decide) x)⟩,
          mem_erase.mpr ⟨hd2 x hx,mem_range.mpr (res_lt (by decide) x)⟩⟩⟩⟩
    obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hT maps
    simp only [f,Prod.mk.injEq] at he
    have h6 : 6 ∣ (x-y).natAbs := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (show Nat.Coprime 2 3 by decide) (res_dvd_abs (by decide) he.1) (res_dvd_abs (by decide) he.2.1)
    have h35 : 35 ∣ (x-y).natAbs := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (show Nat.Coprime 5 7 by decide) (res_dvd_abs (by decide) he.2.2.1) (res_dvd_abs (by decide) he.2.2.2)
    have h210 : 210 ∣ (x-y).natAbs :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 6 35 by decide) h6 h35
    exact ⟨x,hx,y,hy,hne,Int.natAbs_dvd_natAbs.mp h210⟩

private theorem congr210_row (N : ℕ) (x : ℤ) :
    (row congr210 N x).card ≤ 2*N / 210 + 1 := by
  classical
  let f (z : ℤ) := (z+(N:ℤ)).toNat / 210
  have h (z : ℤ) (hz : z ∈ row congr210 N x) :
      -(N:ℤ) ≤ z ∧ z ≤ (N:ℤ) ∧ (210:ℤ) ∣ x-z := by
    have a := mem_filter.mp hz
    exact ⟨(mem_Icc.mp a.1).1,(mem_Icc.mp a.1).2,a.2⟩
  rw [← card_range (2*N/210+1)]
  apply card_le_card_of_injOn f
  · intro z hz
    have := h z hz
    apply mem_range.mpr
    unfold f
    omega
  · intro z hz w hw he
    have az := h z hz
    have aw := h w hw
    obtain ⟨j,hj⟩ := az.2.2
    obtain ⟨k,hk⟩ := aw.2.2
    unfold f at he
    omega

private theorem congr210_upper (N : ℕ) :
    square congr210 N ≤ (2*N+1)*(2*N/210 + 1) := by
  have e := sum_le_sum (s:=box N) (fun x _ => congr210_row N x)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,box_card] at e
  exact e
end PrimeGaps
end

section
/-! The density results as real limit inferiors. -/
namespace PrimeGaps
open Finset Filter Topology
noncomputable section











private theorem lower_estimate {f : ℕ → ℝ} {a D B : ℝ}
    (hu : ∀ n : ℕ, 1 ≤ n → f n ≤ B)
    (hl : ∀ n : ℕ, 1 ≤ n → a - D / (n:ℝ) ≤ f n) :
    a ≤ liminf f atTop := by
  have up : ∀ᶠ n in atTop, f n ≤ B := eventually_atTop.mpr ⟨1,hu⟩
  have hlim : Tendsto (fun n : ℕ => a - D / (n:ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x:=a)).sub
      ((tendsto_const_nhds (x:=D)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  apply le_liminf_of_le (isBoundedUnder_of_eventually_le up).isCoboundedUnder_ge
  filter_upwards [hlim.eventually (lt_mem_nhds hb),eventually_ge_atTop 1] with n hn hn1
  exact le_trans (le_of_lt hn) (hl n hn1)





private theorem boxBound (A : ℤ → ℤ → Prop) (n : ℕ) (hn : 1 ≤ n) : boxRatio A n ≤ 4 := by
  classical
  have hc : square A n ≤ (2*n+1)*(2*n+1) := by
    have h := sum_le_sum (s:=box n) (fun x _ => show (row A n x).card ≤ (box n).card from
      card_le_card (filter_subset _ _))
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,box_card] at h
    exact h
  have hr : (square A n:ℝ) ≤ (2*(n:ℝ)+1)*(2*(n:ℝ)+1) := by exact_mod_cast hc
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold boxRatio
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

private theorem Plausible.lower {A : ℤ → ℤ → Prop} (h : Plausible A) :
    (1:ℝ)/294 ≤ pairDensity A := by
  apply lower_estimate (D:=2) (boxBound A)
  intro n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hi : (2*(n:ℝ)+1)*(2*n) ≤ 294*(square A n:ℝ) + (2*n+1)*586 := by
    exact_mod_cast h.square_lower n
  unfold boxRatio
  field_simp
  nlinarith

private theorem density210 : pairDensity congr210 ≤ (1:ℝ)/210 := by
  have hb : ∀ᶠ n in atTop, 0 ≤ boxRatio congr210 n :=
    Eventually.of_forall (fun n => by unfold boxRatio; positivity)
  have lim : Tendsto (fun n : ℕ => (1:ℝ)/210 + 2/(n:ℝ)) atTop (𝓝 ((1:ℝ)/210)) := by
    simpa using (tendsto_const_nhds (x:=((1:ℝ)/210))).add
      ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply liminf_le_of_le (isBoundedUnder_of_eventually_ge hb)
  intro b hl
  apply ge_of_tendsto lim
  filter_upwards [hl,eventually_ge_atTop 1] with n hn hn1
  apply hn.trans
  have hc : (square congr210 n:ℝ) ≤ (2*(n:ℝ)+1)*(((2*n/210:ℕ):ℝ)+1) := by
    exact_mod_cast congr210_upper n
  have hd : ((2*n/210:ℕ):ℝ)*210 ≤ 2*(n:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (2*n) 210
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  unfold boxRatio
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) n)]

/-- Infimum over all translation- and swap-invariant plausible relations. -/
theorem pair_bounds : (1:ℝ)/294 ≤ delta250 ∧ delta250 ≤ (1:ℝ)/210 := by
  let X := {A : ℤ → ℤ → Prop // Plausible A}
  let a : X := ⟨congr210,congr210_plausible⟩
  let : Nonempty X := ⟨a⟩
  unfold delta250
  refine ⟨le_ciInf (fun A => A.property.lower),?_⟩
  have hb : BddBelow (Set.range (fun A : X => pairDensity A.val)) := by
    refine ⟨1/294,?_⟩
    rintro _ ⟨A,rfl⟩
    exact A.property.lower
  exact (ciInf_le hb a).trans density210
end
end PrimeGaps
end

theorem solution : 1 / 294 ≤ PrimeGaps.delta250 ∧ PrimeGaps.delta250 ≤ 1 / 210 := @PrimeGaps.pair_bounds
