-- Prove2me | solution 1 for DynThreshRD.sparse_local_response
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:29:12.495402+00:00
-- url     : https://prove2.me/submissions/7d881a4d-ad3f-4541-84c1-f1b80b1055d1

import Definitions.hex_e8.hex_a9.Def_DynThreshRD_SparseStatistics
import Theorems.hex_39.hex_e5.Thm_DynThreshRD_sparse_rates
import Theorems.hex_b3.hex_4a.Thm_DynThreshRD_sparse_sample_support
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal Topology
noncomputable section
open Classical
private lemma ep (k : ℕ) : 0 < epoch k := by cases k <;> simp [epoch]
private lemma gap (k : ℕ) : epoch k + 3 ≤ epoch (k+1) := by
  have h := Nat.lt_two_pow_self (n := 6*epoch k)
  have := ep k
  change _ ≤ 2^(6*epoch k)
  omega
private lemma emono : StrictMono epoch := strictMono_nat_of_lt_succ fun k => by have := gap k; omega
private lemma earlier {p k : ℕ} (hp : active p) (ne : p ≠ epoch k) (hle : p ≤ size k) :
    p+3 ≤ epoch k := by
  obtain ⟨l,rfl⟩ := hp
  have h := (sparse_rates.2.2.2.2.2.2 k).2.2
  have hlt : l < k := by
    by_contra! hn
    have hl : k+1 ≤ l := by by_contra! hh; exact ne (by congr 1; omega)
    have := emono.monotone hl
    omega
  exact (gap l).trans (emono.monotone hlt)
private lemma wgap {p t : ℕ} (h : p+3 ≤ t) : width t ≤ width p / 8 := by
  have hh : (1/2:ℝ)^t ≤ (1/2:ℝ)^(p+3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  calc
    width t ≤ _ := hh
    _ = width p / 8 := by rw [pow_add]; unfold width; ring
private lemma y_pos (t j : ℕ) (z : EReal) (ht : 0 < t) :
    Yt (observations j z) t = ret t j := by simp [Yt,observations,fill,marked,show ¬ t<1 by omega]
private lemma zmark (p j : ℕ) (z : EReal) (hp : 0 < p) :
    Zt (observations j z) p = if p = slot j then z else ⊥ := by simp [Zt,observations,fill,marked,show ¬p<1 by omega]
private lemma gam (p j N : ℕ) (z : EReal) (hp : 0 < p) (he : p=slot j) :
    Gam (1/2) N .Y (observations j z) p = signal j := by
  unfold Gam
  rw [sum_eq_single 0]
  · simp only [pow_zero,one_mul,add_zero,Resp.at,y_pos p j z hp,ret,if_pos he]
  · intro m _ hm
    simp [Resp.at,y_pos (p+m) j z (by omega),ret,show p+m ≠ slot j by omega]
  · simp
private lemma path (k p j : ℕ) (z : EReal) (hp : p ≤ size k)
    (hs : active (j/2) ∧ j%2=1 → z = ⊥ ∨ width (j/2)/8 ≤ z.toReal)
    (hw : Kh triangle (width (epoch k)) 0 (Zt (observations j z) p) ≠ 0) :
    (if p = epoch k then
        (j = groupLabel p false ∨ j = groupLabel p true) ∧
        Gam (1/2) (size k) .Y (observations j z) p = (if j = groupLabel p false then (width p)⁻¹ else 0)
      else Gam (1/2) (size k) .Y (observations j z) p = (if active p then (width p)⁻¹ else 0)) := by
  classical
  have hz : Zt (observations j z) p ≠ ⊥ := fun h => hw (by simp [Kh,kw,h])
  have hpos : 0 < p := by by_contra! he; have h := Nat.le_zero.mp he; subst p; exact hz (by simp [Zt,observations,fill])
  have he : p=slot j := by by_contra h; exact hz (by rw [zmark _ _ _ hpos,if_neg h])
  rw [zmark _ _ _ hpos,if_pos he] at hz hw
  have hg := gam p j (size k) z hpos he
  by_cases ha : active (j/2)
  · have hp' : p=j/2 := he.trans (if_pos ha)
    have H : active p := hp' ▸ ha
    have e0 : j = groupLabel p false ↔ j%2=0 := by simp [groupLabel]; omega
    have e1 : j = groupLabel p true ↔ j%2=1 := by simp [groupLabel]; omega
    have hsig : signal j = if j%2=0 then (width p)⁻¹ else 0 := by simp [signal,ha,hp']
    rw [hg,hsig]
    by_cases eq : p = epoch k
    · rw [if_pos eq]
      refine ⟨?_,?_⟩
      · omega
      · by_cases h : j=groupLabel p false
        · rw [if_pos h,if_pos (e0.mp h)]
        · rw [if_neg h,if_neg (fun H => h (e0.mpr H))]
    · rw [if_neg eq,if_pos H]
      have even : j%2=0 := by
        by_contra hx
        have hs' := (hs ⟨ha,by omega⟩).resolve_left hz
        have hg := wgap (earlier H eq hp)
        rw [←hp'] at hs'
        have hwt : 0 < width (epoch k) := pow_pos (by norm_num) _
        have hu : 1 ≤ |z.toReal| / width (epoch k) := by rw [le_div_iff₀ hwt,one_mul]; linarith [le_abs_self z.toReal]
        apply hw
        simp [Kh,kw,hz,triangle,max_eq_left (by rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hwt.le)]; linarith : 1 - |(|z.toReal|/width (epoch k))| ≤ 0)]
      rw [if_pos even]
  · have hp' : p=1 := he.trans (if_neg ha)
    have ne : ¬active 1 := by
      rintro ⟨l,hl⟩
      have h := emono.monotone (Nat.zero_le l)
      change 10 ≤ epoch l at h
      omega
    have hne : p ≠ epoch k := by intro h; apply ne; exact ⟨k,h.symm.trans hp'⟩
    rw [if_neg hne,hg,if_neg (hp' ▸ ne)]
    simp [signal,ha]

theorem solution (k : ℕ) : ∀ᵐ D ∂sampleLaw model 0 (size k), ∀ (l : Fin (size k)) (p : ℕ),
    p ≤ size k → Kh triangle (width (epoch k)) 0 (Zt (D l) p) ≠ 0 →
    (if p = epoch k then
        (⌊Yt (D l) 0⌋₊ = groupLabel p false ∨ ⌊Yt (D l) 0⌋₊ = groupLabel p true) ∧
        Gam (1/2) (size k) .Y (D l) p =
          (if ⌊Yt (D l) 0⌋₊ = groupLabel p false then (width p)⁻¹ else 0)
      else Gam (1/2) (size k) .Y (D l) p = (if active p then (width p)⁻¹ else 0)) := by
  filter_upwards [sparse_sample_support (size k)] with D h
  intro l p hp hw
  obtain ⟨j,z,he,hz⟩ := h l
  rw [he] at hw ⊢
  simpa only [show ⌊Yt (observations j z) 0⌋₊ = j by simp [Yt,observations,fill]] using path k p j z hp hz hw
