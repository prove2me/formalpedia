-- Prove2me | solution 1 for RandQLDPCGV.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:04:10.881946+00:00
-- url     : https://prove2.me/submissions/f963d7e7-5cd8-4938-b55e-59d10433cd84

import Mathlib
import Definitions.hex_52.hex_ea.Def_RandQLDPCGV_Symplectic

open RandQLDPCGV
/-- Lemma 3.3 (arXiv:2610.02648v1, p. 10): for an `[[n, k, d]]_q` stabilizer code `L ⩽ F_p^{2mn}`
and an integer `1 ≤ d₀ ≤ d`, every `S ⊆ [n]` has
`A_S(L^{⊥sym} \ L) ≤ (p^{2m})^{|S| − d₀ + 1} · A_{<d₀}(L)`. -/
theorem solution {p : ℕ} [Fact p.Prime] {n m k : ℕ}
    (L : Submodule (ZMod p) (QV p (Fin n × Fin m))) (hL : IsStabCode L k)
    (d₀ : ℕ) (hd₀ : 1 ≤ d₀) (hd₀d : (d₀ : ℕ∞) ≤ codeDist wtBlk L) (S : Finset (Fin n)) :
    (countSupp (logicals L) S : ℝ) ≤
      ((p : ℝ) ^ (2 * m)) ^ ((S.card : ℤ) - d₀ + 1) * (countLt (L : Set (QV p (Fin n × Fin m))) d₀ : ℝ) := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  -- a symplectic-orthogonal vector of small block weight is a stabilizer
  have hlow : ∀ z ∈ sympPerp L, wtBlk z < d₀ → z ∈ L := by
    intro z hz hw
    by_contra hzL
    have h1 : codeDist wtBlk L ≤ (wtBlk z : ℕ∞) := by
      unfold codeDist
      exact iInf₂_le z ⟨hz, hzL⟩
    have h2 : (d₀ : ℕ∞) ≤ (wtBlk z : ℕ∞) := hd₀d.trans h1
    have h3 : d₀ ≤ wtBlk z := by exact_mod_cast h2
    omega
  set Y : Finset (QV p (Fin n × Fin m)) :=
    Finset.univ.filter fun y => y ∈ logicals L ∧ blockSupp y = S with hYdef
  set Lo : Finset (QV p (Fin n × Fin m)) :=
    Finset.univ.filter fun y => y ∈ L ∧ wtBlk y < d₀ with hLodef
  have hY : countSupp (logicals L) S = Y.card := by
    unfold countSupp
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp [hYdef]
  have hLo : countLt (L : Set (QV p (Fin n × Fin m))) d₀ = Lo.card := by
    unfold countLt
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp [hLodef]
  rw [hY, hLo]
  have hzero_out : ∀ y : QV p (Fin n × Fin m), blockSupp y = S → ∀ i ∉ S, block y i = 0 := by
    intro y hy i hi
    by_contra hne
    apply hi
    rw [← hy]
    unfold blockSupp
    simp [hne]
  by_cases hS : S.card < d₀
  · have hYe : Y = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y hy
      simp only [hYdef, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨⟨hyp, hyL⟩, hys⟩ := hy
      exact hyL (hlow y hyp (by unfold wtBlk; rw [hys]; exact hS))
    rw [hYe, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ ((p : ℝ) ^ (2 * m)) ^ ((S.card : ℤ) - d₀ + 1) := by positivity
    positivity
  push_neg at hS
  obtain ⟨S', hS'S, hS'card⟩ :=
    Finset.exists_subset_card_eq (show S.card - d₀ + 1 ≤ S.card by omega)
  let ρ : QV p (Fin n × Fin m) → (S' × Fin m → ZMod p × ZMod p) := fun y x => y (x.1.1, x.2)
  have hfib : ∀ r ∈ Y.image ρ, (Y.filter fun y => ρ y = r).card ≤ Lo.card := by
    intro r hr
    obtain ⟨y0, hy0, hy0r⟩ := Finset.mem_image.mp hr
    simp only [hYdef, Finset.mem_filter, Finset.mem_univ, true_and] at hy0
    obtain ⟨⟨hy0p, -⟩, hy0s⟩ := hy0
    apply Finset.card_le_card_of_injOn (fun y => y - y0)
    · intro y hy
      simp only [Finset.coe_filter, hYdef, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at hy
      obtain ⟨⟨⟨hyp, -⟩, hys⟩, hyr⟩ := hy
      simp only [Finset.coe_filter, hLodef, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      have hzp : y - y0 ∈ sympPerp L := Submodule.sub_mem _ hyp hy0p
      have hsupp : blockSupp (y - y0) ⊆ S \ S' := by
        intro i hi
        unfold blockSupp at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_sdiff]
        by_contra hcon
        apply hi
        by_cases hiS : i ∈ S
        · have hiS' : i ∈ S' := by
            by_contra h'
            exact hcon ⟨hiS, h'⟩
          funext ℓ
          have := congrFun (hyr.trans hy0r.symm) (⟨i, hiS'⟩, ℓ)
          simp only [ρ] at this
          simp only [block, Pi.sub_apply, this, sub_self, Pi.zero_apply]
        · have h1 := hzero_out y hys i hiS
          have h2 := hzero_out y0 hy0s i hiS
          funext ℓ
          have e1 := congrFun h1 ℓ
          have e2 := congrFun h2 ℓ
          simp only [block, Pi.zero_apply] at e1 e2
          simp only [block, Pi.sub_apply, e1, e2, sub_self, Pi.zero_apply]
      have hw : wtBlk (y - y0) < d₀ := by
        unfold wtBlk
        have h1 := Finset.card_le_card hsupp
        rw [Finset.card_sdiff_of_subset hS'S, hS'card] at h1
        omega
      exact ⟨hlow _ hzp hw, hw⟩
    · intro a _ b _ hab
      simpa using hab
  have hcount := Finset.card_le_mul_card_image Y Lo.card hfib
  have himage : (Y.image ρ).card ≤ (p * p) ^ (S'.card * m) := by
    calc (Y.image ρ).card ≤ Fintype.card (S' × Fin m → ZMod p × ZMod p) := Finset.card_le_univ _
      _ = (p * p) ^ (S'.card * m) := by
          simp [Fintype.card_fun, Fintype.card_prod, ZMod.card]
  have e : ((p : ℝ) ^ (2 * m)) ^ ((S.card : ℤ) - d₀ + 1) = ((p * p : ℕ) : ℝ) ^ (S'.card * m) := by
    have : (S.card : ℤ) - d₀ + 1 = (S'.card : ℤ) := by rw [hS'card]; omega
    rw [this, zpow_natCast]
    push_cast
    rw [← pow_mul, ← pow_two, ← pow_mul]
    ring_nf
  rw [e]
  calc (Y.card : ℝ) ≤ (Lo.card * (Y.image ρ).card : ℕ) := by exact_mod_cast hcount
    _ = (Lo.card : ℝ) * (Y.image ρ).card := by push_cast; ring
    _ ≤ (Lo.card : ℝ) * ((p * p : ℕ) : ℝ) ^ (S'.card * m) := by
        gcongr
        exact_mod_cast himage
    _ = ((p * p : ℕ) : ℝ) ^ (S'.card * m) * Lo.card := by ring
