-- Prove2me | solution 1 for CarbonPricingTraffic.equilibrium_loads_curve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:28:14.947483+00:00
-- url     : https://prove2.me/submissions/2e3280d3-7026-4a27-ade3-1efeb0dbce3a

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Theorems.hex_c3.hex_33.Thm_CarbonPricingTraffic_equilibrium_loads_continuous
import Theorems.hex_fd.hex_a4.Thm_CarbonPricingTraffic_equilibrium_loads_piecewise_affine

namespace CarbonPricingTraffic.Knots

open Set

variable {ι : Type}

theorem affine_of_comb (f : ℝ → ι → ℝ) {a b : ℝ} (hab : a < b)
    (h : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → f (θ * b + (1 - θ) * a) = θ • f b + (1 - θ) • f a) :
    AffineOnSet f (Icc a b) := by
  refine ⟨f a - a • ((b - a)⁻¹ • (f b - f a)), (b - a)⁻¹ • (f b - f a), fun t ht => ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 := h ((t - a) / (b - a)) (div_nonneg (by linarith [ht.1]) hba.le)
    ((div_le_one hba).2 (by linarith [ht.2]))
  have ht' : (t - a) / (b - a) * b + (1 - (t - a) / (b - a)) * a = t := by
    field_simp; ring
  rw [ht'] at h1
  rw [h1]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem Icc_sub {I : Set ℝ} (hc : Convex ℝ I) (hcl : IsClosed I) (h0 : I ⊆ Ici 0) (K : Finset ℝ)
    (hinf : sInf I ∈ K) (hsup : BddAbove I → sSup I ∈ K) {a b c : ℝ} (hab : ∀ x ∈ K, x ≤ a ∨ b ≤ x)
    (hcI : c ∈ I) (hac : a < c) (hcb : c < b) : Icc a b ⊆ I := by
  have hbdd : BddBelow I := ⟨0, fun x hx => h0 hx⟩
  have hne : I.Nonempty := ⟨c, hcI⟩
  have hp : sInf I ∈ I := hcl.csInf_mem hne hbdd
  have hpa : sInf I ≤ a := by
    rcases hab _ hinf with h | h
    · exact h
    · linarith [csInf_le hbdd hcI]
  have hq : ∃ q ∈ I, b ≤ q := by
    by_cases hB : BddAbove I
    · refine ⟨sSup I, hcl.csSup_mem hne hB, ?_⟩
      rcases hab _ (hsup hB) with h | h
      · linarith [le_csSup hB hcI]
      · exact h
    · obtain ⟨q, hq, hbq⟩ := not_bddAbove_iff.1 hB b
      exact ⟨q, hq, hbq.le⟩
  obtain ⟨q, hqI, hbq⟩ := hq
  exact (Icc_subset_Icc hpa hbq).trans (hc.ordConnected.out hp hqI)


theorem tail_affine (f : ℝ → ι → ℝ) (T : ℝ) (I : Set ℝ)
    (hI : ∀ y, T ≤ y → y ∈ I)
    (haff : ∀ a ∈ I, ∀ b ∈ I, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      f (θ * a + (1 - θ) * b) = θ • f a + (1 - θ) • f b) :
    AffineOnSet f (Ici T) := by
  refine ⟨f T - T • (f (T + 1) - f T), f (T + 1) - f T, fun y hy => ?_⟩
  have hy' : T ≤ y := hy
  have hT := hI T le_rfl
  have hT1 := hI (T + 1) (by linarith)
  have hyI := hI y hy'
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hle : y ≤ T + 1
  · have h := congrFun (haff (T + 1) hT1 T hT (y - T) (by linarith) (by linarith)) i
    have he : (y - T) * (T + 1) + (1 - (y - T)) * T = y := by ring
    rw [he] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [h]; ring
  · push Not at hle
    have hpos : 0 < y - T := by linarith
    have h := congrFun (haff y hyI T hT (1 / (y - T)) (by positivity)
      ((div_le_one hpos).2 (by linarith))) i
    have he : 1 / (y - T) * y + (1 - 1 / (y - T)) * T = T + 1 := by field_simp; ring
    rw [he] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    field_simp at h
    nlinarith [h]

open Classical in
theorem knots_of_cover (f : ℝ → ι → ℝ) (m : ℕ) (I : Fin m → Set ℝ)
    (hI : ∀ k, Convex ℝ (I k) ∧ IsClosed (I k) ∧ I k ⊆ Ici 0) (hcov : Ici 0 ⊆ ⋃ k, I k)
    (haff : ∀ k, ∀ a ∈ I k, ∀ b ∈ I k, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      f (θ * a + (1 - θ) * b) = θ • f a + (1 - θ) • f b) :
    ∃ n : ℕ, n ≤ 2 * m ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
      (∀ k : Fin n, AffineOnSet f (Icc (t k.castSucc) (t k.succ))) ∧
      AffineOnSet f (Ici (t (Fin.last n))) := by
  set K : Finset ℝ := insert 0 (Finset.univ.image (fun k => sInf (I k)) ∪
    (Finset.univ.filter (fun k => BddAbove (I k))).image (fun k => sSup (I k))) with hK
  have hinf : ∀ k, sInf (I k) ∈ K := fun k => by
    rw [hK]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hsup : ∀ k, BddAbove (I k) → sSup (I k) ∈ K := fun k hk => by
    rw [hK]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)))
  have h0K : (0 : ℝ) ∈ K := by rw [hK]; exact Finset.mem_insert_self _ _
  have hKnn : ∀ x ∈ K, 0 ≤ x := by
    intro x hx
    rw [hK, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with rfl | ⟨k, -, rfl⟩ | ⟨k, hk, rfl⟩
    · exact le_rfl
    · rcases (I k).eq_empty_or_nonempty with he | hne
      · rw [he, Real.sInf_empty]
      · exact le_csInf hne fun y hy => (hI k).2.2 hy
    · rcases (I k).eq_empty_or_nonempty with he | hne
      · rw [he, Real.sSup_empty]
      · obtain ⟨y, hy⟩ := hne
        exact ((hI k).2.2 hy).trans (le_csSup (Finset.mem_filter.1 hk).2 hy)
  have hcard : K.card ≤ 2 * m + 1 := by
    calc K.card ≤ (Finset.univ.image (fun k => sInf (I k)) ∪
          (Finset.univ.filter (fun k => BddAbove (I k))).image (fun k => sSup (I k))).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.univ.image (fun k => sInf (I k))).card +
          ((Finset.univ.filter (fun k => BddAbove (I k))).image (fun k => sSup (I k))).card + 1 := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ m + m + 1 := by
          gcongr
          · exact Finset.card_image_le.trans (by simp)
          · exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
      _ = 2 * m + 1 := by ring
  have hpos : 0 < K.card := Finset.card_pos.2 ⟨0, h0K⟩
  obtain ⟨n, hn⟩ : ∃ n, K.card = n + 1 := ⟨K.card - 1, by omega⟩
  set t := K.orderEmbOfFin hn with ht
  have hrange : ∀ x ∈ K, ∃ j, t j = x := by
    intro x hx
    have : x ∈ Set.range t := by rw [ht, Finset.range_orderEmbOfFin]; exact hx
    exact this
  have htK : ∀ j, t j ∈ K := fun j => Finset.orderEmbOfFin_mem K hn j
  have hgap : ∀ k : Fin n, ∀ x ∈ K, x ≤ t k.castSucc ∨ t k.succ ≤ x := by
    intro k x hx
    obtain ⟨j, rfl⟩ := hrange x hx
    by_cases hj : j ≤ k.castSucc
    · exact Or.inl (t.monotone hj)
    · right; apply t.monotone
      rw [Fin.le_def]; rw [Fin.le_def] at hj; simp only [Fin.coe_castSucc, Fin.val_succ] at hj ⊢
      omega
  refine ⟨n, by omega, t, ?_, t.strictMono, fun k => ?_, ?_⟩
  · rw [ht, show (0 : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ from rfl, Finset.orderEmbOfFin_zero hn (Nat.succ_pos n)]
    exact le_antisymm (Finset.min'_le _ _ h0K) (hKnn _ (Finset.min'_mem _ _))
  · have hlt : t k.castSucc < t k.succ := t.strictMono Fin.castSucc_lt_succ
    set c := (t k.castSucc + t k.succ) / 2
    have hc0 : 0 ≤ c := by have := hKnn _ (htK k.castSucc); have := hKnn _ (htK k.succ); positivity
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (show c ∈ Ici 0 from hc0))
    have hsub := Icc_sub (hI j).1 (hI j).2.1 (hI j).2.2 K (hinf j) (hsup j) (hgap k) hj
      (by simp only [c]; linarith) (by simp only [c]; linarith)
    refine affine_of_comb f hlt fun θ h0 h1 => ?_
    exact haff j _ (hsub ⟨hlt.le, le_rfl⟩) _ (hsub ⟨le_rfl, hlt.le⟩) θ h0 h1
  · set T := t (Fin.last n)
    have hTmax : ∀ x ∈ K, x ≤ T := by
      intro x hx
      obtain ⟨j, rfl⟩ := hrange x hx
      exact t.monotone (Fin.le_last j)
    have hT0 : 0 ≤ T := hKnn _ (htK _)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov (show T + 1 ∈ Ici 0 by simp only [mem_Ici]; linarith))
    have hnb : ¬ BddAbove (I j) := fun hB => by
      have := hTmax _ (hsup j hB)
      linarith [le_csSup hB hj]
    have hbdd : BddBelow (I j) := ⟨0, fun x hx => (hI j).2.2 hx⟩
    have hp : sInf (I j) ∈ I j := (hI j).2.1.csInf_mem ⟨_, hj⟩ hbdd
    have hpT : sInf (I j) ≤ T := hTmax _ (hinf j)
    refine tail_affine f T (I j) (fun y hy => ?_) (haff j)
    obtain ⟨q, hq, hyq⟩ := not_bddAbove_iff.1 hnb y
    exact (hI j).1.ordConnected.out hp hq ⟨hpT.trans hy, hyq.le⟩

end CarbonPricingTraffic.Knots

open CarbonPricingTraffic CarbonPricingTraffic.Knots in
theorem solution (N : PANetwork) (hN : N.WellFormed) (ℓ : ℝ → Fin N.nE → ℝ)
    (hℓ : ∀ s, 0 ≤ s → ∃ y ∈ N.WEq hN s, ∀ e, N.load y e = ℓ s e) :
    ∃ n : ℕ, IsContPiecewiseAffine ℓ n ∧
      (n : ℝ) ≤ 2 * 2 ^ (N.nI * N.nE) * ((N.K : ℝ) + 1) ^ N.nE := by
  obtain ⟨m, I, hm, hI, hcov, haff⟩ := equilibrium_loads_piecewise_affine N hN ℓ hℓ
  obtain ⟨n, hn, t, ht0, htm, hseg, htail⟩ := knots_of_cover ℓ m I hI hcov haff
  refine ⟨n, ⟨equilibrium_loads_continuous N hN ℓ hℓ, t, ht0, htm, hseg, htail⟩, ?_⟩
  have h1 : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hn
  have h2 : (m : ℝ) ≤ 2 ^ (N.nI * N.nE) * ((N.K : ℝ) + 1) ^ N.nE := by exact_mod_cast hm
  nlinarith
