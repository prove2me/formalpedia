-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.Opn.tendsto_fact_loc
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:42:38.285378+00:00
-- url     : https://prove2.me/submissions/18481098-33eb-427e-b537-412c0441101b

import Mathlib
set_option maxHeartbeats 400000

open NumberField IsDedekindDomain Matrix
noncomputable section
open scoped TensorProduct
open Filter Topology

theorem solution (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    Tendsto (fun n : ℕ => ((n.factorial : ℕ) : v.adicCompletion F)) atTop (𝓝 0) := by
  classical
  set N : ℕ := Ideal.absNorm v.asIdeal with hN
  have hNmem : ((N : ℕ) : 𝓞 F) ∈ v.asIdeal := Ideal.absNorm_mem _
  have hval : ∀ m : ℕ, Valued.v (((m : ℕ) : v.adicCompletion F)) = v.valuation F ((m : ℕ) : F) := by
    intro m
    rw [← map_natCast (algebraMap F (v.adicCompletion F)) m]
    exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := v) ((m : ℕ) : F)
  have hcastF : ∀ m : ℕ, ((m : ℕ) : F) = algebraMap (𝓞 F) F (m : 𝓞 F) := by
    intro m; simp
  have hv1 : ∀ m : ℕ, Valued.v ((m : ℕ) : v.adicCompletion F) ≤ 1 := by
    intro m
    rw [hval, hcastF]
    exact v.valuation_le_one _
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exact absurd (Ideal.absNorm_eq_zero_iff.mp h0) v.ne_bot
    · exact h0
  have hx : Valued.v ((N : ℕ) : v.adicCompletion F) < 1 := by
    rw [hval, hcastF]
    exact (v.valuation_lt_one_iff_mem _).mpr hNmem
  have hpow := Valued.tendsto_zero_pow_of_v_lt_one hx
  rw [(Valued.hasBasis_nhds_zero _ _).tendsto_right_iff] at hpow ⊢
  intro γ _
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp (hpow γ trivial)
  refine Filter.eventually_atTop.mpr ⟨k0 * N, fun n hn => ?_⟩
  have hdvd : N ^ k0 ∣ n.factorial := by
    have h1 : (N.factorial) ^ k0 ∣ (k0 * N).factorial := by
      have := Nat.prod_factorial_dvd_factorial_sum (Finset.range k0) (fun _ => N)
      simpa [mul_comm] using this
    have h2 : N ^ k0 ∣ (N.factorial) ^ k0 :=
      pow_dvd_pow_of_dvd (Nat.dvd_factorial hN0 le_rfl) k0
    exact h2.trans (h1.trans (Nat.factorial_dvd_factorial hn))
  obtain ⟨m, hm⟩ := hdvd
  have hk := hk0 k0 le_rfl
  simp only [Set.mem_ofPred_eq] at hk ⊢
  have hcast : ((n.factorial : ℕ) : v.adicCompletion F) = ((N : ℕ) : v.adicCompletion F) ^ k0 * (m : ℕ) := by
    rw [hm]; push_cast; ring
  rw [hcast, map_mul]
  calc Valued.v.restrict (((N : ℕ) : v.adicCompletion F) ^ k0) * Valued.v.restrict ((m : ℕ) : v.adicCompletion F)
      ≤ Valued.v.restrict (((N : ℕ) : v.adicCompletion F) ^ k0) * 1 := by
        gcongr
        exact (Valuation.restrict_le_one_iff (v := (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))))).mpr (hv1 m)
    _ < γ := by rw [mul_one]; exact hk
