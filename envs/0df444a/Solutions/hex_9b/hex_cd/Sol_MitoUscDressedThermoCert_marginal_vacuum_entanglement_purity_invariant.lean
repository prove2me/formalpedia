-- Prove2me | solution 1 for MitoUscDressedThermoCert.marginal_vacuum_entanglement_purity_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:36:54.536925+00:00
-- url     : https://prove2.me/submissions/399f219b-e7ba-434b-b153-ecf898026f89

theorem solution (nu_p nu_m : Int) (hne : nu_m < nu_p) :
    2 * (nu_p * nu_p + nu_m * nu_m) - (nu_p + nu_m) * (nu_p + nu_m)
      = (nu_p - nu_m) * (nu_p - nu_m) /\
    (nu_p + nu_m) * (nu_p + nu_m) < 2 * (nu_p * nu_p + nu_m * nu_m) := by
  have hId : 2 * (nu_p * nu_p + nu_m * nu_m) - (nu_p + nu_m) * (nu_p + nu_m)
      = (nu_p - nu_m) * (nu_p - nu_m) := by
    rw [Int.mul_add 2, Int.add_mul, Int.mul_add nu_p, Int.mul_add nu_m,
        Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm nu_m nu_p]
    omega
  have hPos : 0 < (nu_p - nu_m) * (nu_p - nu_m) := Int.mul_pos (by omega) (by omega)
  exact ⟨hId, by omega⟩
