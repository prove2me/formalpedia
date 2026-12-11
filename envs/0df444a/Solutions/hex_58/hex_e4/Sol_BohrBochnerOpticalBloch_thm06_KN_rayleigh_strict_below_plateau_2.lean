-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm06_KN_rayleigh_strict_below_plateau
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:38:23.459787+00:00
-- url     : https://prove2.me/submissions/393b74be-6037-4e7f-b4b9-2235d5867960

theorem solution (N p q : Int)
    (hN : 2 <= N) (hp : 0 <= p) (hq : 0 < q) (hlt : p < q) :
    let num := N * (N * N - N + 3) * q * q + 2 * N * (N - 1) * p * q + (N + 2) * p * p -
               (N * N + 2) * (N * q * q + p * q)
    num = (p - q) * ((N + 2) * p + N * (N - 1) * q) /\ num < 0 := by
  constructor
  · grind
  · have hdiff : p - q < 0 := by omega
    have h1 : 0 <= (N + 2) * p := Int.mul_nonneg (by omega) hp
    have hN1 : 0 < N * (N - 1) := Int.mul_pos (by omega) (by omega)
    have h2 : 0 < N * (N - 1) * q := Int.mul_pos hN1 hq
    have hpos : 0 < (N + 2) * p + N * (N - 1) * q := by omega
    have hneg : (p - q) * ((N + 2) * p + N * (N - 1) * q) < 0 := by
      have h3 : 0 < (q - p) * ((N + 2) * p + N * (N - 1) * q) :=
        Int.mul_pos (by omega) hpos
      have h4 : (p - q) * ((N + 2) * p + N * (N - 1) * q) =
                -((q - p) * ((N + 2) * p + N * (N - 1) * q)) := by grind
      omega
    have heq : N * (N * N - N + 3) * q * q + 2 * N * (N - 1) * p * q + (N + 2) * p * p -
               (N * N + 2) * (N * q * q + p * q) =
               (p - q) * ((N + 2) * p + N * (N - 1) * q) := by grind
    rw [heq]
    exact hneg
