-- Prove2me | solution 1 for ssc_d1_network_sum
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:16.461014+00:00
-- url     : https://prove2.me/submissions/8b385934-6004-45fc-98a9-0d2e6fb19b60

import Theorems.hex_f1.hex_fa.Thm_ssc_d1_physical_child


theorem solution {K R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r l h : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (injective : Function.Injective L.place) (p : ℕ)
    (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (off : ∀ e j, (L.place e).1≠(L.place j).1 → W e j=0)
    (support : ∀ e t, (L.place e).1≠t.1 → ∀ b, Q e t b=0)
    (lv : Fin l → Fin r) (rv : Fin h → Fin r) (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n))
    (left : ∀ v, ∀ e∈lp v, L.rowSide e=lv v) (right : ∀ v, ∀ e∈rp v, L.colSide e=rv v)
    (le : Fin l → List Bool → R) (re : Fin h → List Bool → R) :
    L.childSum p W Q (Ssc.D1.retainedEntry L.rowSide L.colSide lv rv lp rp le re) =
      L.networkSum p W Q lv rv lp rp left right le re := by
  classical
  have every (β : Ssc.D1.ModeCode (L.counts p) p) (g : Fin r) := ssc_d1_physical_child L injective W Q off support lv rv lp rp left right le re g β
  unfold Ssc.D1.TileLayout.childSum Ssc.D1.TileLayout.networkSum
  simp only [every]
