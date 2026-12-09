-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.complement_design_order_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:15:07.706587+00:00
-- url     : https://prove2.me/submissions/117c6bda-c776-4cce-a54c-4246353bb41b

theorem solution (v k lam : Int) :
    (v - k) - (v - 2 * k + lam) = k - lam := by omega
