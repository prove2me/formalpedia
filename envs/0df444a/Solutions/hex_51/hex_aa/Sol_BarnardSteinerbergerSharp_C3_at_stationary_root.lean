-- Prove2me | solution 1 for BarnardSteinerbergerSharp.C3_at_stationary_root
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:50:15.466466+00:00
-- url     : https://prove2.me/submissions/6bdcd185-7dbe-49a7-98bd-a8abfea661be

theorem solution (lam I2 mu I1 : Int) (hbal : lam * I2 = mu * I1) :
    lam * I2 + mu * I1 = 2 * (lam * I2) := by omega
