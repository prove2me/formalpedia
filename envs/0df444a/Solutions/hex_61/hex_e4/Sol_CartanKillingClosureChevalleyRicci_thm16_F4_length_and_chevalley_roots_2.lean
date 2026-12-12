-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm16_F4_length_and_chevalley_roots
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:09:53.670885+00:00
-- url     : https://prove2.me/submissions/8e715445-d8ce-4202-910e-b6bfdc2613ea

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution :
    -- Exact reduced discriminant of 620160 x^2 - 5870056 x + 8964993 = 0:
    ((733757 : Int) * 733757 - 38760 * 8964993 = 190916206369) ∧
    -- Exact discriminant of 156240 x^2 - 1057791 x - 1213024 = 0:
    ((1057791 : Int) * 1057791 + 4 * 156240 * 1213024 = 1877013278721) ∧
    (let pLen (a b : Int) := 620160 * a * a - 5870056 * a * b + 8964993 * b * b
     let pChev (a b : Int) := 156240 * a * a - 1057791 * a * b - 1213024 * b * b
     pLen 1914456 1000000 > 0 ∧ pLen 1914457 1000000 < 0 ∧
     pChev (-1) 1 = 1007 ∧
     pChev (-999266) 1000000 > 0 ∧ pChev (-999265) 1000000 < 0) := by
  decide
