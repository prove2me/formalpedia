-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.case2_linear_weight_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:12:39.637688+00:00
-- url     : https://prove2.me/submissions/5ed38f05-2544-4ef6-90b8-a3f0c625ce87

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution (p1 : Int) (ps : List Int) :
    (ps.map (fun pj => pj * (p1 * p1 + ps.sum * pj))).sum =
      ps.sum * (p1 * p1 + (ps.map (fun pj => pj * pj)).sum) := by
  -- Prove generalized version with parameter q, then specialize q = ps.sum
  suffices h : ∀ (q : Int) (xs : List Int),
      (xs.map (fun pj => pj * (p1 * p1 + q * pj))).sum =
        xs.sum * (p1 * p1) + q * (xs.map (fun pj => pj * pj)).sum by
    have hs := h ps.sum ps
    have hd : ps.sum * (p1 * p1 + (ps.map (fun pj => pj * pj)).sum) =
        ps.sum * (p1 * p1) + ps.sum * (ps.map (fun pj => pj * pj)).sum :=
      Int.mul_add ps.sum (p1 * p1) (ps.map (fun pj => pj * pj)).sum
    omega
  intro q xs
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : x * (p1 * p1 + q * x) = x * (p1 * p1) + x * (q * x) :=
      Int.mul_add x (p1 * p1) (q * x)
    have h2 : x * (q * x) = q * (x * x) := by
      rw [← Int.mul_assoc, Int.mul_comm x q, Int.mul_assoc]
    have h3 : (x + tl.sum) * (p1 * p1) = x * (p1 * p1) + tl.sum * (p1 * p1) :=
      Int.add_mul x tl.sum (p1 * p1)
    have h4 : q * (x * x + (tl.map (fun pj => pj * pj)).sum) =
        q * (x * x) + q * (tl.map (fun pj => pj * pj)).sum :=
      Int.mul_add q (x * x) (tl.map (fun pj => pj * pj)).sum
    omega
