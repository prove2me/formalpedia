-- Prove2me | solution 1 for GlobalTheory.StringDecomp.fold_poly
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:00:18.644031+00:00
-- url     : https://prove2.me/submissions/b8c8467d-b3fa-422f-a09e-f0ff1b52ec60

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_f0.hex_8a.Thm_GlobalTheory_BCGal_lpTw_lpZero
import Theorems.hex_e6.hex_99.Thm_GlobalTheory_StringDecomp_scaleRoots_prod
import Theorems.hex_96.hex_5c.Thm_P2M_GlobalTheory_StringDecomp_normV_ne_zero__074c51f4072e
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
theorem solution (i : N.Loc) (w : PlE H) (hl : w ∉ placesOver H.E (N.l i)) (B : ValuationSubring N.Om)
    (σ : G H.E N.Om) (hB : IsPlaceOver (F := H.E) B w) (hσ : IsFrob (F := H.E) B (normV w) σ)
    {a : ℕ} (ρ : G H.E N.Om →* GL (Fin a) (Qbar (N.l i))) (large₂ : A.LP w) (d : ℕ) (s0 : ℝ)
    (hcρ : Continuous fun g => ((ρ g : GL _ _) : Matrix (Fin a) (Fin a) (Qbar (N.l i))))
    (hρ : A.wdOf i ρ w = A.lpTw large₂ (((d : ℝ) - 1) / 2 + s0)) (u : Qbar (N.l i))
    (hu : (A.iotaQC i).toRingHom u = (((normV w : ℕ) : ℂ))⁻¹) :
    ∀ l : List ℕ, A.unr (l.foldr (fun (k : ℕ) acc => A.lpSum (A.lpTw large₂ (((d : ℝ) - 1) / 2 - (k : ℝ))) acc) (A.lpZero w)) →
      ((l.map fun j => ((ρ σ : GL _ _) : Matrix (Fin a) (Fin a) (Qbar (N.l i))).charpoly.scaleRoots (u ^ j)).prod).map
          (A.iotaQC i).toRingHom =
        ((A.frobEig (A.lpTw (l.foldr (fun (k : ℕ) acc => A.lpSum (A.lpTw large₂ (((d : ℝ) - 1) / 2 - (k : ℝ))) acc) (A.lpZero w))
          s0)).map fun α => X - C α).prod
  | [], _ => by
    rw [List.map_nil, List.prod_nil, Polynomial.map_one, List.foldr_nil, GlobalTheory.BCGal.lpTw_lpZero N A w s0,
      A.frobEig_zero, Multiset.map_zero, Multiset.prod_zero]
  | j :: l, hun => by
    rw [List.foldr_cons] at hun
    have h12 := (A.unr_sum _ _).1 hun
    have hLg : A.unr large₂ := (A.unr_tw _ _).1 h12.1
    have hq : ((normV w : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (normV_ne_zero' w)
    have hU : A.unr (A.wdOf i ρ w) := by rw [hρ]; exact (A.unr_tw _ _).2 hLg
    rw [List.map_cons, List.prod_cons, Polynomial.map_mul, solution i w hl B σ hB hσ ρ large₂ d s0 hcρ hρ u hu l h12.2,
      List.foldr_cons, A.lpTw_sum, A.frobEig_sum _ _ ((A.unr_tw _ _).2 h12.1) ((A.unr_tw _ _).2 h12.2),
      Multiset.map_add, Multiset.prod_add]
    congr 1
    have hF := A.wdOf_frob i ρ w hl hcρ hU B σ hB hσ
    rw [map_scaleRoots _ _ _ (by rw [(Matrix.charpoly_monic _).leadingCoeff, map_one]; exact one_ne_zero),
      hF, scaleRoots_prod, map_pow, hu, hρ, A.lpTw_add,
      A.frobEig_tw _ _ hLg, A.frobEig_tw _ _ hLg, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl (fun α _ => ?_)
    simp only [Function.comp_apply]
    have hc : (((((d : ℝ) - 1) / 2 + s0 : ℝ)) : ℂ) + -((j : ℕ) : ℂ) =
        (((((d : ℝ) - 1) / 2 - (j : ℝ) + s0 : ℝ)) : ℂ) := by push_cast; ring
    rw [mul_assoc, inv_pow, ← Complex.cpow_natCast, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hq, hc]
