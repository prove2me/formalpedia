-- Prove2me | solution 1 for Formalism.L2.SG.Pf.GeneratorChange.frame_comb
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:39:31.573909+00:00
-- url     : https://prove2.me/submissions/7ace872d-5dd6-4969-9213-ab8505baf0a3

import Mathlib
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Definitions.hex_a2.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocRealAtOrd
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
import Theorems.hex_db.hex_1d.Thm_Formalism_L2_SG_Pf_GeneratorChange_h_comb
import Theorems.hex_c8.hex_3f.Thm_Formalism_L2_SG_Pf_GeneratorChange_prim_comb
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
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GeneratorChange
open Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.L2.SG.Pf.AtPt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
open Formalism.L2.SG.Pf.BBTie
variable {r : ℕ}
theorem solution (abelian₂ : Submodule M.L.O V) (f' : Fin (r + 1) → V) (T : F)
    (C Ci : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (hC0 : ∀ a b, b < a → C a b = 0) (hC1 : ∀ a, C a a = 1)
    (hCO : ∀ a b, C a b ∈ M.L.O) (hCiO : ∀ a b, Ci a b ∈ M.L.O) (hCCi : C * Ci = 1) (hCiC : Ci * C = 1)
    (hF : H.IsFrame abelian₂ r f' T) : H.IsFrame abelian₂ r (comb C f') T := by
  obtain ⟨hP, hrel, hzz, hT1, hT2⟩ := hF
  refine ⟨prim_comb H abelian₂ f' C Ci hCO hCiO hCCi hCiC hP, fun a b hab => ?_, ?_, hT1, hT2⟩
  · rw [show comb C f' a = ∑ i, C i a • f' i from rfl, show comb C f' b = ∑ j, C j b • f' j from rfl, h_comb]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = Fin.last r ∧ j = Fin.last r
    · obtain ⟨rfl, rfl⟩ := hij
      rcases hab with ha | hb
      · rw [hC0 _ _ (lt_of_le_of_ne (Fin.le_last a) ha), zero_mul, zero_mul]
      · rw [hC0 _ _ (lt_of_le_of_ne (Fin.le_last b) hb), map_zero, mul_zero, zero_mul]
    · rw [hrel i j (not_and_or.1 hij), mul_zero]
  · rw [show comb C f' (Fin.last r) = ∑ i, C i (Fin.last r) • f' i from rfl, h_comb,
      Finset.sum_eq_single (Fin.last r)]
    · rw [Finset.sum_eq_single (Fin.last r)]
      · rw [hC1, map_one, one_mul, one_mul, hzz]
      · intro j _ hj; rw [hrel _ _ (Or.inr hj), mul_zero]
      · simp
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by rw [hrel _ _ (Or.inl hi), mul_zero]
    · simp
