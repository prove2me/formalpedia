-- Prove2me | solution 2 for GlobalTheory.T.hermitian_orbit_unique_lattice_integral_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:40:21.919412+00:00
-- url     : https://prove2.me/submissions/7f25abbe-9669-4d2b-8531-f574d3a1b33e

import Mathlib
import Definitions.hex_bb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianOrbitUniqueLatticeIntegralFrames
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_1d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianOrbitUniqueLatticeIntegralFramesStatement
import Theorems.hex_7d.hex_1b.Thm_GlobalTheory_CommonDenominator_main
import Theorems.hex_75.hex_a5.Thm_GlobalTheory_FlagUnipotent_main
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_FrameGram_main
import Theorems.hex_b0.hex_2d.Thm_GlobalTheory_FrameLevel_main
import Theorems.hex_2d.hex_66.Thm_GlobalTheory_HL_CompLat_main
import Theorems.hex_c5.hex_55.Thm_GlobalTheory_HL_ComplAct_main
import Theorems.hex_92.hex_99.Thm_GlobalTheory_HL_ComplMove_main
import Theorems.hex_fd.hex_36.Thm_GlobalTheory_HL_CoordGood_main
import Theorems.hex_2a.hex_e7.Thm_GlobalTheory_HL_FrameStabLat_main
import Theorems.hex_03.hex_9e.Thm_GlobalTheory_HL_Gluing_main
import Theorems.hex_06.hex_5a.Thm_GlobalTheory_HL_GoodFrames_main
import Theorems.hex_2b.hex_20.Thm_GlobalTheory_HL_MoveWit_main
import Theorems.hex_b9.hex_9d.Thm_GlobalTheory_HL_PrimeToOrbit_main
import Theorems.hex_92.hex_4f.Thm_GlobalTheory_HL_StabConj_main
import Theorems.hex_5a.hex_30.Thm_GlobalTheory_HL_UnimodSplit_main
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_c5.hex_42.Thm_GlobalTheory_PowMulMemOrder_main
import Theorems.hex_43.hex_3e.Thm_GlobalTheory_PowSmulMem_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), 4 * r + 7 ≤ k → Module.finrank E V = k + 2 * r + 1 → P.RelG (LocNG.theta M) → P.PrimeTo → ∀ (A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E), (∀ a b, b < a → A a b = 0 ∧ A' a b = 0) → (∀ a, A a a = 1 ∧ A' a a = 1) → (∀ a b, A a b ∈ M.L.O ∧ A' a b ∈ M.L.O) → ∀ (f f' : Fin (r + 1) → V), (∀ j, f j = ∑ i, A i j • P.A.f i) → (∀ j, f' j = ∑ i, A' i j • P.B.f i) → ∀ d0 : LocNG.Datum P, (∃ t, LocNG.IsTermOver P d0 t) → ∀ d : LocNG.Datum P, (LocNG.Datum.Rel d0 d → ∃! Λ : Submodule M.L.O V, LocNG.IsTermOver P d (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r) ∧ ¬ LocNG.BBne (H := H) (⟨Λ, f, f', P.A.T, P.B.T⟩ : Term V M r)) ∧ ((∃ t, LocNG.IsTermOver P d t) → LocNG.Datum.Rel d0 d) := by
  first | exact @GlobalTheory.HL.GoodFrames.main | exact GlobalTheory.HL.GoodFrames.main | (intros; apply GlobalTheory.HL.GoodFrames.main <;> assumption)
end _root_.GlobalTheory.T
