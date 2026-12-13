-- Prove2me | solution 2 for GlobalTheory.LocDualInt.toZModRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:56.799251+00:00
-- url     : https://prove2.me/submissions/9e6b77bc-0d9c-478c-9735-b7bd8c4c4dff

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_3b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1H2Local
import Definitions.hex_69.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCocyclesQuotientPowSmulModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal GlobalTheory.LocDualInt
open Formalism.NG (KO)
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LocDualInt
theorem solution {R H Q : Type*} [CommRing R] [Group H] [AddCommGroup Q]
    [Module R Q] (m : ℕ) [Module (ZMod m) Q] (τ : Representation R H Q) (h : H) (x : Q) :
    toZModRep m τ h x = τ h x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold toZModRep; first | rfl | simp_all | ring | omega | grind | aesop)
