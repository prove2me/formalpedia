-- Prove2me | solution 2 for GlobalTheory.LocFieldOfDVR.equivInt_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:03.966175+00:00
-- url     : https://prove2.me/submissions/5145e223-48bd-4ad3-8435-9af09b762902

import Mathlib
import Definitions.hex_5a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_db.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsNonarchimedeanLocalField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL GlobalTheory.IndefiniteRowSideFullHecke.FrameCoefficientData GlobalTheory.NonGenericCompare
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LocFieldOfDVR
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology
open scoped WithZero
variable (o F : Type) [CommRing o] [IsDomain o] [IsDiscreteValuationRing o] [Field F] [Algebra o F]
  [IsFractionRing o F]
theorem solution (a : o) : ((equivInt o F a : (val o F).integer) : F) = algebraMap o F a := by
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
  | (try unfold algebraMap; first | rfl | simp_all | ring | omega | grind | aesop)
