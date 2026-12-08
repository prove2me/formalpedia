-- Prove2me | solution 3 for GlobalTheory.HoweD.cplxD_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:48:18.011849+00:00
-- url     : https://prove2.me/submissions/16841b5a-df84-46ef-893c-03ea7a4ce9e1

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockVacuumGaussianFrames
import Definitions.hex_d5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTraceSymplecticOrthonormalFramesStatement
import Definitions.hex_7b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussianVacuumFramesPlaceSignatures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD GlobalTheory.FockVacuum
noncomputable section
open GlobalTheory GlobalTheory.HoweD
variable {ι : Type} {P Q R S : ι → ℕ}
theorem solution (c : ∀ w : ι, Matrix (Ix (P w) (Q w)) (Ix (R w) (S w)) ℂ) (w : ι) (a : Ix (P w) (Q w)) (b : Ix (R w) (S w)) :
    cplxD ι P Q R S c w a b = lineSign a b * Complex.I * c w a b := by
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
  | (try unfold cplxD; try unfold lineSign; try unfold Complex.I; first | rfl | simp_all | ring | omega | grind | aesop)
