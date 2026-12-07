-- Prove2me | solution 2 for GlobalTheory.ThKTorusLatSum.place_natCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:09:51.007742+00:00
-- url     : https://prove2.me/submissions/9c2f95f1-3dee-4048-ac3d-6ab57b7b4e67

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_3e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumNormLePolynomialScale
import Definitions.hex_52.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSumPolynomialBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorusLatSum
open mixedEmbedding
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
theorem solution (w : InfinitePlace F) (m : ℕ) (x : F) : w ((m : F) * x) = m * w x := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | (ext; simp) | simp | ring | omega
