-- Prove2me | solution 2 for GlobalTheory.IwEmb.continuous_blk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:37:06.525361+00:00
-- url     : https://prove2.me/submissions/df26b8c7-90e3-4579-9265-64b33bbd2517

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_5c.hex_29.Thm_GlobalTheory_RealWeil_continuous_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IwEmb
open Matrix GlobalTheory.LeviElem Topology
variable {R0 A : Type} [CommRing R0] [CommRing A] [Algebra R0 A] [TopologicalSpace A] [IsTopologicalRing A]
  {b : ℕ} {x y : Fin (b + 2) → A} {ι : Matrix (Fin (b + 2)) (Fin b) A} {Q : Matrix (Fin b ⊕ Fin 2) (Fin (b + 2)) A}
theorem solution {X : Type} [TopologicalSpace X] {G : X → Matrix (Fin b) (Fin b) A} {t s : X → A}
    (hG : Continuous G) (ht : Continuous t) (hs : Continuous s) : Continuous fun p => blk (G p) (t p) (s p) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold blk; first | fun_prop | continuity | measurability | simp_all | aesop)
