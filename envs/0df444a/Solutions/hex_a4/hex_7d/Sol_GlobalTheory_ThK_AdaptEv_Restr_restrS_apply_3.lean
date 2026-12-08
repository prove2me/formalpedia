-- Prove2me | solution 3 for GlobalTheory.ThK.AdaptEv.Restr.restrS_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:56.385483+00:00
-- url     : https://prove2.me/submissions/a7cdd9fa-925e-4ae0-8d7d-ad47f37b5792

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroRestrictionNonzeroContinuous
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv GlobalTheory.ThK.AdaptEv.Restr
open scoped Classical
variable (F : Type) [Field F] [NumberField F]
theorem solution {κ ι κ₁ : Type} [Fintype κ] [Fintype κ₁] (eq : κ ≃ ι ⊕ κ₁) (f : SInf F κ)
    (y : κ₁ → mixedEmbedding.mixedSpace F) : restrS F eq f y = f (ext0 eq y) := by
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
  | (try unfold restrS; try unfold ext0; first | rfl | simp_all | ring | omega | grind | aesop)
