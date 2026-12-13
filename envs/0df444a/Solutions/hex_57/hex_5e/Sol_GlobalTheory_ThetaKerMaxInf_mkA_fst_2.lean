-- Prove2me | solution 2 for GlobalTheory.ThetaKerMaxInf.mkA_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:05.935721+00:00
-- url     : https://prove2.me/submissions/86fe03e3-98b4-4755-bcd0-cc466c10a75a

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureLApply
import Definitions.hex_71.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaIdentityStatement
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_ab.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperThetaSubmoduleInKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaKerMaxInf
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem solution (a : InfiniteAdeleRing F) (b : FiniteAdeleRing (𝓞 F) F) : (mkA a b).1 = a := by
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
  | (try unfold mkA; first | rfl | simp_all | ring | omega | grind | aesop)
