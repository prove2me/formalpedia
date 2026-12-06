-- Prove2me | solution 2 for GlobalTheory.SplitDetCharF.cutDet_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:25:02.749634+00:00
-- url     : https://prove2.me/submissions/713630ba-9e4d-4793-88df-7ef3e32ff529

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_73.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebra
import Definitions.hex_93.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfAbstract
import Theorems.hex_31.hex_d2.Thm_GlobalTheory_SplitDetCharF_adele_tensor_ext
import Theorems.hex_ff.hex_0d.Thm_GlobalTheory_SplitDetCharF_cutDet_eq_one
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitDetCharF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.SplitDetCharF
theorem _root_.solution (ε : AEF F E) (h1 : ε * ε = ε) (h3 : infPartF F E ε = 0) (g : GAF σ J)
    (hg : g ∈ GlobalTheory.WeilPartsF.GinfCF σ J) : cutDet σ J ε h1 g = 1 := by
  refine cutDet_eq_one ε h1 g fun i j => ?_
  have hm : ((mtF σ J g).map (finPartF F E)) = 1 :=
    congrArg Units.val (show Formalism.UG.bc (finPartF F E) (matHomF σ J g) = 1 from hg)
  have hf : finPartF F E ((mtF σ J g - 1) i j) = 0 := by
    have e1 : finPartF F E (mtF σ J g i j) = (1 : Matrix (Fin n) (Fin n) _) i j :=
      congrFun (congrFun hm i) j
    rw [Matrix.sub_apply, RingHom.map_sub, e1, sub_eq_zero]
    by_cases e : i = j
    · subst e; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, RingHom.map_one]
    · rw [Matrix.one_apply_ne e, Matrix.one_apply_ne e, RingHom.map_zero]
  exact adele_tensor_ext _ (by rw [RingHom.map_mul, h3, zero_mul]) (by rw [RingHom.map_mul, hf, mul_zero])
end GlobalTheory.SplitDetCharF
