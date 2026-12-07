-- Prove2me | solution 1 for GlobalTheory.TailFix.locU_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:25.92968+00:00
-- url     : https://prove2.me/submissions/b1f2782b-b61b-4cbc-9838-ffa4d45bb536

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_76.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseAdeleExtInfiniteFinite
import Theorems.hex_b0.hex_0f.Thm_GlobalTheory_TailFix_mat_splU
import Theorems.hex_7c.hex_7b.Thm_GlobalTheory_TailFix_at_idem_single
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.TailFix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.TailFix
theorem _root_.solution (v : Pl F) (g : UA σ J) : At (evFin F v) (mat (locU v g) - 1) := by
  intro u hu
  have h0 : u * idem {v} = 0 := at_idem_single v u hu
  rw [locU, mat_splU, spl, add_sub_assoc, show (1 - idem {v}) • (1 : Matrix (Fin n) (Fin n) (AE F E)) - 1 = -(idem {v} • 1) by
    rw [sub_smul, one_smul]; abel, smul_add, smul_neg, smul_smul, smul_smul, h0, zero_smul, zero_smul, neg_zero, add_zero]
end GlobalTheory.TailFix
