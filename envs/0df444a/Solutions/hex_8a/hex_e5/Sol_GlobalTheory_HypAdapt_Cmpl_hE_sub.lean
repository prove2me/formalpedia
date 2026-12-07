-- Prove2me | solution 1 for GlobalTheory.HypAdapt.Cmpl.hE_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:47:31.347792+00:00
-- url     : https://prove2.me/submissions/fd0db7e1-40cf-4be4-9048-015a723d4901

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_d9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdaptedLatticeFrame
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_4c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeProjectionCriterion
import Theorems.hex_fe.hex_df.Thm_GlobalTheory_HypAdapt_hE_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.HypAdapt GlobalTheory.HypAdapt.Cmpl
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
omit [NumberField F] [NumberField E]
namespace GlobalTheory.HypAdapt.Cmpl
theorem _root_.solution (J : Matrix (Fin n) (Fin n) E) (x y y' : Fin n → E) : hE σ J x (y - y') = hE σ J x y - hE σ J x y' := by
  rw [hE_eq, hE_eq, hE_eq, mulVec_sub, dotProduct_sub]
end GlobalTheory.HypAdapt.Cmpl
