-- Prove2me | solution 1 for GlobalTheory.SkewDblIwasawa.mem_stabArch_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:15:53.444117+00:00
-- url     : https://prove2.me/submissions/20e55897-d106-4c41-9649-8593743a8629

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_14.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasIwasawaOfSmul
import Definitions.hex_26.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanBasisDoubledGram
import Theorems.hex_0e.hex_f8.Thm_GlobalTheory_SkewDblIwasawa_stabArch_eq_comap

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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.SkewDblIwasawa
noncomputable section
open GlobalTheory GlobalTheory.SkewDblIwasawa
namespace GlobalTheory.SkewDblIwasawa
theorem _root_.solution {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {m : ℕ}
    {Q Q' : Matrix (Fin m) (Fin m) E} (w : InfinitePlace F) (b : GL (Fin m) (w.Completion ⊗[F] E))
    {k : GArch σ Q w} {k' : GArch σ Q' w}
    (e : GlobalTheory.AdelicU.matHom w.Completion σ Q k = GlobalTheory.AdelicU.matHom w.Completion σ Q' k') :
    k ∈ stabArch σ Q w b ↔ k' ∈ stabArch σ Q' w b := by
  rw [stabArch_eq_comap, stabArch_eq_comap, Subgroup.mem_comap, Subgroup.mem_comap (f := GlobalTheory.AdelicU.matHom _ _ Q'), e]
end GlobalTheory.SkewDblIwasawa
