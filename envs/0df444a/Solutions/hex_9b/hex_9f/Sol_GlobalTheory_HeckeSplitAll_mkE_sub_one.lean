-- Prove2me | solution 1 for GlobalTheory.HeckeSplitAll.mkE_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:19:48.152174+00:00
-- url     : https://prove2.me/submissions/7449bceb-7179-42c3-ab9b-63056b67cfea

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetNormOne
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_25.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitChar
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Theorems.hex_87.hex_f7.Thm_Formalism_IndefR_Fin_U1_mkE_one
import Theorems.hex_9d.hex_75.Thm_Formalism_IndefR_Fin_U1_mkE_sub
import Theorems.hex_85.hex_ad.Thm_Formalism_IndefR_Fin_U1_smul_mkE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeSplitAll
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
namespace GlobalTheory.HeckeSplitAll
theorem _root_.solution {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] (δ : E)
    (N : ℕ) (a b za zb : R) (ha : a - 1 = N * za) (hb : b = N * zb) :
    mkE (F := F) δ R a b - 1 = (N : R ⊗[F] E) * mkE (F := F) δ R za zb := by
  rw [← mkE_one (F := F) δ R, mkE_sub, sub_zero, ha, hb, ← smul_mkE, map_natCast]
end GlobalTheory.HeckeSplitAll
