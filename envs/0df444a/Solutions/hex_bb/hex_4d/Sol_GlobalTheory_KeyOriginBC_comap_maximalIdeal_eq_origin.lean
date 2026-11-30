-- Prove2me | solution 1 for GlobalTheory.KeyOriginBC.comap_maximalIdeal_eq_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:17:01.853702+00:00
-- url     : https://prove2.me/submissions/0d00e798-29d8-40ed-916b-8a825110fb9e

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorFiniteProjectiveBaseChange
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
theorem _root_.solution {T O : Type} [CommRing T] [IsLocalRing T] [CommRing O]
    [IsLocalRing O] [Algebra T[X] O] (P : Ideal T[X]) [P.IsPrime] (φ : Localization.AtPrime P →+* O)
    (hφ : φ.comp (algebraMap T[X] _) = algebraMap T[X] O)
    (hsh : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsStrictHenselisation φ) (hP : P = GlobalTheory.KeyOriginCut.originIdeal T) :
    (maximalIdeal O).comap (algebraMap T[X] O) = GlobalTheory.KeyOriginCut.originIdeal T := by
  haveI : IsLocalHom φ := hsh.2.2.1
  have h1 : (maximalIdeal O).comap φ = maximalIdeal (Localization.AtPrime P) :=
    ((IsLocalRing.local_hom_TFAE φ).out 0 4).mp this
  rw [← hφ, ← Ideal.comap_comap, h1, ← hP]
  exact Localization.AtPrime.comap_maximalIdeal (I := P)
end GlobalTheory.KeyOriginBC
