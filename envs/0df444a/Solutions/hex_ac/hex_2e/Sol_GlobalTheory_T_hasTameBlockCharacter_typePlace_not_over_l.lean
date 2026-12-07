-- Prove2me | solution 1 for GlobalTheory.T.hasTameBlockCharacter_typePlace_not_over_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:33:04.394652+00:00
-- url     : https://prove2.me/submissions/6f489637-de8a-4cba-b678-3b71e5188c7c

import Mathlib
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTameBlockCharacterTypePlaceNotOverL
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_49.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasTameBlockCharacterTypePlaceNotOverLStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_cd.hex_7c.Thm_GlobalTheory_TameTau_tauTame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.GlobalArtinReciprocity → ∀ (D : D7) (cf : CharFrame D) (b0 b1 : Big D)
    (Sx : Finset (PlE D.host)) (T : TwR D.LL0 D.nd) (Sp : RingSpec D cf b0 b1 Sx T) (i : T.Tw) (j : ℕ) (b : Bool)
    (kv : Σ kk : Fin 2, D.nd.PlG kk), 1 ≤ j → j ≤ D.R.m → NX.pG D kv ∉ placesOver D.host.E (T.l i) →
    TauTameT D T i j b kv := by
  first | exact @GlobalTheory.TameTau.tauTame | exact GlobalTheory.TameTau.tauTame | (intros; apply GlobalTheory.TameTau.tauTame <;> assumption)
end _root_.GlobalTheory.T
