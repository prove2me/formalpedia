-- Prove2me | solution 1 for Formalism.L2.NExpTied.primRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:29:18.794933+00:00
-- url     : https://prove2.me/submissions/471de75b-c751-44c2-8969-b3ddd1d75868

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_9a.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_TWSet
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Theorems.hex_0e.hex_07.Thm_Formalism_L2_NX_char_one_prim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2
open NX
attribute [instance] NExpTied.acgWt NExpTied.modWt NExpTied.fdWt
namespace Formalism.L2
namespace NExpTied
theorem _root_.solution {D : D7} (T : NExpTied D) (hr : 2 ≤ D.R.r) (i : D.ntw.Tw) (k : Fin 2)
    (v : D.nd.PlG k) : ∃ ζ : FractionRing (D.ntw.O i), IsPrimitiveRoot ζ (D.host.g k) := by
  obtain ⟨θ, hθ, -⟩ := T.psiU_gen i true
  exact ⟨_, char_one_prim (D.host.g_prime k) (θ ⟨k, v⟩) (hθ hr ⟨k, v⟩)⟩
end NExpTied
end Formalism.L2
