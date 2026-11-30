-- Prove2me | solution 1 for Formalism.L2.NExpTied.psiU_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:55:27.121934+00:00
-- url     : https://prove2.me/submissions/4333e255-c756-4c5e-95e4-ce7ba24a53eb

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_9a.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_TWSet
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Theorems.hex_2f.hex_bc.Thm_Formalism_L2_NX_char_one_ne
import Theorems.hex_c9.hex_bc.Thm_Formalism_L2_NX_stdVal_tvAt
import Theorems.hex_de.hex_72.Thm_Formalism_L2_NX_tvAt_mem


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
theorem _root_.solution {D : D7} (T : NExpTied D) (hr : 2 ≤ D.R.r) (i : D.ntw.Tw) (b : Bool) (k : Fin 2)
    (v : D.nd.PlG k) : ∃ u : D.nexp.U, D.nexp.psiU i b u ≠ 1 := by
  classical
  have : NeZero (D.host.g k) := ⟨(D.host.g_prime k).ne_zero⟩
  obtain ⟨θ, hθ, hψ⟩ := T.psiU_gen i b
  have hu : tvAt (p := fun kv : (Σ k : Fin 2, D.nd.PlG k) => D.host.g kv.1) hr ⟨k, v⟩ ∈ D.nexp.U := by
    rw [T.U_eq]; exact tvAt_mem hr _
  refine ⟨⟨_, hu⟩, ?_⟩
  rw [hψ, stdVal_tvAt]
  exact char_one_ne (θ ⟨k, v⟩) (hθ hr ⟨k, v⟩)
end NExpTied
end Formalism.L2
