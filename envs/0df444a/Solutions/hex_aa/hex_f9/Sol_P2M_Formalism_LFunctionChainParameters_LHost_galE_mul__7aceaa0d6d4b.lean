-- Prove2me | solution 1 for P2M_Formalism_LFunctionChainParameters_LHost_galE_mul__7aceaa0d6d4b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T01:29:34.524516+00:00
-- url     : https://prove2.me/submissions/0c52ef03-e5ac-4a4b-8c3b-d2c00b604d4b

import Definitions.hex_4b.hex_9e.Def_Formalism_SizeWindowBrackets_GaloisToProductIsIso
import Definitions.hex_b2.hex_38.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_StronglyIrreducible
import Definitions.hex_53.hex_a4.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CoprimeTwoPow
import Definitions.hex_59.hex_d6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Galois
import Definitions.hex_a3.hex_6d.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_FrobMulInertia
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4c.hex_bf.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Decomp
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Theorems.hex_1b.hex_2b.Thm_Formalism_FrobeniusOrbits_HostHyp_toHypOdd
import Theorems.hex_ba.hex_84.Thm_Formalism_FrobeniusOrbits_hostDecomp
import Theorems.hex_eb.hex_df.Thm_Formalism_FrobeniusOrbits_hostFrob_of
import Theorems.hex_45.hex_ba.Thm_Formalism_FrobeniusOrbits_hostGalSpec
import Theorems.hex_52.hex_d1.Thm_Formalism_FrobeniusOrbits_hostGalois
import Theorems.hex_6b.hex_d1.Thm_Formalism_FrobeniusOrbits_hostInertia
import Theorems.hex_69.hex_3c.Thm_Formalism_TwoAdicCyclotomicDecomposition_HypQD_toHypOdd
import Theorems.hex_ba.hex_ef.Thm_Formalism_TwoAdicCyclotomicDecomposition_layerGalois
import Theorems.hex_e3.hex_1c.Thm_Formalism_TwoAdicCyclotomicDecomposition_odd_card_under
import Theorems.hex_93.hex_96.Thm_Formalism_TwoAdicCyclotomicDecomposition_odd_cyc_frob
import Theorems.hex_88.hex_4c.Thm_Formalism_TwoAdicCyclotomicDecomposition_odd_frob_sgn
import Theorems.hex_02.hex_04.Thm_Formalism_TwoAdicCyclotomicDecomposition_odd_intCast_mem_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost
open Formalism Formalism.D5 Formalism.LFunctionChainParameters.characterSumData
open Formalism.FrobeniusOrbits (HostHyp HGrp hcl)
open NumberField Ideal
open Formalism.FrobeniusOrbits (hostE galE aE bE hostGalois hostGalSpec hostInertia hostDecomp hostFrob_of)
open Formalism.TwoAdicCyclotomicDecomposition (IsLayer galMap layerGalois odd_cyc_frob odd_frob_sgn odd_card_under odd_intCast_mem_iff)
variable {e q d : ℕ} {L : Type} [Field L] [NumberField L] {ζ a b : L}
namespace Formalism.LFunctionChainParameters.LHost
theorem _root_.solution (h : HostHyp q d) (hL : IsLayer (e + 2) q d ζ a b) (σ τ : hostE ζ a b ≃ₐ[ℚ] hostE ζ a b) :
    galE e ζ a b (σ * τ) = galE e ζ a b σ * galE e ζ a b τ :=
  (hostGalois e q d h.toHypOdd L ζ a b hL).2.2.1 σ τ
end Formalism.LFunctionChainParameters.LHost
