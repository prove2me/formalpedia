-- Prove2me | solution 1 for GlobalTheory.PadicCard.mk_padicAlgCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:21:18.603249+00:00
-- url     : https://prove2.me/submissions/38bf0d6b-7d63-4e3c-822b-7cec82d82006

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_64.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPadicAlgClPadicComplexEqComplex
import Theorems.hex_46.hex_31.Thm_GlobalTheory_PadicCard_mk_padic_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial GlobalTheory.GalChar Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.HeckeGal
open Cardinal Filter Topology
open GlobalTheory GlobalTheory.PadicCard
namespace GlobalTheory.PadicCard
theorem _root_.solution (l : ℕ) [Fact l.Prime] : #(PadicAlgCl l) = 𝔠 :=
  le_antisymm
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[l] (PadicAlgCl l)).trans
      (max_le (mk_padic_le l) aleph0_le_continuum))
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[l]).trans
      (mk_le_of_injective (algebraMap ℚ_[l] (PadicAlgCl l)).injective))
end GlobalTheory.PadicCard
