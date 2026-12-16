-- Prove2me | solution 1 for GlobalTheory.T.localisation_inverseHalfDifferent_eq_one_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:56:25.110687+00:00
-- url     : https://prove2.me/submissions/d4d760cc-0b9c-47c1-a0d1-c7d43a1cdbc4

import Mathlib
import Definitions.hex_85.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationInverseHalfDifferentEqOneUnramified
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_27.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationInverseHalfDifferentEqOneUnramifiedStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_da.hex_2b.Thm_GlobalTheory_TwV_Xc_inverseHalfDifferent_local_trivial_at_prime_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.L2.DIV Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (p : ℕ), p.Prime → ∀ P : HeightOneSpectrum (𝓞 D.host.E), ((p : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal → ((p : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal ^ 2 → Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) = Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (1 : Submodule (𝓞 D.host.E) D.host.E) := by
  first | exact @GlobalTheory.TwV.Xc.inverseHalfDifferent_local_trivial_at_prime_norm | exact GlobalTheory.TwV.Xc.inverseHalfDifferent_local_trivial_at_prime_norm | (intros; apply GlobalTheory.TwV.Xc.inverseHalfDifferent_local_trivial_at_prime_norm <;> assumption)
end _root_.GlobalTheory.T
