-- Prove2me | solution 1 for P2M_Formalism_L2_Col_HeckeEx_conjPrime_under__6f20c0b662ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:44:09.603886+00:00
-- url     : https://prove2.me/submissions/cd6c00b3-4c31-44f2-8ddd-b999046639bc

import Mathlib
import Definitions.hex_e4.hex_53.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExCol
import Definitions.hex_32.hex_00.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExFacts
import Definitions.hex_ee.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteEtaGenerators_CompEqEmbedding
import Definitions.hex_d6.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfinityTypeCharacter_ContinuousUnitsMap
import Definitions.hex_bd.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GlobalFormGenerator_IntValuationConjP
import Definitions.hex_fd.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostFieldFacts_HostFieldFacts
import Definitions.hex_f1.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostPrimeSplitting_FinrankOE
import Definitions.hex_e5.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostPrimeSplitting_DSplit
import Definitions.hex_2e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_OnePsi
import Definitions.hex_d4.hex_5d.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExMu
import Definitions.hex_be.hex_c8.Def_Formalism_LocalToGlobal_Columns_HeckeEx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.HeckeEx
open Formalism.L2.Host Formalism.L2.Host.CharEx
variable {X : Fields}
variable {Pr : Primes X} {m : ℕ} (Ch : Chars X Pr m) (σ₀ : X.K →+* ℂ) (j : Fin m)
variable (hT : TameLocEx)
variable {Ch σ₀ j hT}
namespace Formalism.L2.Col.HeckeEx
theorem _root_.solution (hX : X.Ok) (w : HeightOneSpectrum (𝓞 X.E)) : (cP X w).under (𝓞 X.F) = w.under (𝓞 X.F) := by
  apply HeightOneSpectrum.ext
  ext r
  show X.conjO (algebraMap (𝓞 X.F) (𝓞 X.E) r) ∈ w.asIdeal ↔ algebraMap (𝓞 X.F) (𝓞 X.E) r ∈ w.asIdeal
  have e : X.conjO (algebraMap (𝓞 X.F) (𝓞 X.E) r) = algebraMap (𝓞 X.F) (𝓞 X.E) r := by
    apply RingOfIntegers.ext
    show star ((algebraMap (𝓞 X.F) (𝓞 X.E) r : 𝓞 X.E) : X.E) = _
    have e2 : ((algebraMap (𝓞 X.F) (𝓞 X.E) r : 𝓞 X.E) : X.E) = algebraMap X.F X.E (r : X.F) := rfl
    rw [e2, hX.star_F]
  rw [e]
end Formalism.L2.Col.HeckeEx
