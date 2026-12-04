-- Prove2me | solution 1 for GlobalTheory.T.exists_cmValueCharacter_conductorExponents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:38:44.774583+00:00
-- url     : https://prove2.me/submissions/d0a65916-7932-41bf-9357-8d6ef6547cc2

import Mathlib
import Definitions.hex_72.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmValueCharacterConductorExponents
import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_b3.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmValueCharacterConductorExponentsStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4e.hex_20.Thm_GlobalTheory_FunObj_SqNum_CondExps_exists_condExps
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) [IsCMField D.host.E] {T : Type} {Lc : LevCh D T} {sc : Consts} (G : GridData Lc sc) (s : ℕ)
    (κ : D.what₂.Tau → ℕ) (χ : HChar D.host.E), IsValChar (cmPhi D) s κ (condF G.pl) ∅ χ →
    ∃ a : HeightOneSpectrum (𝓞 D.host.E) →₀ ℕ, (∀ v, ExpAt χ v (a v)) ∧
      (a.prod fun v k => Ideal.absNorm v.asIdeal ^ k) ≤ levQ G.pl ^ 2 := by
  first | exact @GlobalTheory.FunObj.SqNum.CondExps.exists_condExps | exact GlobalTheory.FunObj.SqNum.CondExps.exists_condExps | (intros; apply GlobalTheory.FunObj.SqNum.CondExps.exists_condExps <;> assumption)
end _root_.GlobalTheory.T
