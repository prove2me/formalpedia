-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.tilH_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:01:46.327258+00:00
-- url     : https://prove2.me/submissions/d76a48c5-f5b7-47f4-9ba3-15a4f70c032d

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_39.hex_94.Thm_Formalism_L2_Col_DecoSet_til_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable (d : DecoSet E n ∅ SG) {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal)
include hT hG
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (P : ST) (x : Sp E N) (hx : x ∈ (DecoSet.tilH (ST := ST) hN pi d).1.N) :
    (DecoSet.tilH (ST := ST) hN pi d).1.f P x = redP P.1 (star (pi : E) * x (Br.iL hN)) := by
  subst hN
  change x ∈ (DecoSet.til (ST := ST) pi d).1.N at hx
  show (DecoSet.til (ST := ST) pi d).1.f P x = _
  rw [DecoSet.til_val d hT hG] at hx ⊢
  have : (d.1.til (ST := ST) pi).f P x =
      redP P.1 (hStd E (n + 1) (z0 E n (algebraMap (𝓞 E) E pi)) x) := if_pos (le_locP _ _ hx)
  rw [this, hermStd_lastVector_apply]
  rfl
end GlobalTheory.Mem.Col2
