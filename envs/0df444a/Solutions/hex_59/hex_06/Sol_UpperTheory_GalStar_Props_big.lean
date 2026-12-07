-- Prove2me | solution 1 for UpperTheory.GalStar.Props.big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:32:33.055825+00:00
-- url     : https://prove2.me/submissions/7adb7cdb-578a-418d-ae74-357e9e76306c

import Definitions.hex_19.hex_26.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConjAlt
import Definitions.hex_90.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_WeightsConjBis
import Theorems.hex_8c.hex_37.Thm_UpperTheory_GalStar_IsQpBig_isQp
import Theorems.hex_d9.hex_b4.Thm_UpperTheory_GalStar_Away_big
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open scoped commutatorElement
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalStar
open UpperTheory.GalS (TmW)
variable (Rc : RecNotion) {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime] {a : ℕ}
  [IsAlgClosure E Ω] [IsCMField E]
namespace UpperTheory.GalStar
namespace Props
theorem _root_.solution {π : CuspSub E a} {ι : Qbar l ≃+* ℂ} {r : G E Ω →* GL (Fin a) (Qbar l)} {wt : ℤ}
    {HT : (E →+* Qbar l) → Multiset ℤ} (k : Props Rc π ι r wt HT) : PropsB Rc π ι r wt HT :=
  ⟨k.cont, k.ss, fun w hl A h rc hrc σ hσ => (k.away w hl A h rc hrc σ hσ).big, k.weights, k.weights_conj,
    fun P AI T w A h O _ _ _ Bw hj =>
      have j := k.above P AI T w A h O Bw hj
      ⟨j.crys, fun σ hσ rc hrc g m =>
        have n := j.nice σ hσ rc hrc (g.imp (fun q => ⟨q.1.isQp, q.2⟩) id) m
        ⟨n.1, n.2.1, n.2.2.1, n.2.2.2.big⟩⟩⟩
end Props
end UpperTheory.GalStar
