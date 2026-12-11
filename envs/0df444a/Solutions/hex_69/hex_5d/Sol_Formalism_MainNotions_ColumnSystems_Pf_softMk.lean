-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.softMk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-11T04:59:04.554453+00:00
-- url     : https://prove2.me/submissions/fe75d4f8-a566-4af8-a82d-d12e989aad21

import Definitions.hex_3f.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultMk
import Definitions.hex_f6.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny
import Theorems.hex_eb.hex_50.Thm_Formalism_MainNotions_ColumnSystems_Pf_mono_two
import Theorems.hex_bd.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_sgKS_powP
import Theorems.hex_37.hex_53.Thm_Formalism_MainNotions_ColumnSystems_Pf_softKS
import Theorems.hex_59.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_softKSP
import Theorems.hex_e6.hex_5c.Thm_Formalism_MainNotions_ColumnSystems_Pf_softKW
import Theorems.hex_87.hex_68.Thm_Formalism_MainNotions_ColumnSystems_Pf_softLoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (S : UniformizedDVR X.p O) (hS : S.SqP) (hD : D1num X) (h2 : 2 ≤ numSeg X.TT) (C0 CE1 CE2 : ℝ) (a : IM X) :
    SoftOK S.w (fMk O C0 CE1 CE2 X a) (oMk C0 CE1 CE2 X a) (monomial (aMk C0 CE1 CE2 X a) 1) (dgMk C0 CE1 CE2 X a) := by
  rcases a with x | x | x | c
  · have h := softKSP S hS hD x.1 x.2 ((X.seg C0 CE1 CE2 x.1).P X.p x.2)
    rw [sgKS_powP] at h
    show SoftOK S.w _ _ (monomial (Finsupp.single ((topStart X x.1, true), 0) (X.p ^ segG X.TT x.1) +
      Finsupp.single ((topOdd X x.1 x.2, false), 0) ((X.seg C0 CE1 CE2 x.1).P X.p x.2)) 1) _
    rw [mono_two]
    exact h
  · have h := softKW S hS hD x.1 x.2.1 x.2.2
    show SoftOK S.w _ _ (monomial (Finsupp.single ((topOdd X x.1 x.2.1, true), x.2.2.succ) 1 +
      Finsupp.single ((topStart X x.1, true), 0) (X.p ^ (segDists X.TT x.1).get x.2.1)) 1) _
    rw [mono_two, pow_one]
    exact h
  · have h := softKS S hS hD x.1 x.2
    show SoftOK S.w _ _ (monomial (Finsupp.single ((topStart X x.1, true), 0) (X.p ^ (segDists X.TT x.1).get x.2) +
      Finsupp.single ((topOdd X x.1 x.2, false), 0) 1) 1) _
    rw [mono_two, pow_one]
    exact h
  · have h := softLoc S.w hD h2 c
    show SoftOK S.w _ _ (monomial (∑ j : Fin (numSeg X.TT),
      Finsupp.single ((topStart X j, true), 0) (X.p ^ segG X.TT j - 1)) 1) _
    rw [monomial_sum_one]
    have e : ∏ j : Fin (numSeg X.TT), (monomial (Finsupp.single ((topStart X j, true), (0 : Fin (X.m + 1)))
        (X.p ^ segG X.TT j - 1)) (1 : KK O) : RHH O X) = sgLoc O X := by
      unfold sgLoc
      exact Finset.prod_congr rfl fun j _ => by rw [X_pow_eq_monomial]
    rw [e]
    exact h
end Formalism.MainNotions.ColumnSystems.Pf
