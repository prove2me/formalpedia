-- Prove2me | solution 1 for P08_ThreeDeleteGapArithmetic
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T20:57:25.138553+00:00
-- url     : https://prove2.me/submissions/e7f50ae5-94f2-4adc-96b1-8408ba016ea3

import Definitions.hex_97.hex_ae.Def_P08_ThreeDeleteGapModel

namespace P08Triple

theorem forcedDistances (r h b c : Nat)
    (hH : h ≤ r-1) (hB : b ≤ r-1)
    
    (middle : b+c ≤ r) (leftGuard : 2*r-1 ≤ h+b+c)
    (rightWitness : b+r ≤ r ∨ 2*r-1 ≤ b+r)
    (posB : 0 < b) :
    h=r-1 ∧ b=r-1 ∧ c=1 ∧ h+b=2*r-2 := by omega
theorem sourceInForbiddenInterval
    (r h b c dist : Nat) (hr : 4 ≤ r)
    (hH : h ≤ r-1) (hB : b ≤ r-1)
     (middle : b+c ≤ r)
    (leftGuard : 2*r-1 ≤ h+b+c)
    (rightWitness : b+r ≤ r ∨ 2*r-1 ≤ b+r)
    (posB : 0 < b) (around : dist+h+b+(r+2)=4*r+1) :
    r < dist ∧ dist < 2*r-1 := by
  obtain ⟨_,_,_,hd⟩ := forcedDistances r h b c hH hB middle leftGuard rightWitness posB
  omega

end P08Triple

theorem solution : P08Triple.Statement := by
  intro r h b c dist hh hb hm hl hw hp
  obtain ⟨a, b₁, c₁, d⟩ := P08Triple.forcedDistances r h b c hh hb hm hl hw hp
  refine ⟨a, b₁, c₁, d, ?_⟩
  intro hr around
  exact P08Triple.sourceInForbiddenInterval r h b c dist hr hh hb hm hl hw hp around

#print axioms solution
