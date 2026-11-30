-- Prove2me | solution 1 for GlobalTheory.VDiv.VarpiDivModule.ofPDiv_hasOHeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:32:55.857321+00:00
-- url     : https://prove2.me/submissions/fc8cf13d-bae5-4522-8a86-28760f2b3425

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Module Matrix
open GlobalTheory GlobalTheory.VDiv
variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (S : Type) [CommRing S] [Algebra O S]
open GlobalTheory.VDiv.VarpiDivModule
variable {p O S}
namespace GlobalTheory.VDiv.VarpiDivModule
theorem _root_.solution [Algebra ℤ_[p] S] (G : PDivGroup p S) (h : IsNilpotent (p : S)) :
    (ofPDiv p G h).HasOHeight G.height :=
  ⟨inferInstance, inferInstance, by rw [Module.finrank_self, mul_one]; rfl⟩
end GlobalTheory.VDiv.VarpiDivModule
