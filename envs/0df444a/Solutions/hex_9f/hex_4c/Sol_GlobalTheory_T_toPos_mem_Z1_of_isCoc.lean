-- Prove2me | solution 1 for GlobalTheory.T.toPos_mem_Z1_of_isCoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:00.017506+00:00
-- url     : https://prove2.me/submissions/fa22b652-e845-4eb7-b22b-094d7e22679f

import Mathlib
import Definitions.hex_cc.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechOneCochainToPosetCochainMemCocycles
import Mathlib
import Definitions.hex_b5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictCapFBijective
import Definitions.hex_65.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechOneCochainToPosetCochainMemCocyclesStatement
import Theorems.hex_27.hex_c8.Thm_GlobalTheory_CechCmp_cechOneCochainToPosetCochain_mem_cocycles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KS (rsT IsCoc IsCob)
open GlobalTheory.CatCoh GlobalTheory.CechDR GlobalTheory.CechCmp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : Type) [Finite I] (X : Scheme.{0}) (R : Type) [CommRing R] (s : X ⟶ Sp R) (U : I → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hinf : ∀ V W : X.Opens, IsAffineOpen V → IsAffineOpen W → IsAffineOpen (V ⊓ W)), ∀ c : GlobalTheory.KS.C1 U, IsCoc U c → toPos s U hU hinf c ∈ Z1 (capF s U hU hinf) := by
  first | exact @GlobalTheory.CechCmp.cechOneCochainToPosetCochain_mem_cocycles | exact GlobalTheory.CechCmp.cechOneCochainToPosetCochain_mem_cocycles | (intros; apply GlobalTheory.CechCmp.cechOneCochainToPosetCochain_mem_cocycles <;> assumption)
end _root_.GlobalTheory.T
