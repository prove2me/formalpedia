-- Prove2me | solution 1 for GlobalTheory.LieExtProj.act_finsupp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:44:22.165771+00:00
-- url     : https://prove2.me/submissions/2404ecf6-dfb8-4796-954b-864d5bd9b71d

import Mathlib
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenPartSplitsByIdempotentMatricesDomain
import Theorems.hex_22.hex_1f.Thm_GlobalTheory_LieExtProj_act_smul
import Theorems.hex_c6.hex_b2.Thm_GlobalTheory_LieExtProj_act_finset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.LN GlobalTheory.Raynaud IsLocalRing
open scoped CategoryTheory.Obj
open GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.LieExtProj
open Matrix
variable {W : Type} [CommRing W] {n : ℕ} {R' : Type} [CommRing R'] (β : W →+* R') (v : Fin n → R')
namespace GlobalTheory.LieExtProj
theorem _root_.solution {O : Type} (F : O → Matrix (Fin n) (Fin n) W) (S : O → R')
    (h : ∀ x, ((F x).map β) *ᵥ v = S x • v) (f : O →₀ W) :
    ((f.sum fun x r => r • F x).map β) *ᵥ v = (f.sum fun x r => β r * S x) • v :=
  act_finset β v _ _ (fun x => act_smul β v (f x) (h x)) f.support
end GlobalTheory.LieExtProj
