-- Prove2me | solution 1 for GlobalTheory.PDivGroup.exists_omega_frobTwist_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:46:20.905481+00:00
-- url     : https://prove2.me/submissions/a8abeace-ac1f-4cd9-ab61-4502c60b4fa6

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_6b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleHomDualExtendsIntegral
import Theorems.hex_4a.hex_b7.Thm_GlobalTheory_PDivGroup_exists_omega_baseChange_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {G H : PDivGroup p R}
namespace GlobalTheory.PDivGroup
theorem _root_.solution (hp : (p : R) = 0) (t : (frobTwist hp G).omega) :
    ∃ (n : ℕ) (r : Fin n → R) (θ : Fin n → G.omega), t = ∑ i, r i • (frobProj hp G).omega (θ i) :=
  letI := (frobRing hp).toAlgebra
  exists_omega_baseChange_eq_sum R hp t
end GlobalTheory.PDivGroup
