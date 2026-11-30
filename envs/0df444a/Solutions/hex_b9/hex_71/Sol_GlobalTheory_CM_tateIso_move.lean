-- Prove2me | solution 1 for GlobalTheory.CM.tateIso_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:13:13.159864+00:00
-- url     : https://prove2.me/submissions/61686608-599e-4f08-9d42-d9216e7ec4d8

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_45.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUnitOfPowEqOne
import Definitions.hex_13.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionFieldExtStatement
import Definitions.hex_7c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TateIsoExistsAlgClosed
import Theorems.hex_27.hex_80.Thm_GlobalTheory_CM_exists_algClosure_lift
import Theorems.hex_67.hex_0d.Thm_GlobalTheory_CM_spMap_comp_eq
import Theorems.hex_86.hex_63.Thm_GlobalTheory_CM_cmTorsionIsometry_transport_geometricPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM
namespace GlobalTheory.CM
theorem _root_.solution : Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (T : PAT H (Sp K)) (I : TateIso D ℂ (Over.mk (spMap σ) ⟶ T.t.G) (fun a x => x ≫ T.t.act.act a) (fun n x x' c => Out.WeilIs T.t.G T.t.PP.L n x x' (unitOn c))) (k : Type) [Field k] [IsAlgClosed k] (β : K →+* k), ∃ I' : TateIso D k (Over.mk (spMap β) ⟶ T.t.G) (fun a x => x ≫ T.t.act.act a) (fun n x x' c => Out.WeilIs T.t.G T.t.PP.L n x x' (unitOn c)), (∀ (n : ℕ) (z : K), 0 < n → (I.ζ n : ℂ) = σ z → (I'.ζ n : k) = β z) ∧ ∀ (n : ℕ) a (s : 𝟙_ (Over (Sp K)) ⟶ T.t.G), 0 < n → toUnit _ ≫ s = I.ev n a → toUnit _ ≫ s = I'.ev n a := by
  intro hL E _ _ _ H D K _ _ σ T I k _ _ β
  obtain ⟨i, hi⟩ := exists_algClosure_lift σ
  obtain ⟨j, hj⟩ := exists_algClosure_lift β
  obtain ⟨I', h1, h2⟩ := cmTorsionIsometry_transport_geometricPoint hL D T.pol (fun a => T.t.act.act a) T.t.act.hom i j
    (spMap (algebraMap K (AlgebraicClosure K))) (spMap σ) (spMap β)
    (by rw [← spMap_comp_eq, hi]) (by rw [← spMap_comp_eq, hj]) I
  refine ⟨I', fun n z hn hz => ?_, h2⟩
  rw [h1 n (algebraMap K _ z) hn (by rw [hz, ← hi]; rfl), ← hj]; rfl
end GlobalTheory.CM
