-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DescTest.desc_of_des
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:51:50.216494+00:00
-- url     : https://prove2.me/submissions/e2c76e0d-0154-48f3-a952-70e7b4e00627

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_42.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementProperties
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Definitions.hex_3e.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DescOfDes
import Theorems.hex_97.hex_bc.Thm_GlobalTheory_CompanionTheory_DescTest_mor_aug
import Theorems.hex_18.hex_db.Thm_GlobalTheory_CompanionTheory_DescTest_res_of_comp
import Theorems.hex_8b.hex_bc.Thm_CrystallineSemistableComparison_P_adj_mor
import Theorems.hex_41.hex_ee.Thm_CrystallineSemistableComparison_P_res_transfer
import Theorems.hex_35.hex_09.Thm_CrystallineSemistableComparison_P_upTo_alg
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
universe w v u t
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DescTest
variable {𝓐 : Type u} [Category.{v} 𝓐] (W : ObjectProperty 𝓐) (P : 𝓐 ⥤ Type t)
variable {R : Type} [CommRing R] (Ff : 𝓐 ⥤ ModuleCat.{w} R) (Gf : P.Elements ⥤ ModuleCat.{w} R)
  (θ : ∀ T : P.Elements, Ff.obj T.1 ≃ₗ[R] Gf.obj T)
  (hθ : ∀ {T T' : P.Elements} (f : T ⟶ T') (x : Ff.obj T.1),
    θ T' ((Ff.map f.1).hom x) = (Gf.map f).hom (θ T x))
include hθ
namespace GlobalTheory.CompanionTheory.DescTest
theorem _root_.solution (s : R) (h : CrystallineSemistableComparison.D.DesJ W.ι Ff s) : Desc s Gf (jG W P) := by
  intro T
  let m := mor W P Ff Gf θ hθ T
  haveI : m.G.IsLeftAdjoint := inferInstanceAs (toPts W P T).IsLeftAdjoint
  have hup : ∀ n, UpTo (1 : R) (m.hom.mapH n) := fun n =>
    ((CrystallineSemistableComparison.P.upTo_alg (m.hom.mapH n) LinearMap.id 1 1).2.2.2.2).2
      (CrystallineSemistableComparison.P.adj_mor m (fun x => (θ ((jG W P).obj x.right)).bijective) n)
  have h1 := (CrystallineSemistableComparison.P.res_transfer m.hom (ptsAug W.ι Ff T.1) s 1 hup).1 (h T.1)
  rw [mul_one] at h1
  refine res_of_comp (θ T) _ s ?_
  have e : m.hom.f 0 ∘ₗ ptsAug W.ι Ff T.1 = unAug Gf (jG W P) T ∘ₗ (θ T).toLinearMap :=
    LinearMap.ext fun y => mor_aug W P Ff Gf θ hθ T y
  rwa [← e]
end GlobalTheory.CompanionTheory.DescTest
