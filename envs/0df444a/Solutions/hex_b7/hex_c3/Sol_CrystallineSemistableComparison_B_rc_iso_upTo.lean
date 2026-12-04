-- Prove2me | solution 1 for CrystallineSemistableComparison.B.rc_iso_upTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:04:24.485659+00:00
-- url     : https://prove2.me/submissions/f43ade86-07f0-46e8-aac6-4e9439d70345

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_93.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FRiCalc
import Theorems.hex_53.hex_52.Thm_CrystallineSemistableComparison_P_coef_upTo
import Theorems.hex_35.hex_09.Thm_CrystallineSemistableComparison_P_upTo_alg
import Theorems.hex_a3.hex_7b.Thm_GlobalTheory_CompanionTheory_CoefUpTo_coef_upTo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F F₁ : C ⥤ ModuleCat.{w} R}
    (e : F ≅ F₁) (n : ℕ) : UpTo (1 : R) ((Mor.ofNatTrans e.hom).pull n) := by
  have h := CrystallineSemistableComparison.P.coef_upTo e.hom (1 : R) (fun T => by
    refine ((CrystallineSemistableComparison.P.upTo_alg (e.hom.app T).hom LinearMap.id 1 1).2.2.2.2).2 ?_
    exact (e.app T).toLinearEquiv.bijective) n
  rwa [one_pow] at h
end CrystallineSemistableComparison.B
