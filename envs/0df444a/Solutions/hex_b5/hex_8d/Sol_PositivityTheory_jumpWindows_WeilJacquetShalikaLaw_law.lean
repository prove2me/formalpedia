-- Prove2me | solution 1 for PositivityTheory.jumpWindows.WeilJacquetShalikaLaw.law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:49:13.376038+00:00
-- url     : https://prove2.me/submissions/bd140de6-0b9b-45d5-acfa-64590c446ddd

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_0d.hex_5b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
import Definitions.hex_be.hex_0b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WeilJacquetShalikaLaw
import Theorems.hex_7b.hex_ae.Thm_PositivityTheory_jumpWindows_WeilJacquetShalikaLaw_sd_eq
import Theorems.hex_e2.hex_d8.Thm_PositivityTheory_jumpWindows_WeilJacquetShalikaLaw_dot_eLast
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_5e.hex_b9.Thm_GlobalTheory_T_localUpperUnipotent_adelic_upperUnipotent
import Theorems.hex_72.hex_9b.Thm_GlobalTheory_T_whittakerLaw_upperTriangularUnipotent_adelic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.WeilJacquetShalikaLaw
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace PositivityTheory.jumpWindows.WeilJacquetShalikaLaw
theorem _root_.solution [IsTotallyComplex E] {ψ : AddChar (Ad E) ℂ} {f : GA E a → ℂ}
    (hf : ∀ k, 0 < k → ∀ (y : UnipotentBlockColumnIndex a k k → Ad E) g, f (blkU y * g) = ψ (lastE k y) * f g)
    (w : Pl E) (n : GL (Fin a) (w.adicCompletion E)) (hn : n ∈ GroundTheory.Automorphic.Iwasawa.unipotent _ a)
    (g : GA E a) : f (fl a w n * g) = GroundTheory.Automorphic.Whittaker.psiN (psiW ψ w) n * f g := by
  obtain ⟨t1, t2, t3⟩ := GlobalTheory.T.localUpperUnipotent_adelic_upperUnipotent E a w n (fun i j hij => hn.1 hij) hn.2
  have := GlobalTheory.T.whittakerLaw_upperTriangularUnipotent_adelic E a ψ f (fun k hk y g => by rw [dot_eLast]; exact hf k hk y g) _ t1 t2 g
  change f (finGL E a (locGL E a w n) * g) = _
  rw [this, t3, GroundTheory.Automorphic.Whittaker.psiN, sd_eq]
  rfl
end PositivityTheory.jumpWindows.WeilJacquetShalikaLaw
