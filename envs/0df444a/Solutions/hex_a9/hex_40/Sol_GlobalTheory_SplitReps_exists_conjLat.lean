-- Prove2me | solution 1 for GlobalTheory.SplitReps.exists_conjLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T14:23:44.329492+00:00
-- url     : https://prove2.me/submissions/8ee43738-8a97-4ea6-bcd7-3b2bd1e42213

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Theorems.hex_c3.hex_06.Thm_GlobalTheory_SplitReps_hLat_eq
import Theorems.hex_6a.hex_b2.Thm_GlobalTheory_SplitReps_hLat_one
import Theorems.hex_5d.hex_7a.Thm_GlobalTheory_UnRep_FullReps_exists_lat
import Theorems.hex_6a.hex_a4.Thm_GlobalTheory_UnRep_Space_isUnA_finHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitReps
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.AdLat GlobalTheory.UnRep.FullReps
variable {D : D7}
namespace GlobalTheory.SplitReps
theorem _root_.solution (V : HSp D) (hg : V.gram = 1) (hL : Bridge.hLat V 1 = stdLat D.host.E V.rank)
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (l : Level H) (bad : ℕ) (h2 : 2 ∣ bad) (h : GA D V)
    (hs : GlobalTheory.UnRep.SuppSplit (GlobalTheory.Member.cF D) (bad * l.M) (finHom V h).1) :
    ∃ N : ℕ, (conjLat H (Bridge.hLat V (FWT.fin V h))).Unimod ∧ (conjLat H (Bridge.hLat V (FWT.fin V h))).TrivAt bad ∧
      (conjLat H (Bridge.hLat V (FWT.fin V h))).TrivAt l.M ∧ (conjLat H (Bridge.hLat V (FWT.fin V h))).LevOK N l.M ∧
      GenLat.SplitSupp H (conjLat H (Bridge.hLat V (FWT.fin V h))) := by
  have hc : GlobalTheory.Member.cF D = IsCMField.complexConj D.host.E := AlgEquiv.ext fun _ => rfl
  have hu := GlobalTheory.UnRep.Space.isUnA_finHom V h
  rw [show (HSpace.gram V)ᵀ = 1 by rw [hg, Matrix.transpose_one], hc] at hu
  rw [hc] at hs
  obtain ⟨Λ, N, h1, h3⟩ := exists_lat H l bad h2 (finHom V h) hu hs
  rw [hLat_one] at hL
  rw [hLat_eq V (FWT.fin V h) Λ (by rw [hL]; exact h1)]
  exact ⟨N, h3⟩
end GlobalTheory.SplitReps
