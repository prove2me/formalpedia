-- Prove2me | solution 1 for GlobalTheory.SplitReps.exists_repsR_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:28:41.257754+00:00
-- url     : https://prove2.me/submissions/6436437b-2e61-45e2-8424-620fa6d77118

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
import Theorems.hex_79.hex_0a.Thm_GlobalTheory_SplitReps_suppSplit_mono
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_SplitReps_splitOffBad_of_suppSplit
import Theorems.hex_71.hex_1b.Thm_GlobalTheory_SplitReps_exists_split_system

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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.IndefR.FWT Formalism.L2.DIV
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
namespace GlobalTheory.SplitReps
theorem _root_.solution (K' : Type) [Field K'] (t : T0) {J' : Subgroup (Bridge.Gf (Vc D i))} (hle : J' ≤ levJ R i t)
    (hidx : J'.relIndex (levJ R i t) ≠ 0) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hK : ∀ k ∈ GfC (Vc D i), GlobalTheory.Member.FinCong (Vc D i) N₀ k → fin _ k ∈ J') {bad : ℕ} (hb : 0 < bad)
    (hbad : ∀ PP, PP ∈ R.Pg ∨ PP ∈ R.Q t → ((bad : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) {M : ℕ} (hM : 0 < M) :
    ∃ (m : ℕ) (h : Fin m → GA D (Vc D i)) (gam : Fin m → ℕ) (vol : K'),
      RepsR R i t h bad J' (fun k => Bridge.hLat (Vc D i) (fin _ (h k))) gam vol ∧ (∀ k, 0 < gam k) ∧
      ∀ k, GlobalTheory.UnRep.SuppSplit (GlobalTheory.Member.cF D) (bad * M) (finHom (Vc D i) (h k)).1 := by
  obtain ⟨m, h, h1, h2, h3⟩ := exists_split_system R i t hle hidx hN₀ hK (Nat.mul_pos hb hM)
  refine ⟨m, h, _, _, ⟨hb.ne', hbad, hle, hidx, rfl, h2, fun k => ⟨?_, rfl, rfl⟩⟩, fun k => ?_, fun k => (h1 k).2⟩
  · exact splitOffBad_of_suppSplit _ _ _ (h1 k).1 (suppSplit_mono (dvd_mul_right _ _) (h1 k).2)
  · have := h3 k
    exact Nat.card_pos
end GlobalTheory.SplitReps
