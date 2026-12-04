-- Prove2me | solution 1 for GlobalTheory.SplitReps.exists_split_system
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:29:06.226678+00:00
-- url     : https://prove2.me/submissions/fb17e9b5-33f7-43ee-8ff0-00ad26ae1fe3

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
import Theorems.hex_c0.hex_86.Thm_GlobalTheory_SplitReps_finite_stab_of_reps
import Theorems.hex_46.hex_05.Thm_GlobalTheory_SplitReps_exists_reps_of_finiteIndex
import Theorems.hex_d3.hex_c6.Thm_GlobalTheory_SplitReps_exists_split_rep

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
theorem _root_.solution (t : T0) {J' : Subgroup (Bridge.Gf (Vc D i))} (hle : J' ≤ levJ R i t)
    (hidx : J'.relIndex (levJ R i t) ≠ 0) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hK : ∀ k ∈ GfC (Vc D i), GlobalTheory.Member.FinCong (Vc D i) N₀ k → fin _ k ∈ J') {N : ℕ} (hN : 0 < N) :
    ∃ (m : ℕ) (h : Fin m → GA D (Vc D i)),
      (∀ k, h k ∈ GfC (Vc D i) ∧ GlobalTheory.UnRep.SuppSplit (GlobalTheory.Member.cF D) N (finHom (Vc D i) (h k)).1) ∧
      Bridge.IsReps (Bridge.ratF (Vc D i)) J' (fun k => fin _ (h k)) ∧
      ∀ k, Finite (Bridge.stab (Bridge.ratF (Vc D i)) J' (fin _ (h k))) := by
  have hy : Bridge.IsReps (Bridge.ratF (Vc D i)) (levJ R i t) (R.B.L i t).pres.y := (R.B.L i t).pres.reps
  have hf : ∀ c, Finite (Bridge.stab (Bridge.ratF (Vc D i)) (levJ R i t) ((R.B.L i t).pres.y c)) := fun c =>
    Finite.of_equiv _ ((R.B.L i t).pres.stabI c).toEquiv
  obtain ⟨m, h, h1, h2⟩ := exists_reps_of_finiteIndex (Bridge.ratF (Vc D i)) hidx hy (fin (Vc D i))
    (fun h => h ∈ GfC (Vc D i) ∧ GlobalTheory.UnRep.SuppSplit (GlobalTheory.Member.cF D) N (finHom (Vc D i) h).1)
    (exists_split_rep (Vc D i) hN₀ hK hN)
  exact ⟨m, h, h1, h2, fun k => finite_stab_of_reps _ hle hy hf _⟩
end GlobalTheory.SplitReps
