-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KWP.raise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:13:42.016285+00:00
-- url     : https://prove2.me/submissions/b52143fa-c3af-47a2-bde2-c0431bb76f80

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_a7.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGammaPi0EqPi0Mul
import Theorems.hex_e1.hex_69.Thm_Formalism_MainNotions_UnusedSlot80_KWP_aeval_mul_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_95.hex_71.Thm_Formalism_MainNotions_UnusedSlot80_KL_aeval_mul_apply
import Theorems.hex_91.hex_6d.Thm_Formalism_MainNotions_UnusedSlot80_KL_inId_aeval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KWP
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
namespace Formalism.MainNotions.UnusedSlot80.KWP
theorem _root_.solution (hKL : KillerLevCore W) (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (hS : PsStable W) {a : ZMod n} {e : ℕ}
    {α : ℕ → ℤ} {f : W.EE} (hf : InId W a e α f) {s : ℕ} (hs : s < e) (N : ℕ) (T : Finset ℤ)
    (hT : Finset.Ico (α s) (α s + N) ⊆ T) :
    ∃ κ : ℕ, InId W a e (Function.update α s (α s + N))
      (lE W κ * Polynomial.aeval (γL W) (∏ i ∈ T, fac W e i) f) := by
  have hprod : (∏ i ∈ T, fac W e i) = (∏ i ∈ Finset.Ico (α s) (α s + N), fac W e i) *
      ∏ i ∈ T \ Finset.Ico (α s) (α s + N), fac W e i := by
    rw [mul_comm, Finset.prod_sdiff hT]
  have hg := Formalism.MainNotions.UnusedSlot80.KL.inId_aeval (W := W) hS (∏ i ∈ T \ Finset.Ico (α s) (α s + N), fac W e i) f hf
  obtain ⟨κ, hκ⟩ := ((hKL hCA e ∅).2 a α s hs _ hg).2.2 N
  exact ⟨κ, by rw [hprod, aeval_mul_apply]; exact hκ⟩
end Formalism.MainNotions.UnusedSlot80.KWP
