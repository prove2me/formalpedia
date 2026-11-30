-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.KWP.nnNF_le_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:30:31.715121+00:00
-- url     : https://prove2.me/submissions/f59de985-43f3-4f7d-8b89-e14e0488f62a

import Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_a7.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGammaPi0EqPi0Mul
import Theorems.hex_8b.hex_66.Thm_Formalism_MainNotions_UnusedSlot80_KWP_thick_le_H
import Theorems.hex_51.hex_24.Thm_Formalism_MainNotions_UnusedSlot80_KWP_G_le_H
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len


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
open Formalism.MainNotions.LocalTheoryWindows
namespace Formalism.MainNotions.UnusedSlot80.KWP
theorem _root_.solution (A : ArcP n) (hOK : A.OK) {c : ZMod n} (hc : c ∈ A.cuts) {s : ℕ} (hs : s < A.len c) :
    nnNF A (A.ty (c - (s : ZMod n))) ≤ A.Hs c (A.len c) s := by
  have hG := G_le_H A hOK c s
  cases hty : A.ty (c - (s : ZMod n)) with
  | thin => exact hG
  | up b => exact Nat.zero_le _
  | down b =>
    have h' := thick_le_H A hOK hc hs (by rw [hty]; rfl)
    rw [hty] at h'
    exact h'
end Formalism.MainNotions.UnusedSlot80.KWP
