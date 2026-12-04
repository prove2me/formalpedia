-- Prove2me | solution 1 for Formalism.IndefR.U2.good_inf_eigSum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:17:57.823401+00:00
-- url     : https://prove2.me/submissions/00ecc07c-eb9d-4792-870f-278039092b25

import Mathlib
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_55.hex_0e.Thm_Formalism_IndefR_U2_mem_eigPart
import Theorems.hex_b8.hex_75.Thm_Formalism_L2_Col_mem_eigAt_of_forall_apply
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.U2
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col Formalism.IndefR.Cx Formalism.IndefR.CxPass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
namespace Formalism.IndefR.U2
theorem _root_.solution {I A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    {op : I → Module.End ℂ A} (hc : Formalism.L2.Col.PairComm op) {good : Submodule ℂ A} {Ix : Set (I → ℂ)}
    (hD : OrthDecomp op good Ix) (S : (I → ℂ) → Prop) :
    good ⊓ Formalism.L2.Col.eigSum op S ≤ ⨆ c ∈ {c | c ∈ Ix ∧ S c}, eigPart op c ⊓ good := by
  rintro x ⟨hxg, hxS⟩
  have hpart : ∀ (T : (I → ℂ) → Prop) c, T c → eigPart op c ⊓ good ≤ Formalism.L2.Col.eigSum op T :=
    fun T c hc' y hy => Formalism.L2.Col.eigAt_le_eigSum hc' (Formalism.L2.Col.mem_eigAt_of_forall_apply (mem_eigPart.mp hy.1))
  have hL : (⨆ c ∈ {c | c ∈ Ix ∧ S c}, eigPart op c ⊓ good) ≤ Formalism.L2.Col.eigSum op S :=
    iSup₂_le fun c hc' => hpart S c hc'.2
  have hM : (⨆ c ∈ {c | c ∈ Ix ∧ ¬ S c}, eigPart op c ⊓ good) ≤ Formalism.L2.Col.eigSum op (fun c => ¬ S c) :=
    iSup₂_le fun c hc' => hpart _ c hc'.2
  have hsplit : good ≤ (⨆ c ∈ {c | c ∈ Ix ∧ S c}, eigPart op c ⊓ good) ⊔
      (⨆ c ∈ {c | c ∈ Ix ∧ ¬ S c}, eigPart op c ⊓ good) := by
    refine hD.span.trans (iSup₂_le fun c hc' => ?_)
    by_cases h : S c
    · exact le_sup_of_le_left
        (le_iSup₂_of_le (f := fun c (_ : c ∈ {c | c ∈ Ix ∧ S c}) => eigPart op c ⊓ good) c ⟨hc', h⟩ le_rfl)
    · exact le_sup_of_le_right
        (le_iSup₂_of_le (f := fun c (_ : c ∈ {c | c ∈ Ix ∧ ¬ S c}) => eigPart op c ⊓ good) c ⟨hc', h⟩ le_rfl)
  obtain ⟨l, hl, m, hm, rfl⟩ := Submodule.mem_sup.mp (hsplit hxg)
  have hm1 : m ∈ Formalism.L2.Col.eigSum op S := by
    have e : m = (l + m) - l := by abel
    rw [e]; exact Submodule.sub_mem _ hxS (hL hl)
  have hdis := Formalism.L2.Col.disjoint_eigSum hc (C := S) (C' := fun c => ¬ S c) (fun c h h' => h' h)
  have hm0 : m = 0 := (Submodule.disjoint_def.mp hdis) m hm1 (hM hm)
  rw [hm0, add_zero]; exact hl
end Formalism.IndefR.U2
