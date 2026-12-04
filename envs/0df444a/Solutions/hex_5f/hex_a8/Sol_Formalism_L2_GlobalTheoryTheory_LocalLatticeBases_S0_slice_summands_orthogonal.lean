-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.slice_summands_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:02:12.116886+00:00
-- url     : https://prove2.me/submissions/476186c6-16e7-4168-af89-fdee85f41fd3

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_e9.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeRamifiedInducedPrimeField
import Theorems.hex_24.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_group_rep_transport_value
import Theorems.hex_22.hex_0e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_t2sRep_ac
import Theorems.hex_a8.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_group_action_injective
import Theorems.hex_c6.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_group_rep_majorant_isometry
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable (D : D7) (u : D.what₂.Word)
open Classical Formalism.L2.Forms
variable {D u}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (hO : MetricOrthogonalClasses D u) (hI : DiamondIsometry D u) (Tf : Forms0 D u)
    (hE : DiamondElementsExist Tf) :
    ∀ v g h (x y : t2sW Tf hE), majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v
        (t2sRho Tf hE g (x : ((D.fm u).lat 0).V)) (t2sRho Tf hE h (y : ((D.fm u).lat 0).V)) =
      if g = h then majAt ((D.fm u).lat 0).b ((D.fm u).lat 0).X v (x : ((D.fm u).lat 0).V) (y : ((D.fm u).lat 0).V)
      else 0 := by
  intro v g h x y
  split_ifs with hgh
  · subst hgh
    exact group_rep_majorant_isometry hI Tf hE g v _ _
  · apply hO
    intro c
    by_contra hc
    push_neg at hc
    obtain ⟨hx, hy⟩ := hc
    have key : ∀ (k : ∀ w, t2sG D u w) (z : t2sW Tf hE),
        (D.fm u).emb 0 (t2sRho Tf hE k (z : ((D.fm u).lat 0).V)) c ≠ 0 →
          t2sAc Tf hE k c = t2sRep Tf hE c := by
      intro k z hz
      obtain ⟨e, he⟩ := group_rep_transport_value Tf hE k c
      rw [he] at hz
      have h1 : (D.fm u).emb 0 (z : ((D.fm u).lat 0).V) (t2sAc Tf hE k c) ≠ 0 := fun h0 =>
        hz (by rw [h0, map_zero])
      have h2 : t2sRep Tf hE (t2sAc Tf hE k c) = t2sAc Tf hE k c := by
        by_contra hne
        exact h1 (z.2 _ hne)
      rw [← h2, t2sRep_ac]
    exact hgh (group_action_injective Tf hE hS ((key g x hx).trans (key h y hy).symm))
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
