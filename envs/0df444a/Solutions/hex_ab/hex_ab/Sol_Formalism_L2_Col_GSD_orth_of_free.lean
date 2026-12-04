-- Prove2me | solution 1 for Formalism.L2.Col.GSD.orth_of_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T12:10:00.405578+00:00
-- url     : https://prove2.me/submissions/8a7a6125-f0ba-48ad-baa7-558e71a29cc1

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Theorems.hex_9e.hex_e6.Thm_Formalism_L2_Col_hlat_orth_sum
import Theorems.hex_aa.hex_36.Thm_Formalism_L2_Col_GSD_extZ_injective
import Theorems.hex_3d.hex_af.Thm_Formalism_L2_Col_GSD_ipAt_extZ
import Theorems.hex_f5.hex_3b.Thm_Formalism_L2_Col_GSD_iSup_extL
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_5f.hex_c6.Thm_Formalism_L2_Col_GSD_PosH_frameOK
import Theorems.hex_15.hex_e8.Thm_Formalism_L2_Col_GSD_Rat_maj_eq
import Theorems.hex_11.hex_f1.Thm_Formalism_L2_Col_GSD_Rat_posH
import Theorems.hex_41.hex_91.Thm_Formalism_L2_Col_GSD_finrank_free
import Theorems.hex_80.hex_e5.Thm_Formalism_L2_Col_GSD_intDel_isLattice
import Theorems.hex_e6.hex_9f.Thm_Formalism_L2_Col_GSD_valH_spec
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_3a.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_emb_numbers
import Theorems.hex_b5.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_normAt_eq_sqrt
import Theorems.hex_9f.hex_03.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_rkK_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}
namespace Formalism.L2.Col
namespace GSD
theorem _root_.solution (h : S.Ok) (hf : S.Free) [Nontrivial S.V] [Nonempty S.Cl] (R : S.Rat) (hD : ∀ d, Submodule.IsLattice K (S.Del d)) :
    S.OrthMean h ∧ S.OrthMax h := by
  classical
  let _ : Fintype S.Cl := h.fintypeCl
  have hfin : Module.Finite K S.V := Module.Finite.of_basis S.bV
  have hA : FrameOK (S.toH h S.intDel) := (R.posH h).frameOK _
  have hmaj : ∀ v (φ ψ : S.EqFun), majAt (S.toH h S.intDel).b (S.toH h S.intDel).X v φ ψ = S.ipAt h v φ ψ :=
    fun v φ ψ => R.maj_eq h v φ ψ
  have hnorm : ∀ c v (x : S.V), normAt (S.valH (S.outSec.rep c)).b (S.valH (S.outSec.rep c)).X v x =
      normAt (S.toH h S.intDel).b (S.toH h S.intDel).X v (S.extZ h hf c x) := by
    intro c v x
    rw [(GSD.valH_spec R (S.outSec.rep c)).2.2 v x, normAt_eq_sqrt, hmaj, S.ipAt_extZ h hf, if_pos rfl]
  have hnum := fun c => (emb_numbers K (S.valH (S.outSec.rep c)) (S.toH h S.intDel) (S.extZ h hf c) hA
    (S.extZ_injective h hf c) (hnorm c)).2 (S.Del (S.outSec.rep c))
  have hrk : ∀ c, Formalism.HN.rkK (S.extL h hf c) = finrank K S.V := by
    intro c
    unfold GSD.extL
    rw [rkK_map _ (S.extZ_injective h hf c)]
    unfold Formalism.HN.rkK
    rw [(hD _).span_eq_top, finrank_top]
  have hr : 0 < finrank K S.V := Module.finrank_pos
  have hne : ∀ c, S.extL h hf c ≠ ⊥ := by
    intro c h0
    have h1 := hrk c
    rw [h0] at h1
    have h2 : Formalism.HN.rkK (⊥ : Submodule (𝓞 K) S.EqFun) = 0 := by
      unfold Formalism.HN.rkK
      rw [Submodule.bot_coe, Submodule.span_zero_singleton, finrank_bot]
    omega
  have hrkT : Formalism.HN.rkK (⨆ c, S.extL h hf c) = Fintype.card S.Cl * finrank K S.V := by
    rw [S.iSup_extL h hf]
    unfold Formalism.HN.rkK
    rw [(S.intDel_isLattice h hD).span_eq_top, finrank_top, S.finrank_free h hf, Nat.card_eq_fintype_card]
  have key := hlat_orth_sum (A := S.toH h S.intDel) (S.extL h hf) hA (fun c => (hD _).fg.map _) hne
    (by
      intro c c' hcc x hx y hy v
      obtain ⟨x', -, rfl⟩ := hx
      obtain ⟨y', -, rfl⟩ := hy
      exact (hmaj v _ _).trans ((S.ipAt_extZ h hf v c c' x' y').trans (if_neg hcc)))
    (finrank K S.V) hr hrk hrkT
  rw [S.iSup_extL h hf] at key
  constructor
  · refine key.1.trans ?_
    congr 1
    funext c
    exact (((hnum c).2 (hD _).fg).1).symm
  · obtain ⟨c, hc⟩ := key.2
    exact ⟨c, hc.trans (le_of_eq (((hnum c).2 (hD _).fg).2.1).symm)⟩
end GSD
end Formalism.L2.Col
