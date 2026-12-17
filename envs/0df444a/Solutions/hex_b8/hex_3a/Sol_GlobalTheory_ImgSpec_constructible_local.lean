-- Prove2me | solution 1 for GlobalTheory.ImgSpec.constructible_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:46:05.275488+00:00
-- url     : https://prove2.me/submissions/734f050a-b57c-4cca-add5-ef984be8372b

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_23.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperSpecializationLocallyLifts
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_7d.hex_08.Thm_GlobalTheory_GenericFreeness_IsBasisAway_union
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ab.hex_ea.Thm_GlobalTheory_SS_Smoothening_Cov_union
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Matrix Topology
open Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CubeFib GlobalTheory.LieMet GlobalTheory.LieHt GlobalTheory.LocM.Frm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.Toroidal GlobalTheory.HeightParts GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.BdFib
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ImgSpec
namespace GlobalTheory.ImgSpec
theorem _root_.solution {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : Topology.IsConstructible C) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ((∀ z ∈ U, x₀ ⤳ z → z ∈ C) ∨ (∀ z ∈ U, x₀ ⤳ z → z ∉ C)) := by
  induction hC using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hUo _ =>
    by_cases hx₀ : x₀ ∈ U
    · exact ⟨U, hUo, hx₀, Or.inl fun z hz _ => hz⟩
    · exact ⟨Set.univ, isOpen_univ, trivial, Or.inr fun z _ hs hz => hx₀ (hs.mem_open hUo hz)⟩
  | union s _ t _ hs ht =>
    obtain ⟨U₁, o₁, m₁, h₁⟩ := hs
    obtain ⟨U₂, o₂, m₂, h₂⟩ := ht
    refine ⟨U₁ ∩ U₂, o₁.inter o₂, ⟨m₁, m₂⟩, ?_⟩
    rcases h₁ with h₁ | h₁
    · exact Or.inl fun z hz hs => Or.inl (h₁ z hz.1 hs)
    rcases h₂ with h₂ | h₂
    · exact Or.inl fun z hz hs => Or.inr (h₂ z hz.2 hs)
    · exact Or.inr fun z hz hs hm => hm.elim (h₁ z hz.1 hs) (h₂ z hz.2 hs)
  | compl s _ hs =>
    obtain ⟨U, o, m, h⟩ := hs
    exact ⟨U, o, m, h.symm.imp (fun h z hz hs => h z hz hs) (fun h z hz hs hm => hm (h z hz hs))⟩
end GlobalTheory.ImgSpec
