-- Prove2me | solution 1 for GlobalTheory.PushGenRank.genRank_pushforward_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:21:29.880224+00:00
-- url     : https://prove2.me/submissions/ca2f47c8-05b3-4efe-8959-b1c81a0cb929

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_34.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenFiniteCompDegreeMul
import Definitions.hex_2f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPreimageGenericStatement
import Definitions.hex_07.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRankPushforwardStatement
import Definitions.hex_f0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenRankPushforwardAmpleTwist
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_PushGenRank_isIso_stalkSpecializes
import Theorems.hex_ac.hex_09.Thm_GlobalTheory_PushGenRank_isClosedMap_of_surface
import Theorems.hex_e4.hex_b0.Thm_GlobalTheory_GenFiniteComp_apply_genericPoint
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_GenFiniteComp_finrank_comp
import Theorems.hex_f3.hex_d6.Thm_GlobalTheory_GenFiniteComp_isField_stalk_apply
import Theorems.hex_8f.hex_57.Thm_GlobalTheory_T_generic_point_preimage_generic
import Theorems.hex_9b.hex_c6.Thm_GlobalTheory_T_generic_rank_pushforward
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_a1.hex_1a.Thm_GlobalTheory_VB_isVB_structureModule
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PushGenRank
namespace GlobalTheory.PushGenRank
theorem _root_.solution : ∀ (k : Type) [Field k] (T T' : Scheme.{0}) [Algebra k Γ(T, ⊤)] [Algebra k Γ(T', ⊤)] [IsIntegral T] [IsIntegral T'], IsProjSurface k T → IsProjSurface k T' → ∀ (ρ : T' ⟶ T), ρ ≫ strHom k T = strHom k T' → ∀ (d : ℕ), IsGenFinite ρ d → ∀ (M : LB T'), M.IsLB → genRank ((Scheme.Modules.pushforward ρ).obj (twist (structureModule T') M)) = d := by
  intro k _ T T' _ _ _ _ hT hT' ρ hρ d hG M hM
  haveI := hG.isDominant
  have hg := GlobalTheory.GenFiniteComp.apply_genericPoint ρ
  have hcl := isClosedMap_of_surface k T T' hT hT' ρ hρ
  have hfib := GlobalTheory.T.generic_point_preimage_generic T T' ρ d hG
  have hnbhd : ∀ V : T'.Opens, genericPoint T' ∈ V →
      ∃ U : T.Opens, genericPoint T ∈ U ∧ ρ ⁻¹ᵁ U ≤ V := by
    intro V hV
    have hZ := hcl _ V.isOpen.isClosed_compl
    refine ⟨⟨_, hZ.isOpen_compl⟩, ?_, ?_⟩
    · rintro ⟨x, hx, hxη⟩
      exact hx ((hfib x hxη) ▸ hV)
    · intro y hy
      by_contra hyV
      exact hy ⟨y, hyV, rfl⟩
  have hs : ρ (genericPoint T') ⤳ genericPoint T := by rw [hg]
  rw [GlobalTheory.T.generic_rank_pushforward T T' ρ hs hnbhd, ((isVB_structureModule T').twist hM).genRank_eq, mul_one]
  haveI := isIso_stalkSpecializes hs hg
  have key := GlobalTheory.GenFiniteComp.finrank_comp (T.presheaf.stalkSpecializes hs)
    (ρ.stalkMap (genericPoint T')) (Field.toIsField T.functionField)
    (GlobalTheory.GenFiniteComp.isField_stalk_apply ρ)
  refine key.trans ?_
  rw [hG.finrank_eq]
  refine (congrArg (· * d) ?_).trans (one_mul d)
  letI := (T.presheaf.stalkSpecializes hs).hom.toAlgebra
  exact Module.finrank_of_bijective_algebraMap
    (ConcreteCategory.bijective_of_isIso (T.presheaf.stalkSpecializes hs))
end GlobalTheory.PushGenRank
