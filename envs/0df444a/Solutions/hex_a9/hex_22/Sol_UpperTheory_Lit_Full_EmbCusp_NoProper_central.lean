-- Prove2me | solution 1 for UpperTheory.Lit.Full.EmbCusp.NoProper.central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:03.288042+00:00
-- url     : https://prove2.me/submissions/bb52ccb2-1049-4f87-8e00-d4f0654dae95

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_1d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMultiplicityProductZero
import Definitions.hex_19.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingParIndOfJacquetNontrivial
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Definitions.hex_c7.hex_7a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ExistsJacQuot
import Theorems.hex_e0.hex_08.Thm_UpperTheory_Lit_Full_EmbCusp_NoProper_sub
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_0e.hex_6c.Thm_GlobalTheory_SmGL_InductionContragredient_nonempty_equiv
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_84.hex_48.Thm_GroundTheory_Automorphic_Parabolic_Refines_refl
import Theorems.hex_65.hex_cd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_exists_sub_equiv_426eae85298d
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Full UpperTheory.Lit.Full.EmbCusp
variable {G H V Y : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
namespace UpperTheory.Lit.Full.EmbCusp
namespace NoProper
theorem _root_.solution {τ : Representation ℂ G Y} {μ : Representation ℂ G V} (hτ : τ.IsIrreducible)
    (hl : HasFiniteLength μ) (h : IsSubquotient τ μ) (hn : NoProper τ μ) (z : G) (hz : ∀ g, g * z = z * g)
    (c : ℂ) (hc : ∀ y, τ z y = c • y) (v : V) : μ z v = c • v := by
  haveI := ((hasFiniteLength_iff_wellFounded μ).1 hl).2
  have hzg : ∀ g v, μ z (μ g v) = μ g (μ z v) := fun g v => by
    rw [← Module.End.mul_apply, ← map_mul, ← hz, map_mul, Module.End.mul_apply]
  let T : V →ₗ[ℂ] V := μ z - c • LinearMap.id
  have hT : ∀ v, T v = μ z v - c • v := fun v => rfl
  have hTg : ∀ g v, T (μ g v) = μ g (T v) := fun g v => by rw [hT, hT, hzg, map_sub, map_smul]
  let R : Subrepresentation μ := ⟨LinearMap.range T, by
    rintro g _ ⟨v, rfl⟩
    exact ⟨μ g v, hTg g v⟩⟩
  let f : μ.IntertwiningMap R.toRepresentation :=
    ⟨T.rangeRestrict, fun g => LinearMap.ext fun v => Subtype.ext (hTg g v)⟩
  by_cases hR : R = ⊥
  · have h1 : T v ∈ R.toSubmodule := ⟨v, rfl⟩
    rw [hR] at h1
    exact sub_eq_zero.1 h1
  exfalso
  refine hn _ _ f T.surjective_rangeRestrict (fun hi => ?_) (hn.sub hτ h R hR)
  obtain ⟨X, hX, -⟩ := (eq_bot_or_exists_atom_le R).resolve_left hR
  obtain ⟨a⟩ := GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap.exists_sub_equiv X ⊥ rfl (.refl _)
  have hXi : X.toRepresentation.IsIrreducible :=
    GlobalTheory.Parabolic.isIrreducible_of_equiv a.symm (isIrreducible_subQuot hX.bot_covBy)
  obtain ⟨b⟩ := (hn.sub hτ h X hX.1).nonempty_equiv hτ hXi
  haveI := nontrivial_of_irreducible hXi
  obtain ⟨x, hx⟩ := exists_ne (0 : X.toSubmodule)
  have h1 : b.toLinearEquiv (X.toRepresentation z x) = τ z (b.toLinearEquiv x) :=
    Representation.IntertwiningMap.isIntertwining _ _ b.toIntertwiningMap z x
  rw [hc, ← map_smul] at h1
  have h2 : μ z x = c • (x : V) := congrArg Subtype.val (b.toLinearEquiv.injective h1)
  refine hx (Subtype.ext ((injective_iff_map_eq_zero _).1 hi x (Subtype.ext ?_)))
  exact sub_eq_zero.2 h2
end NoProper
end UpperTheory.Lit.Full.EmbCusp
