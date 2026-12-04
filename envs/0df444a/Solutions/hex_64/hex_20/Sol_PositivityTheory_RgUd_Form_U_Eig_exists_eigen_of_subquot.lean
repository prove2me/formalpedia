-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Eig.exists_eigen_of_subquot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:03.391632+00:00
-- url     : https://prove2.me/submissions/81411f9f-51b3-43cc-8297-3874a9a6d426

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_9b.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_DerFin
import Definitions.hex_5f.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ComapTwKer
import Definitions.hex_e7.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfFiniteLengthSubquotients
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_54.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFixedPiTensor
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_7f.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SubquotientEigenvectors_ExistsEigenOfSubquot
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Eig
namespace PositivityTheory.RgUd.Form.U.Eig
theorem _root_.solution {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (Z : G) (c : ℂ) (hσ : ∀ w, σ Z w = c • w)
    (S : Subrepresentation ρ) (f : S.toRepresentation.IntertwiningMap σ) (s : S.toSubmodule) (hs : f s ≠ 0)
    (F : Submodule ℂ V) (hfin : FiniteDimensional ℂ F) (hF : ∀ x ∈ F, ρ Z x ∈ F) (hsF : (s : V) ∈ F) :
    ∃ x : V, x ≠ 0 ∧ ρ Z x = c • x := by
  let U : Submodule ℂ V := F ⊓ S.toSubmodule
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le inf_le_left
  let E : V →ₗ[ℂ] V := ρ Z - c • LinearMap.id
  have hEU : ∀ x ∈ U, E x ∈ U := by
    intro x hx
    obtain ⟨hxF, hxS⟩ := Submodule.mem_inf.1 hx
    exact Submodule.mem_inf.2 ⟨Submodule.sub_mem _ (hF x hxF) (Submodule.smul_mem _ _ hxF),
      Submodule.sub_mem _ (S.apply_mem_toSubmodule _ hxS) (Submodule.smul_mem _ _ hxS)⟩
  let E' : U →ₗ[ℂ] U := E.restrict hEU
  have hsU : (s : V) ∈ U := Submodule.mem_inf.2 ⟨hsF, s.2⟩
  have hns : ¬ Function.Surjective E' := by
    intro hsur
    obtain ⟨y, hy⟩ := hsur ⟨_, hsU⟩
    have hyS : (y : V) ∈ S.toSubmodule := (Submodule.mem_inf.1 y.2).2
    have hEy : E y = (s : V) := congrArg Subtype.val hy
    have hs' : s = S.toRepresentation Z ⟨y, hyS⟩ - c • ⟨y, hyS⟩ := by
      apply Subtype.ext
      rw [← hEy]
      rfl
    apply hs
    rw [hs', map_sub, map_smul, Representation.IntertwiningMap.isIntertwining, hσ, sub_self]
  have hni : LinearMap.ker E' ≠ ⊥ := fun h =>
    hns (LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 h))
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hni
  refine ⟨(x : V), fun h => hx0 (Subtype.ext h), ?_⟩
  have hEx : ρ Z x - c • (x : V) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hx)
  exact sub_eq_zero.1 hEx
end PositivityTheory.RgUd.Form.U.Eig
