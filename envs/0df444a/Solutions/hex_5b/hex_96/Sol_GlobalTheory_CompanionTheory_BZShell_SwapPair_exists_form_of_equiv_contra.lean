-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZShell.SwapPair.exists_form_of_equiv_contra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:53:02.847129+00:00
-- url     : https://prove2.me/submissions/1fcaf05b-6134-4dda-9ec7-126b8f8c6ecd

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_e8.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingSegmentProduct
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_37.hex_92.Thm_GlobalTheory_SqIntUnit_compactOpen_basis
import Theorems.hex_b4.hex_e6.Thm_GlobalTheory_ThetaLiftGL_compactOpen_basis
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.BZSegComm GlobalTheory.CompanionTheory.BZShell
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.BZShell.SwapPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.BZShell.SwapPair
theorem _root_.solution {N : ℕ} (A : Representation ℂ (GL (Fin N) k) V) (hs : IsSmooth A)
    (C : Representation ℂ (GL (Fin N) k) W) (E : C.Equiv (contra A)) :
    ∃ B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ, (∀ g v v', B (A g v) (C g v') = B v v') ∧ ∀ v, v ≠ 0 → ∃ v', B v v' ≠ 0 := by
  let B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ := LinearMap.flip ((smoothPart A.dual).subtype ∘ₗ E.toLinearEquiv.toLinearMap)
  have hB : ∀ v v', B v v' = ((E.toLinearEquiv v' : smoothPart A.dual) : Module.Dual ℂ V) v := fun _ _ => rfl
  refine ⟨B, fun g v v' => ?_, fun v hv => ?_⟩
  · have hE : E.toLinearEquiv (C g v') = contra A g (E.toLinearEquiv v') :=
      E.toIntertwiningMap.isIntertwining _ _ g v'
    rw [hB, hB, hE, contra_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  · obtain ⟨l, hl⟩ := GlobalTheory.ContraRefl.exists_smooth_form_ne hs (GlobalTheory.SqIntUnit.compactOpen_basis k N) hv
    refine ⟨E.toLinearEquiv.symm l, ?_⟩
    rw [hB, LinearEquiv.apply_symm_apply]
    exact hl
end GlobalTheory.CompanionTheory.BZShell.SwapPair
