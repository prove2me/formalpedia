-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StabForm.mir_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:53:11.949231+00:00
-- url     : https://prove2.me/submissions/b961d031-911c-4df9-8ec7-5d4577cff868

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_9e.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenKerDerChar
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
import Definitions.hex_bc.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivativeStatement
import Definitions.hex_88.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistedKernelTopStatement
import Definitions.hex_76.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeZeroWhittakerKernelStatement
import Definitions.hex_c6.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernelStatement
import Definitions.hex_77.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsGeneric
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_9f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerCharEqOneOfMemUnipRad
import Definitions.hex_85.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairIterPhiMir
import Definitions.hex_97.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingMirabolicSmooth
import Definitions.hex_fe.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativePreservesSubquotient
import Definitions.hex_db.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivariantFunctionalsEqDualAnnihilator
import Definitions.hex_df.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedEqFixedVectors
import Definitions.hex_4e.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipBEqUnipotent
import Definitions.hex_61.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalInvTranspose
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspProdCharTransport
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_ee.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelCharacterAtConjugateSplitPlace
import Definitions.hex_94.hex_3b.Def_GroundTheory_AutomorphicForms_ContragredientTranspose
import Definitions.hex_62.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFilterSuperdiag
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_ca.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMirabolicInvariantPairingScalar
import Theorems.hex_b1.hex_18.Thm_GlobalTheory_CompanionTheory_StabForm_isSmooth_subRep
import Theorems.hex_59.hex_ff.Thm_GlobalTheory_CompanionTheory_StabForm_isSmooth_quotRep
import Theorems.hex_68.hex_84.Thm_GlobalTheory_CompanionTheory_StabForm_mir_reflect
import Theorems.hex_ee.hex_1e.Thm_GlobalTheory_CompanionTheory_StabForm_twKer_ne_top_of_low
import Theorems.hex_80.hex_7a.Thm_GlobalTheory_CompanionTheory_StabForm_whit_line
import Theorems.hex_25.hex_9e.Thm_GlobalTheory_CompanionTheory_StabForm_low_top
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_58.hex_40.Thm_GlobalTheory_CompanionTheory_BZCuspPair_isSmooth_resM
import Theorems.hex_b4.hex_be.Thm_GlobalTheory_CompanionTheory_BZDeriv_isSmooth_resM
import Theorems.hex_cb.hex_79.Thm_GlobalTheory_CompanionTheory_BZMirSub_isSmooth_resM
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e1.hex_d2.Thm_GlobalTheory_LocGL_exists_continuous_addChar_ne_one
import Theorems.hex_25.hex_05.Thm_GroundTheory_Automorphic_HeckeAlgebra_isSmooth_quotRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StabForm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.StabForm
theorem _root_.solution (m : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin (m + 1)) k) V)
    (hcu : IsCuspidal π) (hi : π.IsIrreducible) (S : Submodule ℂ V)
    (hS : ∀ (p : Mir k m), ∀ v ∈ S, (mres π) p v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  obtain ⟨ψ, hc, h1⟩ := GlobalTheory.LocGL.exists_continuous_addChar_ne_one k
  by_contra hne
  push_neg at hne
  obtain ⟨hb, ht⟩ := hne
  have hT : IsSmooth (mres π) := GlobalTheory.CompanionTheory.BZCuspPair.isSmooth_resM hcu.1
  obtain ⟨-, hline⟩ := whit_line ψ hc h1 m π hcu hi
  have hlow := low_top ψ m π hcu
  have hSn : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 hb
  have hrefl : ∀ n, ∀ x : S, (x : V) ∈ twKer (mres π) (derUnipM k m n) (derCharM k ψ m n) →
      x ∈ twKer (subRep (mres π) S hS) (derUnipM k m n) (derCharM k ψ m n) := fun n x hx =>
    mir_reflect ψ hc m n _ (mres π) (isSmooth_subRep _ S hS hT) hT S.subtype Subtype.val_injective
      (fun g v => rfl) x hx
  have h₁ := twKer_ne_top_of_low ψ hc h1 m (subRep (mres π) S hS) (isSmooth_subRep _ S hS hT) hSn
    (fun n hn hnm => by
      rw [eq_top_iff]
      intro x _
      exact hrefl n x (by rw [hlow n hn hnm]; trivial))
  obtain ⟨s, hs⟩ := SetLike.exists_not_mem_of_ne_top _ h₁ rfl
  have hs' : (s : V) ∉ twKer (mres π) (derUnipM k m 0) (derCharM k ψ m 0) := fun h => hs (hrefl 0 s h)
  have hQn : Nontrivial (V ⧸ S) := Submodule.Quotient.nontrivial_iff.2 ht
  have hmap : ∀ n, ∀ x ∈ twKer (mres π) (derUnipM k m n) (derCharM k ψ m n),
      S.mkQ x ∈ twKer (quotRep (mres π) S hS) (derUnipM k m n) (derCharM k ψ m n) := fun n x hx =>
    twKer_le_comap_of (mres π) (quotRep (mres π) S hS) _ _ S.mkQ (fun g v => rfl) hx
  have h₂ := twKer_ne_top_of_low ψ hc h1 m (quotRep (mres π) S hS) (isSmooth_quotRep _ S hS hT) hQn
    (fun n hn hnm => by
      rw [eq_top_iff]
      rintro x -
      obtain ⟨w, rfl⟩ := S.mkQ_surjective x
      exact hmap n w (by rw [hlow n hn hnm]; trivial))
  apply h₂
  rw [eq_top_iff]
  rintro x -
  obtain ⟨w, rfl⟩ := S.mkQ_surjective x
  obtain ⟨c, hcw⟩ := hline s w hs'
  have e : S.mkQ w = S.mkQ (w - c • (s : V)) := by
    rw [map_sub, map_smul]
    have : S.mkQ (s : V) = 0 := (Submodule.Quotient.mk_eq_zero S).2 s.2
    rw [this, smul_zero, sub_zero]
  rw [e]
  exact hmap 0 _ hcw
end GlobalTheory.CompanionTheory.StabForm
