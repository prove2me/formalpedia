-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Shift.shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:35:22.967495+00:00
-- url     : https://prove2.me/submissions/e3df02b8-583b-4bfb-84ae-f2eb6f8f687e

import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_d7.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PushforwardIdealPowerShiftStatement
import Definitions.hex_41.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeOfAffineCoverStatement
import Definitions.hex_cf.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSectionIdealPowerStatement
import Definitions.hex_3f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPushforwardCoherentStatement
import Definitions.hex_76.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSectionsStatement
import Definitions.hex_ff.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSectionsStatement
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_78.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSectionsStatement
import Definitions.hex_3c.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperPullbackSystemQuasicoherent
import Theorems.hex_d0.hex_e8.Thm_GlobalTheory_CompanionTheory_GE_Shift_local_shift
import Theorems.hex_52.hex_7e.Thm_GlobalTheory_CompanionTheory_GE_closedSys_pow
import Theorems.hex_b1.hex_e5.Thm_GlobalTheory_T_proper_pushforward_coherent
import Theorems.hex_4e.hex_0a.Thm_GlobalTheory_T_quasicoherent_sup_sections
import Theorems.hex_87.hex_f4.Thm_GlobalTheory_T_subobject_le_iff_affine_sections
import Theorems.hex_a9.hex_4f.Thm_GlobalTheory_T_subobject_le_of_affine_cover
import Theorems.hex_6b.hex_9c.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_cokernel
import Theorems.hex_2a.hex_50.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Shift
namespace GlobalTheory.CompanionTheory.GE.Shift
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X Z : Scheme.{0}} [X.Over (Spec (.of A))] [Z.Over (Spec (.of A))] [IsLocallyNoetherian X] [CompactSpace X] (φ : Z ⟶ X), IsProper φ → φ ≫ (X ↘ Spec (.of A)) = (Z ↘ Spec (.of A)) → ∀ {E : X.Modules}, IsCoherent E → ∀ {S : ℕ → Subobject E}, ClosedSys I E S → ∀ (B : Subobject ((Scheme.Modules.pullback φ).obj E)), (B : Z.Modules).IsQuasicoherent → (∀ e, B ⊔ powSub I _ (e + 1) = pullSys I φ E S e) → ∃ c : ℕ, ∀ e, S (e + c) ≤ adjKer φ B ⊔ powSub I E (e + 1) := by
  intro A _ _ I X Z _ _ _ _ φ hφ hc E hE S hS B hB hBS
  haveI := hE.1
  have hG : IsCoherent (cokernel B.arrow) := isCoherent_cokernel B.arrow (isCoherent_pullback φ hE)
  have hP := GlobalTheory.T.proper_pushforward_coherent φ hφ hG
  haveI := hP.1
  have hK : (adjKer φ B : X.Modules).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (kernelSubobjectIso (adjMap φ B)).symm (isQuasicoherent_kernel _)
  have hloc : ∀ V : X.affineOpens, ∃ c : ℕ,
      ∀ e, secs (S (e + c)) (V : X.Opens) ⊆ secs (adjKer φ B ⊔ powSub I E (e + 1)) (V : X.Opens) :=
    fun V => local_shift I φ hφ hc hE S B hB hBS hK V V.2
  choose c hc' using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens => (U.1 : Set X))
    (fun U => U.1.isOpen) (fun x _ => by
      obtain ⟨U, hU, hx, -⟩ :=
        exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
      exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hx⟩)
  have anti : Antitone S :=
    antitone_nat_of_succ_le fun n => le_of_le_of_eq le_sup_left (hS.succ n).symm
  refine ⟨t.sup c, fun e => ?_⟩
  have hsupq := (GlobalTheory.T.quasicoherent_sup_sections hE.1 (adjKer φ B) (powSub I E (e + 1)) hK
    ((closedSys_pow I E).qcoh e)).1
  refine GlobalTheory.T.subobject_le_of_affine_cover (S (e + t.sup c)) _ (hS.qcoh _) hsupq (fun i : t => (i.1.1 : X.Opens))
    (fun i => i.1.2) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hU⟩, hxU⟩
  · intro i
    refine subset_trans ?_ (hc' i.1 e)
    exact (GlobalTheory.T.subobject_le_iff_affine_sections _ _).1 (anti (Nat.add_le_add_left (Finset.le_sup i.2) e)) i.1
end GlobalTheory.CompanionTheory.GE.Shift
