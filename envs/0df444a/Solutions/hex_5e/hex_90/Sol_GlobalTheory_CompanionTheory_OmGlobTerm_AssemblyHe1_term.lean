-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OmGlobTerm.AssemblyHe1.term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:45:36.726147+00:00
-- url     : https://prove2.me/submissions/f3947ba2-9718-42aa-91d6-66f96f7a2aaf

import Mathlib
import Definitions.hex_6e.hex_a3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_FV
import Definitions.hex_10.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HdgAffIso
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_98.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapMPull
import Definitions.hex_6f.hex_93.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CoverRefinementHodge_TermAff
import Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
import Definitions.hex_2f.hex_15.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_AffineOpenCaps_GlobTerm
import Theorems.hex_f6.hex_ec.Thm_GlobalTheory_CompanionTheory_OmGlobTerm_AssemblyHe1_capO_isAffineOpen
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_94.hex_41.Thm_GlobalTheory_CompanionTheory_GrCech_inU_mono
import Theorems.hex_fc.hex_e0.Thm_GlobalTheory_CompanionTheory_GrVB_inU_mono
import Theorems.hex_22.hex_72.Thm_GlobalTheory_CompanionTheory_OmGlobTerm_capM_pull
import Theorems.hex_b4.hex_34.Thm_GlobalTheory_CompanionTheory_OmGlobTerm_capM_res
import Theorems.hex_e8.hex_c4.Thm_GlobalTheory_CompanionTheory_OmGlobTerm_ks_pull
import Theorems.hex_04.hex_e8.Thm_GlobalTheory_CompanionTheory_OmGlobTerm_morU_id
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_ed.hex_38.Thm_GlobalTheory_HodgeCoh_formPull_id
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Glob GlobalTheory.CompanionTheory.CechSerre
universe w
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OmGlobTerm GlobalTheory.CompanionTheory.OmGlobTerm.AssemblyHe1
namespace GlobalTheory.CompanionTheory.OmGlobTerm.AssemblyHe1
theorem _root_.solution : ∀ (K : Type) [Field K] [CharZero K],
    ∃ t : ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q] (U : Cov q) (a n : ℕ) (i : Fin (n + 1) → U.ι),
      HU (Fk q U a) (capT (Vk q U a) i) a ≃ₗ[K] OmU q (capO U.U i) a,
    (∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q] (U : Cov q) (a m n : ℕ) (i : Fin (n + 1) → U.ι)
      (θ : Fin (m + 1) → Fin (n + 1)) (x : HU (Fk q U a) (capT (Vk q U a) (i ∘ θ)) a),
      t q U a n i ((resU (Fk q U a) (U := capT (Vk q U a) (i ∘ θ)) (V := capT (Vk q U a) i) fun T hT k => hT (θ k)).pull a x) =
        formRes q (capO_comp U.U i θ) a (t q U a m (i ∘ θ) x)) ∧
    ∀ {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (p : Y ⟶ Spec (CommRingCat.of K)) [Smooth q] [Smooth p]
      (u : X ⟶ Y) (hu : u ≫ p = q) (U : Cov q) (W : Cov p) (τ : U.ι → W.ι)
      (hτ : ∀ n (i : Fin (n + 1) → U.ι), capO U.U i ≤ u ⁻¹ᵁ capO W.U (τ ∘ i)) (a : ℕ)
      (hG : ∀ T, KC q U a T → KC p W a ((pullM u hu a).G.obj T)) (n : ℕ) (i : Fin (n + 1) → U.ι)
      (hG' : ∀ T, capT (Vk q U a) i T →
        capT (Vk p W a) (τ ∘ i) ((morU (pullM u hu a) (U := KC p W a) (U' := KC q U a) hG).G.obj T))
      (x : HU (Fk p W a) (capT (Vk p W a) (τ ∘ i)) a),
      t q U a n i ((morU (morU (pullM u hu a) (U := KC p W a) (U' := KC q U a) hG) (U := capT (Vk p W a) (τ ∘ i))
        (U' := capT (Vk q U a) i) hG').pull a x) =
        formRes q (hτ n i) a (formPull hu (capO W.U (τ ∘ i)) a (t p W a n (τ ∘ i) x)) := by
  intro K _ _
  obtain ⟨t0, h0⟩ := CrystallineSemistableComparison.Om.Nt2.TermAff.term_aff K
  refine ⟨fun {X} q _ U a n i => (capEquiv q U a n i).trans (t0 q (capO U.U i) (capO_isAffineOpen q U i) a), ?_, ?_⟩
  · intro X q _ U a m n i θ x
    have hle : KS q (a + 1) {capO U.U i} ≤ KS q (a + 1) {capO U.U (i ∘ θ)} := by
      rintro T ⟨h1, V', rfl, h2⟩
      exact ⟨h1, _, rfl, inU_mono q (capO_comp U.U i θ) T h2⟩
    have hG : ∀ T, KS q (a + 1) {capO U.U i} T → KS q (a + 1) {capO U.U (i ∘ θ)} ((pullM (𝟙 X) (Category.id_comp q) a).G.obj T) :=
      fun T hT => ks_pull (𝟙 X) (Category.id_comp q) (capO_comp U.U i θ) (a + 1) a T hT
    have e1 := capM_res U a m n i θ x
    have e2 := morU_id (Category.id_comp q) a _ _ hG hle a ((capM q U a m (i ∘ θ)).pull a x)
    have e3 := h0 q q (𝟙 X) (Category.id_comp q) (capO U.U i) (capO U.U (i ∘ θ)) (capO_isAffineOpen q U i)
      (capO_isAffineOpen q U (i ∘ θ)) (capO_comp U.U i θ) a hG ((capM q U a m (i ∘ θ)).pull a x)
    have e4 := formPull_id q a (capO U.U (i ∘ θ)) (t0 q (capO U.U (i ∘ θ)) (capO_isAffineOpen q U (i ∘ θ)) a ((capM q U a m (i ∘ θ)).pull a x))
    change t0 q (capO U.U i) _ a ((capM q U a n i).pull a _) = formRes q _ a (t0 q (capO U.U (i ∘ θ)) _ a ((capM q U a m (i ∘ θ)).pull a x))
    rw [e1, ← e2, e3]
    exact congrArg (formRes q (capO_comp U.U i θ) a) e4
  · intro X Y q p _ _ u hu U W τ hτ a hG n i hG' x
    have h : ∀ T, KS q (a + 1) {capO U.U i} T → KS p (a + 1) {capO W.U (τ ∘ i)} ((pullM u hu a).G.obj T) :=
      fun T hT => ks_pull u hu (hτ n i) (a + 1) a T hT
    have e1 := capM_pull u hu U W τ a hG n i hG' h x
    have e3 := h0 q p u hu (capO U.U i) (capO W.U (τ ∘ i)) (capO_isAffineOpen q U i)
      (capO_isAffineOpen p W (τ ∘ i)) (hτ n i) a h ((capM p W a n (τ ∘ i)).pull a x)
    change t0 q (capO U.U i) _ a ((capM q U a n i).pull a _) = formRes q _ a (formPull hu _ a (t0 p (capO W.U (τ ∘ i)) _ a ((capM p W a n (τ ∘ i)).pull a x)))
    rw [e1, e3]
end GlobalTheory.CompanionTheory.OmGlobTerm.AssemblyHe1
