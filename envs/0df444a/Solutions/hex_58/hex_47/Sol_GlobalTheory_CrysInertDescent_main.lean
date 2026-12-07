-- Prove2me | solution 1 for GlobalTheory.CrysInertDescent.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:49:58.78383+00:00
-- url     : https://prove2.me/submissions/ef0c90c5-af08-43d1-a011-d9f5f4274a4b

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_f4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFixesMaximalUnramifiedExtensionQlStatement
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallinePeriodsExtensionSpanStatement
import Definitions.hex_e6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInertiaMulGaloisCompositumStatement
import Definitions.hex_e5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpeiserDescentSpanStatement
import Definitions.hex_9f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOfCrystallinePeriodsLeSpanStatement
import Definitions.hex_ac.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfInertiaTrivialOnCrystallinePeriods
import Theorems.hex_a7.hex_c7.Thm_GlobalTheory_CrysInertDescent_L_span
import Theorems.hex_9f.hex_90.Thm_GlobalTheory_CrysInertDescent_L_dim
import Theorems.hex_8a.hex_48.Thm_GlobalTheory_CrysInertDescent_sig_res
import Theorems.hex_2c.hex_45.Thm_GlobalTheory_CrysInertDescent_comm_sigQ
import Theorems.hex_f2.hex_ec.Thm_GlobalTheory_CrysInertDescent_sigQ_smul_K0
import Theorems.hex_9a.hex_2e.Thm_GlobalTheory_CrysInertDescent_eq_on_span
import Theorems.hex_50.hex_09.Thm_GlobalTheory_CrysInertDescent_commute_aeval_mulVB
import Theorems.hex_0b.hex_ba.Thm_GlobalTheory_CrysInertDescent_kill_span
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_CrysInertDescent_descend
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_53.hex_3f.Thm_GlobalTheory_Per_TiedRestrict_isCrys_restrict
import Theorems.hex_77.hex_dc.Thm_P2M_GlobalTheory_RegularRing_mem_DcrisK__8171cc138bb1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.RegularRing
open GlobalTheory GlobalTheory.CrysInertDescent
set_option maxHeartbeats 1000000
namespace GlobalTheory.CrysInertDescent
theorem _root_.solution : GlobalTheory.Published.FontaineBcris → ∀ (l : ℕ) [Fact l.Prime] (LL : FinExt l) (Pl : LocPrime l) (AI : LocAinf l Pl), IsStd Pl AI → ∀ (K' F : FinExt l), (GK K').Normal → ∀ T : QLat LL, IsCrys (Pl.PD K') (resF T K').ρ → ((∀ g ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l), (g : GQ l) ∈ GK F → ∀ x ∈ Dcris (Pl.PD K') (resF T K').ρ, actVB (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) T.ρ g x = x) → IsCrys (Pl.PD F) (resF T F).ρ) ∧ ∀ g ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l), ∀ p : Polynomial ↥LL.1, (∀ x ∈ Dcris (Pl.PD K') (resF T K').ρ, Polynomial.aeval (actVB (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) T.ρ g : Module.End ↥LL.1 (T.V ⊗[ℚ_[l]] Pl.R.B)) p x = 0) → ∀ x ∈ Dcris (Pl.PD F) (resF T F).ρ, Polynomial.aeval (actVB (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) T.ρ g : Module.End ↥LL.1 (T.V ⊗[ℚ_[l]] Pl.R.B)) p x = 0 := by
  intro _ l _ LL Pl AI hstd K' F hN T hc
  have hT : LocTied l Pl AI := hstd.some
  haveI := K'.2
  haveI := F.2
  obtain ⟨K'', hK''⟩ : ∃ K'' : FinExt l, K''.1 = K'.1 ⊔ F.1 := ⟨⟨_, inferInstance⟩, rfl⟩
  have hK' : K'.1 ≤ K''.1 := hK'' ▸ le_sup_left
  have hF : F.1 ≤ K''.1 := hK'' ▸ le_sup_right
  change IsCrys (Pl.PD K') (T.ρ.comp (inclG K')) at hc
  have hc'' : IsCrys (Pl.PD K'') (T.ρ.comp (inclG K'')) :=
    TiedRestrict.isCrys_restrict hK' (T.ρ.comp (inclG K')) hT hc
  have hspan := L_span l Pl AI hstd LL T K' K'' hK' hc
  have hfixK : ∀ i : Gl l, i ∈ IK (Formalism.MainNotions.ElementDenominator.qlExt l) →
      (∀ x ∈ Dcris (Pl.PD K') (resF T K').ρ, actVB (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) T.ρ i x = x) →
      ∀ w ∈ DcrisK₀ (Pl.PD K'') (T.ρ.comp (inclG K'')), sigQ Pl T i w = w := by
    intro i hi hfix w hw
    refine eq_on_span (R := ↥(K0 K'')) (sigQ Pl T i).toAddMonoidHom (AddMonoidHom.id _)
      (fun c w => sigQ_smul_K0 Pl T K'' i hi c w) (fun c w => rfl) _ ?_ w (hspan hw)
    intro u hu
    apply (TensorProduct.comm ℚ_[l] Pl.R.B T.V).injective
    change TensorProduct.comm ℚ_[l] Pl.R.B T.V (sigQ Pl T i u) = TensorProduct.comm ℚ_[l] Pl.R.B T.V u
    rw [comm_sigQ]
    exact hfix _ hu
  have hres : ∀ (K : FinExt l) (w : Pl.R.B ⊗[ℚ_[l]] T.V),
      w ∈ DcrisK₀ (Pl.PD K) (T.ρ.comp (inclG K)) ↔ ∀ k : ↥(GK K), sigQ Pl T (inclG K k) w = w := by
    intro K w
    rw [mem_DcrisK₀]
    exact forall_congr' fun k => by rw [sig_res]
  constructor
  · intro hyp
    change IsCrys (Pl.PD F) (T.ρ.comp (inclG F))
    exact L_dim l Pl AI hstd LL T F K'' hc'' (descend Pl T K' F K'' hN hK'' fun i hi hiF => hfixK i hi (hyp i hi hiF))
  · intro g hg p hp
    show ∀ x : T.V ⊗[ℚ_[l]] Pl.R.B, x ∈ Dcris (Pl.PD F) (T.ρ.comp (inclG F)) →
      (Polynomial.aeval (actVB (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) T.ρ g : Module.End ↥LL.1 (T.V ⊗[ℚ_[l]] Pl.R.B)) p) x = 0
    intro x hx
    have hw : (TensorProduct.comm ℚ_[l] Pl.R.B T.V).symm x ∈ DcrisK₀ (Pl.PD K'') (T.ρ.comp (inclG K'')) := by
      have h1 : (TensorProduct.comm ℚ_[l] Pl.R.B T.V).symm x ∈ DcrisK₀ (Pl.PD F) (T.ρ.comp (inclG F)) := by
        change TensorProduct.comm ℚ_[l] Pl.R.B T.V ((TensorProduct.comm ℚ_[l] Pl.R.B T.V).symm x) ∈
          Dcris (Pl.PD F) (T.ρ.comp (inclG F))
        rw [LinearEquiv.apply_symm_apply]
        exact hx
      rw [hres] at h1 ⊢
      intro k
      exact h1 ⟨k.1, GK_le hF k.2⟩
    have h2 := kill_span Pl T K' K'' _ (fun c => commute_aeval_mulVB Pl T K'' g hg c p) hp _ (hspan hw)
    rwa [LinearEquiv.apply_symm_apply] at h2
end GlobalTheory.CrysInertDescent
