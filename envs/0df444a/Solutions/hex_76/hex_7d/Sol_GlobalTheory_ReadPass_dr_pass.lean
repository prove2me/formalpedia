-- Prove2me | solution 1 for GlobalTheory.ReadPass.dr_pass
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:00:51.412411+00:00
-- url     : https://prove2.me/submissions/12a4bca1-f99f-4b2c-882e-823d073a2c4a

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedOfSurjective
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_9b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineAndJumps
import Definitions.hex_ca.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamCrystallineOfLatticeReads
import Theorems.hex_1c.hex_ea.Thm_GlobalTheory_DRFil_isDR_of_spans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.ReadPass
open GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
theorem solution (T : LocTied l P AI) (K L : FinExt l) {LL0 : Type} [Field LL0] [Algebra ℚ_[l] LL0]
    {V : Type} [AddCommGroup V] [Module LL0 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL0 V] {a : ℕ}
    (ρ0 : Representation LL0 ↥(GK K) V) (R : Representation ↥L.1 ↥(GK K) (Fin a → ↥L.1))
    (hF : ∀ v : Fin a → ↥L.1, ∃ (F : V →ₗ[ℚ_[l]] (Fin a → ↥L.1)) (x : V),
      (∀ g y, F (ρ0 g y) = R g (F y)) ∧ F x = v)
    (h : GlobalTheory.DRFil.Spans (P.PD K) ρ0) : IsDR (P.PD K) R := by
  haveI := L.2
  apply GlobalTheory.DRFil.isDR_of_spans T K L R
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
  | add y z hy hz =>
    obtain ⟨m, b, dd, hd, rfl⟩ := hy
    obtain ⟨m', b', dd', hd', rfl⟩ := hz
    refine ⟨m + m', Fin.append b b', Fin.append dd dd', fun i => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using hd i
      · simpa using hd' i
    · rw [Fin.sum_univ_add]
      simp
  | tmul v c =>
    obtain ⟨F, x, hFe, rfl⟩ := hF v
    obtain ⟨m, b, dd, hd, hx⟩ := h (x ⊗ₜ[ℚ_[l]] c)
    let E : V ⊗[ℚ_[l]] P.R.BdR →ₗ[ℚ_[l]] (Fin a → ↥L.1) ⊗[ℚ_[l]] P.R.BdR :=
      TensorProduct.map F (LinearMap.id : P.R.BdR →ₗ[ℚ_[l]] P.R.BdR)
    have hE : ∀ (β : P.R.BdR) z, E (GlobalTheory.DRFil.mulR ℚ_[l] P.R.BdR LL0 V β z) =
        GlobalTheory.DRFil.mulR ℚ_[l] P.R.BdR ↥L.1 (Fin a → ↥L.1) β (E z) := by
      intro β z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u c' => simp [E]
      | add z z' hz hz' => simp only [map_add, hz, hz']
    have hg : ∀ g z, E (actVdR (P.PD K) ρ0 g z) = actVdR (P.PD K) R g (E z) := by
      intro g z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u c' => simp [E, actVdR, hFe]
      | add z z' hz hz' => simp only [map_add, hz, hz']
    refine ⟨m, b, fun i => E (dd i), fun i => ?_, ?_⟩
    · have h1 := hd i
      simp only [DdR, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        sub_eq_zero] at h1 ⊢
      intro g
      rw [← hg, h1 g]
    · have h2 := congrArg E hx
      rw [map_sum] at h2
      simp only [hE] at h2
      simpa [E] using h2
