-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_occurs_of_prod__59d0b69d0fed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:41:47.158706+00:00
-- url     : https://prove2.me/submissions/dc3fc899-9502-4634-bb94-851f99e600b0

import Mathlib
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_ec.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsClassificationCuspidalSupport
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicProductEquivProductOfPartitionStatement
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_86.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleOfJhMultEqOne
import Theorems.hex_4a.hex_fb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_occurs_of_embedding_d045082c327c
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_60.hex_52.Thm_GlobalTheory_SmGL_Placing_parInd_jac_placing
import Theorems.hex_b4.hex_d0.Thm_P2M_GlobalTheory_LocGL_nonempty_prod__equiv_multiProd_9338b2387cd0
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TD
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Published GlobalTheory.LocGL.SupportUnique GlobalTheory.SplitRead GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.TD
theorem _root_.solution (hG : GeometricLemma) (hBZ : BernsteinZelevinskyFiniteness) {d : Fin 2 → ℕ}
    (p : ∀ i, Irr k (d i)) {A : Fin 2 → Multiset (IrrGL k)} (hA : ∀ i, HasSupport (p i).π (A i))
    (hAB : ∀ x ∈ A 0, x ∉ A 1) (e : (Σ i, Fin (d i)) ≃ Fin (d 0 + d 1)) (Q : Irr k (d 0 + d 1))
    (hQ : IsSubquotient Q.π (multiProd e fun i => (p i).π))
    (F₀ : SmRep (GL (Fin (d 0)) k)) (F₁ : SmRep (GL (Fin (d 1)) k))
    (hF₀ : ∀ y : IrrRep (GL (Fin (d 0)) k), IsSubquotient y.ρ F₀.ρ → HasSupport y.ρ (A 0))
    (hF₁ : ∀ y : IrrRep (GL (Fin (d 1)) k), IsSubquotient y.ρ F₁.ρ → HasSupport y.ρ (A 1))
    (φ : Q.π.IntertwiningMap (prod₂ F₀.ρ F₁.ρ)) (hφ : Function.Injective φ) :
    IsSubquotient (piTensor fun i => (p i).π) (jac e Q.π) := by
  let R : ∀ i : Fin 2, SmRep (GL (Fin (d i)) k) := fun i =>
    Fin.cases (motive := fun i => SmRep (GL (Fin (d i)) k)) F₀
      (fun j => Fin.cases (motive := fun j : Fin 1 => SmRep (GL (Fin (d j.succ)) k)) F₁ (fun l => l.elim0) j) i
  have hd : ∑ a, d a = d 0 + d 1 := Fin.sum_univ_two d
  obtain ⟨E₁⟩ := GlobalTheory.LocGL.nonempty_prod₂_equiv_multiProd hd fun i => (R i).ρ
  obtain ⟨E₂⟩ := (GlobalTheory.SmGL.Placing.parInd_jac_placing k _ _ _ (stdBlocks d hd) e _).1 (piTensor fun i => (R i).ρ)
  let E := E₁.trans E₂
  refine occurs_of_embedding hG hBZ p hA hAB e Q hQ (fun i => (R i).ρ) (fun i => (R i).smooth) ?_
    (E.toIntertwiningMap.comp φ) (E.toLinearEquiv.injective.comp hφ)
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hF₀
  · refine Fin.cases ?_ (fun l => l.elim0) j
    exact hF₁
end GlobalTheory.CompanionTheory.Hypotheses₂.TD
