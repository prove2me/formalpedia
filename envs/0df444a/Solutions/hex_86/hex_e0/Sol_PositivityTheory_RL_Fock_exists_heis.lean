-- Prove2me | solution 1 for PositivityTheory.RL.Fock.exists_heis
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:49:11.213186+00:00
-- url     : https://prove2.me/submissions/ab850392-c190-4949-98ad-28bfdca29791

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_26.hex_17.Thm_PositivityTheory_RL_Fock_evI_add
import Theorems.hex_1e.hex_a9.Thm_PositivityTheory_RL_Fock_evI_mul
import Theorems.hex_67.hex_64.Thm_PositivityTheory_RL_Fock_evI_realAd
import Theorems.hex_52.hex_ad.Thm_PositivityTheory_RL_Fock_evIh_apply
import Theorems.hex_39.hex_7b.Thm_PositivityTheory_RL_Fock_exists_lift
import Theorems.hex_5a.hex_c2.Thm_PositivityTheory_RL_Fock_herm_frame
import Theorems.hex_a0.hex_d4.Thm_PositivityTheory_RL_Fock_mul_ofInf
import Theorems.hex_1b.hex_cc.Thm_PositivityTheory_RL_Fock_piInf_cA
import Theorems.hex_e9.hex_d7.Thm_PositivityTheory_RL_Fock_piInf_realAd
import Theorems.hex_7b.hex_98.Thm_PositivityTheory_RL_Fock_trB_apply
import Theorems.hex_98.hex_17.Thm_PositivityTheory_RL_Fock_trace_trace
import Theorems.hex_da.hex_76.Thm_PositivityTheory_RL_Fock_tw_untw
import Theorems.hex_a1.hex_18.Thm_PositivityTheory_RL_Fock_untw_add
import Theorems.hex_d0.hex_f6.Thm_PositivityTheory_RL_Fock_untw_smul
import Theorems.hex_cf.hex_1f.Thm_PositivityTheory_RL_Fock_untw_tw
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] {P Q R S : ℕ}
theorem solution (hD : DerEx) {ψ : AddChar (AF F) ℂ} {τ : ∀ w : InfinitePlace F, EmbOver E w} {JA : Matrix α α (AE F E)}
    {JB : Matrix β β (AE F E)} (d : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ) {a b : ℂ}
    {A : InfinitePlace F → Matrix α (Ix P Q) ℂ} {C : InfinitePlace F → Matrix β (Ix R S) ℂ} (h : IsCMExt F E σ) (hψ : IsStd ψ)
    (hfr : Framed τ JA JB a b A C) :
    ∃ H : Heis (κ → mixedEmbedding.mixedSpace F) (InfinitePlace F × Ln P Q R S),
      (∀ c : InfinitePlace F → Matrix (Ix P Q) (Ix R S) ℂ, ∃ u : Matrix α β (AE F E), At (evI F) u ∧
        ∀ w, u.map (piInf (τ w)) = A w * c w * (C w)ᵀ) ∧
      ∀ u : Matrix α β (AE F E), At (evI F) u → ∀ c : InfinitePlace F → Matrix (Ix P Q) (Ix R S) ℂ,
        (∀ w, u.map (piInf (τ w)) = A w * c w * (C w)ᵀ) →
          ∀ f, SD (fun t => d.rho ψ (realAd F t • u)) f (H.D (tw c) f) := by
  obtain ⟨D, hD⟩ := hD F E σ α β κ ψ JA JB d hψ
  obtain ⟨U, h1, h2, h3⟩ := exists_lift (α := α) (β := β) h τ A C
  have hadd : ∀ z z', U (z + z') = U z + U z' := fun z z' => h3 _ _
    (fun a ha => by rw [smul_add, h1 z a ha, h1 z' a ha, add_zero]) fun w => by
      rw [Matrix.map_add _ (map_add _), h2, h2, untw_add, Matrix.mul_add, Matrix.add_mul]
  have hsmul : ∀ (t : ℝ) z, U (t • z) = realAd F t • U z := fun t z => h3 _ _
    (fun a ha => by rw [smul_comm, h1 z a ha, smul_zero]) fun w => by
      rw [untw_smul, Matrix.mul_smul, Matrix.smul_mul, ← h2]
      ext i j
      exact piInf_realAd h.1 (τ w) t _
  let v : (InfinitePlace F × Ln P Q R S → ℂ) →ₗ[ℝ] (κ → mixedEmbedding.mixedSpace F) :=
    { toFun := fun z i => evI F ((d.e (U z)).1 i)
      map_add' := fun z z' => by
        funext i
        rw [hadd, map_add]
        exact evI_add _ _
      map_smul' := fun t z => by
        funext i
        rw [hsmul, map_smul]
        refine (evI_mul _ _).trans ?_
        rw [evI_realAd, ← Algebra.smul_def]
        rfl }
  let y : (InfinitePlace F × Ln P Q R S → ℂ) →ₗ[ℝ] (κ → mixedEmbedding.mixedSpace F) :=
    { toFun := fun z i => evI F ((d.e (U z)).2 i)
      map_add' := fun z z' => by
        funext i
        rw [hadd, map_add]
        exact evI_add _ _
      map_smul' := fun t z => by
        funext i
        rw [hsmul, map_smul]
        refine (evI_mul _ _).trans ?_
        rw [evI_realAd, ← Algebra.smul_def]
        rfl }
  have hform : ∀ c c', trB F κ (y c') (v c) - trB F κ (y c) (v c') = -2 * (∑ l, c l * star (c' l)).im := fun c c' => by
    have e1 : trB F κ (y c') (v c) - trB F κ (y c) (v c') =
        Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (evI F (symp (R := AF F) (cA σ) (-1) JA JB (U c) (U c'))) := by
      rw [d.form, ← evIh_apply, trB_apply, trB_apply, ← map_sub]
      simp only [dotProduct, map_sub, map_sum, map_mul, evIh_apply]
      rfl
    rw [e1, symp, trace_trace h τ, Fintype.sum_prod_type, im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e2 := herm_frame (MA := JA.map (piInf (τ w))) (MB := JB.map (piInf (τ w))) hfr.1 (hfr.2.1 w) (hfr.2.2 w)
      (untw c w) (untw c' w)
    have e3 : ∀ (z : InfinitePlace F × Ln P Q R S → ℂ) l, tw1 (untw z w) l = z (w, l) := fun z l =>
      congrFun (tw_untw z) (w, l)
    simp only [e3, ← h2, Matrix.map_apply] at e2
    rw [← e2, hTens, neg_one_mul, map_neg, neg_re]
    simp only [map_sum, map_mul, piInf_cA h]
    ring
  have hdim : Module.finrank ℝ (κ → mixedEmbedding.mixedSpace F) ≤ Module.finrank ℝ (LinearMap.ker v) := by
    refine LinearMap.finrank_le_finrank_of_surjective (f := y.comp (LinearMap.ker v).subtype) fun y0 => ?_
    choose A' hA' using fun w => (hfr.2.1 w).2
    choose C' hC' using fun w => (hfr.2.2 w).2
    let yt : κ → AF F := fun i => ofInf ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (y0 i))
    let u : Matrix α β (AE F E) := d.e.symm (0, yt)
    have hu : At (evI F) u := fun a ha => by
      rw [← map_smul, ← map_zero d.e.symm]
      congr 1
      refine Prod.ext (smul_zero _) (funext fun i => mul_ofInf a ha _)
    have hz : U (tw fun w => A' w * u.map (piInf (τ w)) * (C' w)ᵀ) = u := h3 _ _ hu fun w => by
      rw [untw_tw, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA', Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, hC',
        Matrix.transpose_one, Matrix.mul_one]
    refine ⟨⟨tw fun w => A' w * u.map (piInf (τ w)) * (C' w)ᵀ, ?_⟩, ?_⟩
    · funext i
      change evI F ((d.e (U _)).1 i) = 0
      rw [hz, LinearEquiv.apply_symm_apply]
      exact map_zero (evIh F)
    · funext i
      change evI F ((d.e (U (tw fun w => A' w * u.map (piInf (τ w)) * (C' w)ᵀ))).2 i) = _
      rw [hz, LinearEquiv.apply_symm_apply]
      exact (InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply _
  refine ⟨⟨v, (trB F κ).comp y, fun z => D (U z), fun z f x => (hD _ (h1 z) f).2 x, hform, hdim⟩, fun c => ?_,
    fun u hu c hc f => ?_⟩
  · exact ⟨U (tw c), h1 _, fun w => by rw [h2, untw_tw]⟩
  · have e : U (tw c) = u := h3 _ _ hu fun w => by rw [untw_tw, hc]
    change SD _ f (D (U (tw c)) f)
    rw [e]
    exact (hD u hu f).1
