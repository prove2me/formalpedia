-- Prove2me | solution 2 for GlobalTheory.PrismS.exists_prism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:44:44.866107+00:00
-- url     : https://prove2.me/submissions/8a528287-d078-47de-8ee3-c1005720a2b4

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbWInjective
import Definitions.hex_3f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfMapEqZero
import Definitions.hex_94.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicIntegersEqWittZetaSubOneStatement
import Definitions.hex_f7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueUnramifiedIntegersCoordsBasisStatement
import Definitions.hex_6c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachInclusionPowerSeriesIntoOneTmulAinfStatement
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_a5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinf
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachPrismOverIntegers
import Theorems.hex_37.hex_4f.Thm_GlobalTheory_PrismS_ser_eq
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_PrismS_letEmb_phiS
import Theorems.hex_86.hex_8c.Thm_GlobalTheory_PrismS_letEmb_act
import Theorems.hex_c8.hex_cd.Thm_GlobalTheory_PrismS_letEmb_QQ
import Theorems.hex_3f.hex_d7.Thm_GlobalTheory_PrismS_io_phiS
import Theorems.hex_0f.hex_44.Thm_GlobalTheory_PrismS_io_act
import Theorems.hex_5f.hex_e7.Thm_GlobalTheory_PrismS_exists_str
import Theorems.hex_b1.hex_6c.Thm_GlobalTheory_PrismS_ker_theta_io
import Theorems.hex_e5.hex_e7.Thm_GlobalTheory_PrismS_exists_coordinates
import Theorems.hex_4a.hex_0a.Thm_GlobalTheory_PrismS_series_isLocalRing
import Theorems.hex_c1.hex_9a.Thm_GlobalTheory_PrismS_series_isDomain
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_Cyc_exists_integral_cyclotomicChar
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act
import Theorems.hex_e2.hex_18.Thm_GlobalTheory_ExpImage_io_act
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_fb.hex_3a.Thm_GlobalTheory_PrismS_constantCoeff_act
import Theorems.hex_c3.hex_fa.Thm_GlobalTheory_PrismS_embW_injective
import Theorems.hex_46.hex_95.Thm_GlobalTheory_PrismS_existsUnique_series
import Theorems.hex_93.hex_2c.Thm_GlobalTheory_T_existsUnique_unramifiedIntegers_coords_basis
import Theorems.hex_5f.hex_28.Thm_GlobalTheory_T_exists_wachInclusion_powerSeries_into_one_tmul_ainf
import Theorems.hex_86.hex_b4.Thm_P2M_GlobalTheory_Prism_Hom_ext__fc72cc082215
import Theorems.hex_60.hex_1b.Thm_P2M_GlobalTheory_RingBasics____A_824f057020de
import Theorems.hex_68.hex_1d.Thm_P2M_ThetaFrobeniusA_Bridge_RingBasics____A_de3a67032ae3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism GlobalTheory.Cyc PowerSeries
open scoped Formalism.Per
set_option maxHeartbeats 1000000
open GlobalTheory.PrismS
namespace GlobalTheory.PrismS
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ (Γ : GamS P K s LL) (R : WSer Γ) (I : IoS AI R), IoW I → ∃ (PS PW : Obj l ↥(OL K)) (ev : Hom PS PW) (ioH : Hom PS (ainfObj K)) (gH : ↥(GK K) → Hom PS PS) (a : PS.A →+* LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))) (z : PowerSeries ℤ_[l] →+* PS.A) (π Q : PS.A), Function.Injective a ∧ (∀ x, I.io (a x) = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (ainfId K (ioH.f x))) ∧ (∀ x, a (PS.D.φ x) = letφ R.φ₀ (a x)) ∧ (∀ g x, a ((gH g).f x) = letγ (R.γ₀ (Γ.resΓ g)) (a x)) ∧ (∀ g, ioH.comp (gH g) = (ainfHom K g).comp ioH) ∧ (∀ g, ev.comp (gH g) = ev) ∧ a π = letπ ∧ Function.Surjective ev.f ∧ RingHom.ker ev.f = Ideal.span {π} ∧ PS.I = Ideal.span {Q} ∧ a Q = R.Q ∧ a.comp z = zlA LL (Module.finrank ℚ_[l] ↥(K0 K)) ∧ IsLocalRing PS.A ∧ IsDomain PS.A ∧ (∃ (d : ℕ) (w : Fin d → PS.A), ∀ x, ∃! c : Fin d → PowerSeries ℤ_[l], x = ∑ i, z (c i) * w i) ∧ ∀ (d : ℕ) (o : Module.Basis (Fin d) ℤ_[l] ↥(OL LL)) (x : LetA ↥(OL LL) (Module.finrank ℚ_[l] ↥(K0 K))), ∃! c : Fin d → PS.A, ∀ k, x k = ∑ i, PowerSeries.C (o i) * a (c i) k := by
  intro l _ P AI K s LL hG Γ R I hW
  obtain ⟨hs, -, hK, -⟩ := hG
  refine (GlobalTheory.T.exists_wachInclusion_powerSeries_into_one_tmul_ainf l P AI K s LL Γ R I hW).elim fun io h => ?_
  have hio := h.1
  refine (exists_integral_cyclotomicChar l P).elim fun χ h' => ?_
  have hχ := h'.1
  have hf := (ker_theta_io AI hs hK io h.2.1 h.2.2).1
  refine (exists_str _ (intToOC K) _ hf (ker_theta_io AI hs hK io h.2.1 h.2.2).2).elim fun str hstr => ?_
  have hφ := (ser_eq R χ hχ (1 : ↥(GK K))).1
  have hγ := fun g : ↥(GK K) => (ser_eq R χ hχ g).2
  have hact := fun g : ↥(GK K) => io_act I hio g _ (hγ g)
  have hθ : ∀ (g : ↥(GK K)) x, (Formalism.Per.θ l).comp io (act l (WK K) (χ (g : GQ l) : ℤ_[l]) x) =
      Formalism.Per.σO (g : GQ l) ((Formalism.Per.θ l).comp io x) := fun g x =>
    (congrArg (Formalism.Per.θ l) (hact g x)).trans (GlobalTheory.RingBasics.θ_σA _ _)
  have h1 : Function.Injective (letEmb Γ.emb) := fun x y h =>
    PowerSeries.map_injective _ (embW_injective (Γ.emb 0)) (congrFun h 0)
  have h2 : ∀ x, letEmb Γ.emb (phiS (sigW P K) x) = letφ R.φ₀ (letEmb Γ.emb x) := fun x => hφ ▸ letEmb_phiS x
  have h3 : ∀ (g : ↥(GK K)) x, letEmb Γ.emb (act l (WK K) (χ (g : GQ l) : ℤ_[l]) x) =
      letγ (R.γ₀ (Γ.resΓ g)) (letEmb Γ.emb x) := fun g x => hγ g ▸ letEmb_act _ x
  have h4 : letEmb Γ.emb X = letπ := funext fun i => map_X (embW (Γ.emb i)).toRingHom
  have h5 : RingHom.ker (constantCoeff (R := WK K)) = Ideal.span {X} :=
    Ideal.ext fun x => (X_dvd_iff (R := WK K)).symm.trans Ideal.mem_span_singleton.symm
  have h6 : (letEmb Γ.emb).comp (PowerSeries.map (algebraMap ℤ_[l] (WK K))) =
      zlA LL (Module.finrank ℚ_[l] ↥(K0 K)) := by
    refine RingHom.ext fun x => funext fun i => ?_
    change PowerSeries.map (embW (Γ.emb i)).toRingHom (PowerSeries.map (algebraMap ℤ_[l] (WK K)) x) =
      PowerSeries.map (algebraMap ℤ_[l] ↥(OL LL)) x
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp]
    congr 2
    exact RingHom.ext fun z => (embW (Γ.emb i)).commutes z
  have h9 := fun (d : ℕ) (o : Module.Basis (Fin d) ℤ_[l] ↥(OL LL)) x =>
    existsUnique_series (fun k => (embW (Γ.emb k)).toRingHom) o (GlobalTheory.T.existsUnique_unramifiedIntegers_coords_basis l K LL Γ.emb Γ.emb_bij.1 d o) x
  refine ⟨prismS P hs _ hf str, _, evHom P hs hf str, ioHom P hs io hf hstr (io_phiS I hio hφ),
    fun g => actHom P hs hf hstr g (χ (g : GQ l) : ℤ_[l]) (hθ g),
    letEmb Γ.emb, PowerSeries.map (algebraMap ℤ_[l] (WK K)), (X : (WK K)⟦X⟧), QQ l (WK K) s,
    h1, hio, h2, h3, fun g => ?_, fun g => ?_, h4, constantCoeff_surj (R := WK K), h5, rfl, letEmb_QQ R hφ, h6,
    series_isLocalRing K, series_isDomain K, exists_coordinates K, h9⟩
  · exact Hom.ext' (RingHom.ext (hact g))
  · exact Hom.ext' (RingHom.ext fun x : (WK K)⟦X⟧ => constantCoeff_act (χ (g : GQ l) : ℤ_[l]) x)
end GlobalTheory.PrismS
