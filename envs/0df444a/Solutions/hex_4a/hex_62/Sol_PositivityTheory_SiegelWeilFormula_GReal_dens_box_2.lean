-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.GReal.dens_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:24:54.339274+00:00
-- url     : https://prove2.me/submissions/775fae8d-f647-45a8-9a77-1efea7322ea3

import Definitions.hex_ba.hex_a4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_GramPreimageBox
import Definitions.hex_e5.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_ExistsSchwartzPolyGauss
import Definitions.hex_57.hex_f9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_ExistsBumpFourier
import Definitions.hex_46.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_EqOfBox
import Definitions.hex_e6.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenLowOf
import Definitions.hex_ac.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_CpowProdOfReal
import Theorems.hex_70.hex_39.Thm_PositivityTheory_SiegelWeilFormula_GReal_nnreal_smul_eq
import Theorems.hex_b7.hex_b1.Thm_Formalism_FrobeniusOrbits_Decomp_restrict_smul
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_6a.hex_09.Thm_PositivityTheory_SiegelWeilFormula_GReal_borel_herm
import Theorems.hex_5b.hex_4c.Thm_PositivityTheory_SiegelWeilFormula_GReal_borel_tens
import Theorems.hex_1f.hex_57.Thm_PositivityTheory_SiegelWeilFormula_GReal_gram_preimage_box
import Theorems.hex_78.hex_43.Thm_PositivityTheory_SiegelWeilFormula_GReal_secondCountable_tens
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GReal
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.Gen
open scoped TensorProduct Matrix NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.GReal
theorem _root_.solution (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (ψ : AddChar (AF F) ℂ) {ι : Type} [Fintype ι]
    (θ : ι → (Ainf F ⊗[F] E →+* ℂ)) (l : ι → ℝ) (hP : IsPlaces σ ψ θ l) {M n : ℕ} (J : Matrix (Fin M) (Fin M) E)
    (hJ : IsHermND σ J) (ε : ι → Fin M → Bool) (fr : ι → GL (Fin M) ℂ) (hfr : IsFrames J θ ε fr)
    (g : ι → GL (Fin n) ℂ) (P : ι → PX M n)
    (μ : Measure (Fin n → Fin M → Ainf F ⊗[F] E)) (eC : (Fin n → Fin M → Ainf F ⊗[F] E) ≃ₜ+ (ι → Fin M → Fin n → ℂ))
    (heC : ⇑eC = crdAll θ fr g) (cμ : ℝ≥0) (hcμ : μ.map eC = cμ • volume) (ν : Measure (HermR (Ainf F) σ n))
    (eg : HermR (Ainf F) σ n ≃ₜ+ (ι → WR.E n)) (heg : ⇑eg = ygAll σ θ g) (cg : ℝ≥0) (hcg : ν.map eg = cg • volume)
    (gg : ι → WR.E n → ℂ)
    (hgg : ∀ i, ∀ S : Set (WR.E n), IsCompact S → S ⊆ {y | (herm y).det ≠ 0} →
      ∫ x in gramX (ε i) ⁻¹' (herm '' S), evX (P i) x * gs (2 * Real.pi * |l i|) x = ∫ y in S, gg i y)
    (K : ι → Set (WR.E n)) (hK : ∀ i, IsCompact (K i)) (hKd : ∀ i, K i ⊆ {y | (herm y).det ≠ 0}) (c : ℂ)
    (hc : (cg : ℂ) * c = cμ) :
    ∫ Y in gramR (Ainf F) σ J ⁻¹' (Subtype.val '' (eg ⁻¹' Set.univ.pi K)), phiInf θ l fr g P Y ∂μ =
      ∫ S in eg ⁻¹' Set.univ.pi K, c * ∏ i, gg i (eg S i) ∂ν := by
  classical
  haveI : IsTotallyReal F := hCM.1
  haveI := secondCountable_tens (F := F) (E := E)
  haveI := borel_tens (F := F) (E := E)
  haveI := borel_herm (F := F) (E := E) σ n
  have hmeC : MeasurableEmbedding (eC : (Fin n → Fin M → Ainf F ⊗[F] E) → (ι → Fin M → Fin n → ℂ)) :=
    eC.toHomeomorph.measurableEmbedding
  have hmeg : MeasurableEmbedding (eg : HermR (Ainf F) σ n → (ι → WR.E n)) := eg.toHomeomorph.measurableEmbedding
  haveI hsf1 : SigmaFinite (volume : Measure (Fin M → Fin n → ℂ)) := by
    have : (volume : Measure (Fin M → Fin n → ℂ)) = Measure.pi fun _ => volume := rfl
    rw [this]; infer_instance
  haveI hsf2 : SigmaFinite (volume : Measure (WR.E n)) := by
    have : (volume : Measure (WR.E n)) = Measure.pi fun _ => volume := rfl
    rw [this]; infer_instance
  set A : ι → Set (Fin M → Fin n → ℂ) := fun i => gramX (ε i) ⁻¹' (herm '' K i) with hA
  have hset : gramR (Ainf F) σ J ⁻¹' (Subtype.val '' (eg ⁻¹' Set.univ.pi K)) = eC ⁻¹' Set.univ.pi A := by
    rw [heg, heC]; exact gram_preimage_box σ hCM ψ θ l hP J hJ ε fr hfr g K
  set F0 : (ι → Fin M → Fin n → ℂ) → ℂ := fun x => ∏ i, (evX (P i) (x i) * gs (2 * Real.pi * |l i|) (x i)) with hF0
  have hphi : phiInf θ l fr g P = F0 ∘ eC := by
    funext Y; rw [Function.comp_apply, hF0, heC]; rfl
  have hL : ∫ Y in gramR (Ainf F) σ J ⁻¹' (Subtype.val '' (eg ⁻¹' Set.univ.pi K)), phiInf θ l fr g P Y ∂μ =
      (cμ : ℂ) * ∏ i, ∫ y in K i, gg i y := by
    rw [hset, hphi, show (∫ Y in eC ⁻¹' Set.univ.pi A, (F0 ∘ eC) Y ∂μ) = ∫ Y in eC ⁻¹' Set.univ.pi A, F0 (eC Y) ∂μ from rfl,
      ← hmeC.setIntegral_map, hcμ, Measure.restrict_smul, integral_smul_nnreal_measure, nnreal_smul_eq]
    congr 1
    have hv : (volume : Measure (ι → Fin M → Fin n → ℂ)) = Measure.pi fun _ => volume := rfl
    rw [hv, Measure.restrict_pi_pi, hF0,
      integral_fintype_prod_eq_prod (f := fun i x => evX (P i) x * gs (2 * Real.pi * |l i|) x)]
    exact Finset.prod_congr rfl fun i _ => hgg i (K i) (hK i) (hKd i)
  have hR : ∫ S in eg ⁻¹' Set.univ.pi K, c * ∏ i, gg i (eg S i) ∂ν = (cg : ℂ) * (c * ∏ i, ∫ y in K i, gg i y) := by
    rw [← hmeg.setIntegral_map (fun y => c * ∏ i, gg i (y i)), hcg, Measure.restrict_smul, integral_smul_nnreal_measure,
      nnreal_smul_eq, integral_const_mul]
    have hv : (volume : Measure (ι → WR.E n)) = Measure.pi fun _ => volume := rfl
    rw [hv, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (f := fun i y => gg i y)]
  rw [hL, hR, ← mul_assoc, hc]
end PositivityTheory.SiegelWeilFormula.GReal
