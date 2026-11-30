-- Prove2me | solution 1 for WlocSk.PtD.bInt_aesm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:49:41.451592+00:00
-- url     : https://prove2.me/submissions/3e8628f3-e620-4628-968a-d2e569054737

import Definitions.hex_69.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_PsiGenNorm
import Definitions.hex_33.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_AeProductMemUnipotentAndNilradical
import Theorems.hex_12.hex_69.Thm_WlocSk_PtD_psiGen_cont
import Theorems.hex_7b.hex_54.Thm_WlocSk_PtD_inv_contOn
import Theorems.hex_07.hex_7a.Thm_Formalism_FourierDecayAlt_P_B2x2_inv_contOn
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_7b.hex_a5.Thm_WlocSk_PtD_gr_isClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.PtD
open WlocSk Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  {σ : Mat k r → (H →L[ℂ] H)} {π : Mat k r → (Vp →L[ℂ] Vp)}
namespace WlocSk.PtD
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (hσ : IsURepOn (Gr k r) σ)
    {μW μN : Measure (Mt k r)}
    (hUWc : IsClosed (UWset k r z)) (hUWG : UWset k r z ⊆ Gr k r)
    (hUWinv : ∀ h ∈ UWset k r z, h⁻¹ ∈ UWset k r z)
    (hπc : ∀ ξ : Vp, ContinuousOn (fun h => π h ξ) (UWset k r z))
    (hae : ∀ᵐ p ∂(μW.prod μN), Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.1 * Matrix.of p.2 ∈ Gr k r)
    (w' : H) (ξ : Vp) (v : H) : AEStronglyMeasurable (bInt z c σ π w' ξ v) (μW.prod μN) := by
  set T : Set (Mt k r × Mt k r) :=
    {p | Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.1 * Matrix.of p.2 ∈ Gr k r} with hTdef
  have hfst : Continuous fun p : Mt k r × Mt k r => (Matrix.of p.1 : Mat k r) := continuous_fst
  have hsnd : Continuous fun p : Mt k r × Mt k r => (Matrix.of p.2 : Mat k r) := continuous_snd
  have hmul : Continuous fun p : Mt k r × Mt k r => Matrix.of p.1 * Matrix.of p.2 :=
    hfst.matrix_mul hsnd
  have hTc : IsClosed T := (hUWc.preimage hfst).inter (gr_isClosed.preimage hmul)
  have h1 : ContinuousOn (fun p : Mt k r × Mt k r => σ (Matrix.of p.1 * Matrix.of p.2) v) T :=
    (hσ.2.2 v).comp hmul.continuousOn (fun p hp => hp.2)
  have hi : ContinuousOn (fun p : Mt k r × Mt k r => (Matrix.of p.1)⁻¹) T :=
    inv_contOn.comp hfst.continuousOn (fun p hp => hUWG hp.1)
  have h2 : ContinuousOn (fun p : Mt k r × Mt k r => π (Matrix.of p.1)⁻¹ ξ) T :=
    (hπc ξ).comp hi (fun p hp => hUWinv _ hp.1)
  have h3 : Continuous fun p : Mt k r × Mt k r => star (psiGen k r z c (Matrix.of p.2)) :=
    continuous_star.comp ((psiGen_cont z c).comp hsnd)
  have hcont : ContinuousOn (bInt z c σ π w' ξ v) T :=
    ((continuousOn_const.inner h1).mul h3.continuousOn).smul h2
  have := hcont.aestronglyMeasurable (μ := μW.prod μN) hTc.measurableSet
  have hae' : ∀ᵐ p ∂(μW.prod μN), p ∈ T := hae
  rwa [Measure.restrict_eq_self_of_ae_mem hae'] at this
end WlocSk.PtD
