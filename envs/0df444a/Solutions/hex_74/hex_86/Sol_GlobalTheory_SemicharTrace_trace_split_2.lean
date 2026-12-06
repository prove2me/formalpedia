-- Prove2me | solution 2 for GlobalTheory.SemicharTrace.trace_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:07.772643+00:00
-- url     : https://prove2.me/submissions/d51d5f98-29c6-4c5d-9476-6577dda2174b

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_56.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPt
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTraceStatement
import Definitions.hex_7d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetGaussianEntireOriginGridFrames
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_47.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusSemicharacterEqNegOnePowTraceExponent
import Theorems.hex_28.hex_9e.Thm_GlobalTheory_SemicharTrace_embT_ne_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e8.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_embT_inj
import Theorems.hex_e7.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_emb_cases
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_25.hex_09.Thm_GlobalTheory_InfAdeleCM_bijective
import Theorems.hex_44.hex_3d.Thm_GlobalTheory_IsSymplecticBasis_bijective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SemicharTrace
open Formalism.MainNotions.TaylorLogMetric
variable {D : D7}
namespace GlobalTheory.SemicharTrace
theorem _root_.solution (z : D.host.E) :
    ((Algebra.trace ℚ D.host.E z : ℚ) : ℂ) = ∑ τ : D.what₂.Tau, (embT D τ z + starRingEnd ℂ (embT D τ z)) := by
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (x := z)
  let e : D.what₂.Tau ⊕ D.what₂.Tau → (D.host.E →ₐ[ℚ] ℂ) := fun s =>
    RingHom.equivRatAlgHom _ _ (Sum.elim (embT D) (fun τ => (starRingEnd ℂ).comp (embT D τ)) s)
  have he : Function.Bijective e := by
    refine (RingHom.equivRatAlgHom _ _).bijective.comp ⟨?_, fun σ => ?_⟩
    · rintro (a | a) (b | b) hab
      · rw [Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.embT_inj D hab]
      · exact absurd hab (embT_ne_conj a b)
      · exact absurd hab.symm (embT_ne_conj b a)
      · have : embT D a = embT D b := RingHom.ext fun x =>
          (starRingEnd ℂ).injective (DFunLike.congr_fun hab x)
        rw [Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.embT_inj D this]
    · obtain ⟨τ, h | h⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.emb_cases D σ
      · exact ⟨Sum.inl τ, h.symm⟩
      · exact ⟨Sum.inr τ, h.symm⟩
  rw [← Fintype.sum_bijective e he (fun s => e s z) (fun σ => σ z) fun _ => rfl, Fintype.sum_sum_type] at h
  rw [show ((Algebra.trace ℚ D.host.E z : ℚ) : ℂ) = algebraMap ℚ ℂ (Algebra.trace ℚ D.host.E z) from rfl, h,
    ← Finset.sum_add_distrib]
  rfl
end GlobalTheory.SemicharTrace
