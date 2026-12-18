-- Prove2me | solution 1 for GlobalTheory.CtTypLoc.locV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T03:45:03.779371+00:00
-- url     : https://prove2.me/submissions/b22253b2-def2-49c5-b686-4c813b45c02c

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_7a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaGoodPlaceLatticeStatement
import Definitions.hex_f8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentIntegralAdaptedPlaneStatement
import Definitions.hex_19.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLocalVectorInvarianceStatement
import Definitions.hex_4f.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermPolynomialDatumFirst
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_f2.hex_a4.Thm_GlobalTheory_T_adapted_plane_local_vector_invariance
import Theorems.hex_83.hex_1a.Thm_GlobalTheory_T_local_theta_good_place_lattice
import Theorems.hex_2d.hex_38.Thm_GlobalTheory_T_unipotent_integral_adapted_plane
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CtTypLoc
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.CtTypLoc
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ Φ ∈ PolData B G.M, ∀ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure → IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ → μ 𝓕 = 1 → ∀ v, X.Good v → ∀ w : HeightOneSpectrum (𝓞 E), w.under (𝓞 F) = v → ∀ g : UA σ G.W.J, ∃ p q : ℂ, ∀ (x : (w.adicCompletion E)ˣ) (m : UA σ G.W.J), IsLevi (W₁ := W₁) H' (locIdele F w x) 1 m → GlobalTheory.CtTyp.ctf H' μ 𝓕 (G.M.I om Φ) (m * g) = p * ((GlobalTheory.CtTyp.twAbs X.α ((a' : ℝ) / 2) (locIdele F w x) : ℂˣ) : ℂ) + q * ((GlobalTheory.CtTyp.twAbs X.β ((a : ℝ) / 2) (locIdele F w x) : ℂˣ) : ℂ) := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH Φ hΦ μ 𝓕 hμ h𝓕 h1 v hv w hw g
  obtain ⟨n, ψ, ℓ, hψ, hA, hJ, hm⟩ :=
    GlobalTheory.T.unipotent_integral_adapted_plane hKP F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH Φ hΦ μ 𝓕 hμ h𝓕 h1 v g
  choose p q hpq using fun j =>
    GlobalTheory.T.adapted_plane_local_vector_invariance hKP F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH v hv w hw (ψ j) (hψ j) (ℓ j) (hA j) (hJ j)
  refine ⟨∑ j, p j, ∑ j, q j, fun x m hml => ?_⟩
  have hmU := GlobalTheory.T.local_theta_good_place_lattice F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hH v w hw x m hml
  obtain ⟨ψ₁, hψ₁, he⟩ := hm m hmU
  rw [he, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hpq j x m hml hmU (ψ₁ j) (hψ₁ j).1 (hψ₁ j).2
end GlobalTheory.CtTypLoc
