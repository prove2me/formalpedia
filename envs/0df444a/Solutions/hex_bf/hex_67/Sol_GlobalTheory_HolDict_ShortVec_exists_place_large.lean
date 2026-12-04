-- Prove2me | solution 1 for GlobalTheory.HolDict.ShortVec.exists_place_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T19:06:12.864462+00:00
-- url     : https://prove2.me/submissions/5744c1b0-c650-4304-8a57-dcb161a1c97b

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_f7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeight
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Theorems.hex_97.hex_6d.Thm_GlobalTheory_HolDict_ShortVec_exists_denom_dot
import Theorems.hex_bd.hex_bc.Thm_GlobalTheory_HolDict_ShortVec_exists_denom_adele
import Theorems.hex_5a.hex_21.Thm_GlobalTheory_HolDict_ShortVec_exists_emb_large
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_HolDict_ShortVec_exists_denom_le_height
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c5.hex_fe.Thm_GlobalTheory_PointAtPlace_tauE_cm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_4e.hex_49.Thm_GlobalTheory_SmoothForms_RealPts_tauE_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.ShortVec
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace GlobalTheory.HolDict.ShortVec
theorem _root_.solution (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
    (w : Fin V.rank → Af D.host.F ⊗[D.host.F] D.host.E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : GA D V) (x : D.host.E) (i : Fin V.rank), x ≠ 0 →
      (1 : Af D.host.F) ⊗ₜ[D.host.F] x = ∑ j, finMat D.sp.cm.sig V.gram g i j * w j →
      ∃ τ, 1 ≤ C * height θ V g * ‖tauE D τ x‖ := by
  obtain ⟨d₀, hd₀, h₀⟩ := exists_denom_dot (Module.finBasis D.host.F D.host.E) (intRing D.host.F) exists_denom_adele w
  obtain ⟨d₂, hd₂, h₂⟩ := exists_emb_large (Module.finBasis D.host.F D.host.E)
  refine ⟨d₂ * d₀, by positivity, fun g x i hx hf => ?_⟩
  obtain ⟨d₁, hd₁, hH, hint⟩ := exists_denom_le_height θ g
  obtain ⟨σ, hσ⟩ := h₂ x (d₀ * d₁) (by positivity) hx fun l => by
    rw [hf]
    exact h₀ (fun j => finMat D.sp.cm.sig V.gram g i j) d₁ (hint i) l
  obtain ⟨τ, hτ⟩ : ∃ τ, ‖σ x‖ = ‖tauE D τ x‖ := by
    by_cases h5 : ∃ ρ, tauE D ρ = ComplexEmbedding.conjugate σ
    · obtain ⟨ρ, h5⟩ := h5
      exact ⟨ρ, by rw [h5]; exact (Complex.norm_conj _).symm⟩
    · obtain ⟨ρ, h5⟩ := (GlobalTheory.PointAtPlace.tauE_cm σ).2 h5
      exact ⟨ρ, by rw [h5]⟩
  refine ⟨τ, ?_⟩
  calc (1 : ℝ) ≤ d₂ * (d₀ * d₁) * ‖tauE D τ x‖ := by rw [← hτ]; exact_mod_cast hσ
    _ ≤ d₂ * (d₀ * height θ V g) * ‖tauE D τ x‖ := by gcongr
    _ = _ := by ring
end GlobalTheory.HolDict.ShortVec
