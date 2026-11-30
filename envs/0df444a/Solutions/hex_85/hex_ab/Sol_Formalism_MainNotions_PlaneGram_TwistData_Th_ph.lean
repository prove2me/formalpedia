-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.TwistData.Th_ph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T11:40:58.039807+00:00
-- url     : https://prove2.me/submissions/bc243915-5f6f-4456-9f32-e37ede44a7ad

import Definitions.hex_4e.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SubstitutionXFirstEmbedding
import Definitions.hex_ca.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_MonomialMemPolKSg
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_PlaneGram_TwistData_mapDomain_pullE
import Theorems.hex_95.hex_3f.Thm_Formalism_MainNotions_PlaneGram_TwistData_pullE_deg
import Theorems.hex_70.hex_dd.Thm_Formalism_MainNotions_PlaneGram_TwistData_Th_monomial
import Theorems.hex_c8.hex_a4.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_monomial
import Theorems.hex_0f.hex_fa.Thm_Formalism_MainNotions_PlaneGram_TwistData_substitution_rename_first_embedding
import Theorems.hex_a3.hex_8b.Thm_Formalism_MainNotions_PlaneGram_eOut_add_eIn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.TwistData
variable {K : Type} [Field K] (D : TwistData K) (j : Fin D.J)
variable {ι : Type} [Fintype ι]
variable (cc : (Fin (D.nB j + D.r) × Fin D.r →₀ ℕ) → ι → K) (PP : ι → MvPolynomial (D.ML × Fin D.r) K)
namespace Formalism.MainNotions.PlaneGram.TwistData
theorem _root_.solution (p : ℕ) (Ψ : ι → MvPolynomial (Fin (D.nB j + D.r) × Fin D.r) K)
    (hcc : ∀ lam, (∀ k, ldeg lam k = D.dO (D.eA j k)) → monomial lam (1 : K) = ∑ b, cc lam b • Ψ b)
    (hPP : ∀ b, D.ph p (PP b) = rename (Prod.map (D.eA j) id) (Ψ b)) (ζ : D.EM) (hζ : D.PreE j ζ) :
    D.ph p (D.Th j cc PP (monomial ζ 1)) = D.ph p (monomial ζ 1) := by
  have hsum : (∑ b, cc (D.pullE j ζ) b • rename (Prod.map (D.eA j) id) (Ψ b)) =
      D.ph p (monomial (eIn (D.outSeg j) ζ) 1) := by
    rw [← D.mapDomain_pullE j ζ, ← MvPolynomial.rename_monomial, substitution_rename_first_embedding,
      hcc _ (D.pullE_deg j ζ hζ), map_sum]
    simp only [map_smul]
  rw [Th_monomial, map_mul, map_sum]
  simp only [map_smul, hPP]
  rw [hsum, ← map_mul, MvPolynomial.monomial_mul, one_mul, eOut_add_eIn]
end Formalism.MainNotions.PlaneGram.TwistData
