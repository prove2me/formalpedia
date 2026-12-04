-- Prove2me | solution 1 for GlobalTheory.LieHt.SemiFib.exists_isUnif_posDef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:45:43.565628+00:00
-- url     : https://prove2.me/submissions/64d346fe-0e5a-4c6d-b611-924ffb3c61b5

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLeastHermLength
import Theorems.hex_3c.hex_f5.Thm_GlobalTheory_LieHt_SemiFib_isUnif_of_fibre
import Theorems.hex_79.hex_30.Thm_GlobalTheory_CM_LieMetric_linearIndependent_of_isLieBasis
import Theorems.hex_4a.hex_97.Thm_GlobalTheory_CM_LieMetric_posDef_gram
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_44.hex_dd.Thm_GlobalTheory_exists_isLieBasis_baseChange
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LieHt GlobalTheory.LieHt.SemiFib
variable {K : Type} [Field K] [NumberField K] (F : SemiFib K)
namespace GlobalTheory.LieHt.SemiFib
theorem _root_.solution (s : K →+* ℂ) :
    ∃ (Λ : Submodule ℤ (Fin F.P₀.g → ℂ)) (Hm : Matrix (Fin F.P₀.g) (Fin F.P₀.g) ℂ) (W : Fin F.P₀.g → Fin F.P₀.g → ℂ),
      F.IsUnif s Λ Hm W ∧ (Matrix.of fun i j => (Real.pi : ℂ) * hermForm Hm (W j) (W i)).PosDef := by
  obtain ⟨Q, ψ, h⟩ := exists_isPolFibre abelianSchemeLaws_all.1.polBaseChange s F.P₀
  haveI := F.P₀.isAb.comm
  haveI := Q.isAb.comm
  haveI := F.P₀.smoothDim
  obtain ⟨v', hb, hv'⟩ := exists_isLieBasis_baseChange K ℂ s F.P₀.A Q.A ψ h.2.1
    (SmoothOfRelativeDimension.smooth F.P₀.g _) _ F.v F.basis
  obtain ⟨rig, hrig⟩ := Q.rigid
  obtain ⟨u, Hm, χ, -, hA, -, hd, hd', -⟩ := thetaUnifAV_all Q rig hrig
  choose W hW using fun i => (hd _ (hb.1 i)).exists
  have hpd := CM.LieMetric.posDef_gram hA.1 hA.2.1 (CM.LieMetric.linearIndependent_of_isLieBasis u hd' hb hW)
  clear hd hd'
  revert u Hm χ W
  rw [h.1]
  intro u Hm χ hA W hW hpd
  exact ⟨_, Hm, W, isUnif_of_fibre F h.1 u h hA fun i => ⟨hv' i, hW i⟩, hpd⟩
end GlobalTheory.LieHt.SemiFib
