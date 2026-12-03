-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_proof_c4117e019e79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:21:20.150985+00:00
-- url     : https://prove2.me/submissions/a6797286-0b3f-4f73-873d-dc0edad331ee

import Mathlib
import Definitions.hex_8f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_SwapLoc
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Theorems.hex_1e.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_map_ren_symm_map_9f3989ca8802
import Theorems.hex_17.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isProjVarF_map_d543f58a5dc1
import Theorems.hex_d8.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isFieldIntersection_pull_bcce6c8749d7
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u v w v' w'
namespace GroundTheory.Heights₂.Heights.Targets
namespace ExistsUniqueRelabel
theorem _root_.solution : ExistsUniqueRelabel.Statement.{u, v, w, v', w'} := by
  intro F _ K _ ι _ K' _ ι' _ e hι hE
  obtain ⟨I', hI', huniq⟩ := hE
  let σ : (Σ k, ι k) ≃ (Σ k', ι' k') := Equiv.sigmaCongr e hι
  have hσ : ∀ p, (σ p).1 = e p.1 := fun p => rfl
  have hσ' : ∀ q, (σ.symm q).1 = e.symm q.1 := fun q => by
    rw [Equiv.eq_symm_apply, ← hσ, Equiv.apply_symm_apply]
  refine ⟨ExistsUniqueRelabel.pullFamily e σ I',
    ExistsUniqueRelabel.isFieldIntersection_pull e σ hσ hI', fun J hJ V n L hV => ?_⟩
  have hJ' := ExistsUniqueRelabel.isFieldIntersection_pull e.symm σ.symm hσ' hJ
  have := huniq _ hJ' _ n (fun j => L j ∘ e.symm) (ExistsUniqueRelabel.isProjVarF_map e σ hσ hV)
  simp only [ExistsUniqueRelabel.pullFamily, Equiv.symm_symm,
    ExistsUniqueRelabel.map_ren_symm_map] at this ⊢
  convert this using 2
  funext j k
  simp
end ExistsUniqueRelabel
end GroundTheory.Heights₂.Heights.Targets
