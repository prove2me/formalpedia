-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.cartan_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:14:07.553792+00:00
-- url     : https://prove2.me/submissions/ab6e9e19-0c4a-4a4b-849d-fcc8ff680c93

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
import Theorems.hex_89.hex_6a.Thm_Formalism_L2_Fam_ThC_cartan
import Theorems.hex_80.hex_88.Thm_Formalism_L2_Fam_ThC_real_pt
import Theorems.hex_5c.hex_90.Thm_Formalism_L2_Fam_ThC_inf_ext
import Theorems.hex_13.hex_36.Thm_Formalism_L2_Fam_ThC_cptC_gram
import Theorems.hex_3f.hex_4c.Thm_Formalism_L2_Fam_ThC_gramAt_unit
import Theorems.hex_8a.hex_13.Thm_Formalism_L2_Fam_ThC_infMat_one
import Theorems.hex_8b.hex_cb.Thm_Formalism_L2_Fam_ThC_mt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (V : HSp D) (hV : V.SigOK) : ∃ s ∈ GinfC V, s * s = 1 ∧
    (∀ k, IsKinf (th0 D) V (cptC V) k → s * k = k * s) ∧
    ∀ τ, gramAt D V τ * (mt V s).map (cmpAt D τ) = (cptC V τ)ᴴ * cptC V τ ∧
      ∃ A' : Matrix (Fin V.rank) (Fin (V.sig (tauE D τ)).1 ⊕ Fin (V.sig (tauE D τ)).2) ℂ, A' * cptC V τ = 1 := by
  choose z A' h1 h2 h3 h4 h5 using fun τ =>
    cartan (gramAt D V τ) (gramAt_unit V τ) (hV (tauE D τ)).choose (cptC V τ) (cptC_gram V hV τ)
  obtain ⟨s, a, b⟩ := real_pt V z h3
  refine ⟨s, a, inf_ext (mul_mem a a) (one_mem _) fun τ => ?_, fun k hk => inf_ext (mul_mem a hk.1) (mul_mem hk.1 a) fun τ => ?_,
    fun τ => ⟨by rw [b, h2], A' τ, h1 τ⟩⟩
  · rw [mt_mul, Matrix.map_mul, b, h4]
    exact (infMat_one (th0 D τ) V).symm
  · obtain ⟨c, hc, e⟩ := hk.2 τ
    rw [mt_mul, mt_mul, Matrix.map_mul, Matrix.map_mul, b]
    exact h5 τ c _ hc e
end Formalism.L2.Fam.ThC
