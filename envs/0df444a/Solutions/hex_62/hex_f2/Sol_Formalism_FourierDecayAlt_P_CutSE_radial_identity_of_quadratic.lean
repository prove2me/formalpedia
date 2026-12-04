-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.radial_identity_of_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:03:04.364287+00:00
-- url     : https://prove2.me/submissions/d428dfc9-3e0d-4ce2-a772-6bee9b9e2e38

import Definitions.hex_0b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentOfAB
import Definitions.hex_67.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_JA_LocLemmas
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Theorems.hex_47.hex_56.Thm_Formalism_FourierDecayAlt_P_CutSE_beta_lin_rdQ
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_a3.hex_3d.Thm_Formalism_FourierDecayAlt_P_CutSE_beta_conj_rd
import Theorems.hex_66.hex_9f.Thm_Formalism_FourierDecayAlt_P_CutSE_radial_wave_identity
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_89.hex_1c.Thm_Formalism_FourierDecayAlt_P_b_any_of_xi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hAB : RDIdentABQ) : RDIdent := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr
  obtain ⟨Θ, hOps, hRad⟩ := hAB Wp Wq P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ' hr
  obtain ⟨c, -, -, -, -, -, hP⟩ := Formalism.FourierDecayAlt.P.b_any_of_xi P.k P.r Wp Wq D (B.AB P.k P.r) le_rfl
  have ccAll : ∀ F, NiceAll D F → ∀ (A : ℝ) (m : ℕ), B.InCC A m F := fun F ⟨_, _, _, h, _⟩ => h
  have wvNice : ∀ s F, NiceAll D F → NiceAll D (wvG D.z D.z' s F) := fun s F ⟨ε, hε, h⟩ =>
    ⟨ε, hε, (radial_wave_identity P.k P.r Wp Wq D hr ε s F).1 h⟩
  have swap : ∀ j X F', NiceAll D X → NiceAll D F' →
      B.beta D (B.opAdj (Θ j) X) F' = B.beta D X (B.opApply (Θ j) F') := by
    intro j X F' ⟨ε1, hε1, hX⟩ ⟨ε2, hε2, hF'⟩
    obtain ⟨hS, hC, hPC, -⟩ := hOps j
    obtain ⟨d, hd, hpc⟩ := hPC (min ε1 ε2) (lt_min hε1 hε2)
    have h := hP (Θ j) (min ε1 ε2) d (lt_min hε1 hε2) hd hS hC hpc F' X (hF'.2.1 _ _) (hX.2.1 _ _)
      (fun g hg hne => (min_le_right _ _).trans (hF'.2.2 g hg hne))
      (fun g hg hne => (min_le_left _ _).trans (hX.2.2 g hg hne))
    rw [beta_conj_rd D (B.opAdj (Θ j) X) F', ← h, ← beta_conj_rd]
  refine ⟨fun j => B.opApply (Θ j), fun j F hF => ((hOps j).2.2.2 F hF).1, fun s F F' hF hF' => ?_⟩
  have hW1 := wvNice s _ ((hOps 1).2.2.2 F hF).1
  have hW3 := wvNice s _ ((hOps 3).2.2.2 F hF).1
  have hA := ((hOps 0).2.2.2 _ hW1).2
  have hB := ((hOps 2).2.2.2 _ hW3).2
  rw [beta_lin_rdQ D s _ _ _ F' (ccAll _ hA) (ccAll _ hB) (ccAll _ hF') (hRad s F hF), swap 0 _ F' hW1 hF',
    swap 2 _ F' hW3 hF']
end Formalism.FourierDecayAlt.P.CutSE
