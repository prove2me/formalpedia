-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.recip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:33:46.126134+00:00
-- url     : https://prove2.me/submissions/3492a108-6981-4e74-ad55-c20471fca5cf

import Definitions.hex_62.hex_cd.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForScalarTwist
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
import Definitions.hex_9d.hex_26.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_LevelOneComputationZero
import Theorems.hex_3b.hex_4d.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_betaAB
import Theorems.hex_08.hex_de.Thm_P2M_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_tf_pow__61d9892c7a6a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : StatRecip := by
  intro ℓ _ D s e Os _ _ cupL hs htf hLa hV x k n hx hn
  have hℓ : ℓ.Prime := Fact.out
  rw [hLa] at hx
  obtain ⟨y, hy⟩ := hx
  obtain ⟨z, hz⟩ := hV y
  refine ⟨z, ?_⟩
  have hab := betaAB ℓ hℓ s e hs
  have hnat : aR ℓ s e + n = bR ℓ s e + k := by omega
  have : ((ℓ : ℤ_[ℓ]) ^ aR ℓ s e) • (((ℓ : ℤ_[ℓ]) ^ n) • x - D.ex (D.jW z)) = 0 := by
    rw [smul_sub, hz, hy, smul_smul, smul_smul, ← pow_add, ← pow_add, hnat, sub_self]
  exact sub_eq_zero.mp (tf_pow' htf _ _ this)
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
