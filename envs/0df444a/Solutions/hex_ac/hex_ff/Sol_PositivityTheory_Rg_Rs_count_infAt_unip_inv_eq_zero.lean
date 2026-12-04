-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.count.infAt_unip_inv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:39:59.212479+00:00
-- url     : https://prove2.me/submissions/54ae0f3d-97cb-4350-82cf-9c8a5934880a

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_f1.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNcardEntrywiseBoxLe
import Definitions.hex_c8.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdEntrywiseLe
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExponentMemFinset
import Definitions.hex_9f.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
import Theorems.hex_c7.hex_11.Thm_GroundTheory_Automorphic_AutomorphicForm_coe_unipGL_inv
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.count
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace PositivityTheory.Rg.Rs.count
theorem _root_.solution (w : InfinitePlace K) (r : ℕ) (X : UPos n r → 𝔸[K]) (a b : Fin n)
    (h : ¬ (a = b ∨ ((a : ℕ) < r ∧ r ≤ (b : ℕ)))) :
    (infAt w (unipGL X)⁻¹ : Matrix (Fin n) (Fin n) w.Completion) a b = 0 := by
  have h1 : a ≠ b := fun e => h (Or.inl e)
  have h2 : ¬ ((a : ℕ) < r ∧ r ≤ (b : ℕ)) := fun e => h (Or.inr e)
  rw [infAt_apply, coe_unipGL_inv, unipMatrix, Matrix.add_apply, Matrix.one_apply_ne h1, blockEntry_apply,
    dif_neg h2, add_zero]
  rfl
end PositivityTheory.Rg.Rs.count
