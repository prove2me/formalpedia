-- Prove2me | solution 1 for GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup.isCompact_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:53:26.355483+00:00
-- url     : https://prove2.me/submissions/e019873e-e29f-4847-8fda-034b62932435

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalWeylCellTranslate
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_6a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylCellShellIsOpenCompactSubgroup
import Theorems.hex_69.hex_1d.Thm_GlobalTheory_WeylCell_WeylUnipotentShell_ShellGroup_isCompact_ball
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
noncomputable section
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.WeylUnipotentShell GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
theorem _root_.solution [CompleteSpace L] {ϖ : L} {σ : L →+* L} {q : ℕ} (h : IsUnramInv ϖ σ q) (n : ℕ) (N : ℤ) :
    IsCompact {g : GL (Fin n) L | (∀ i j, Valued.v ((g : Matrix (Fin n) (Fin n) L) i j) ≤ WithZero.exp N) ∧
      ∀ i j, Valued.v (((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j) ≤ WithZero.exp N} := by
  have hB := isCompact_ball h N
  have hM : IsCompact {A : Matrix (Fin n) (Fin n) L | ∀ i j, A i j ∈ {x : L | Valued.v x ≤ WithZero.exp N}} := by
    have := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n => hB
    have e : {A : Matrix (Fin n) (Fin n) L | ∀ i j, A i j ∈ {x : L | Valued.v x ≤ WithZero.exp N}} =
        Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => {x : L | Valued.v x ≤ WithZero.exp N} :=
      Set.ext fun A => ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
    exact e ▸ this
  have := (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin n) (Fin n) L)).isCompact_preimage
    (hM.prod (hM.image MulOpposite.continuous_op))
  convert this using 1
  ext g
  exact ⟨fun h => ⟨h.1, _, h.2, rfl⟩, fun ⟨h1, A, hA, e⟩ => ⟨h1, fun i j => by
    have : A = ((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) := MulOpposite.op_injective e
    exact this ▸ hA i j⟩⟩
end GlobalTheory.WeylCell.WeylUnipotentShell.ShellGroup
