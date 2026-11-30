-- Prove2me | solution 1 for GlobalTheory.St.G.Dual.sig_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:20:47.201974+00:00
-- url     : https://prove2.me/submissions/c0476ecc-5c9a-497d-8b0b-087e88d19fd1

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_d8.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SelfDualLoc
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlaceStatement
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterization
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_5e.hex_30.Thm_GlobalTheory_LatticeStabLocal_IsComb_add
import Theorems.hex_f3.hex_37.Thm_GlobalTheory_LatticeStabLocal_IsComb_neg
import Theorems.hex_69.hex_dc.Thm_PI_SelfDualLoc_W_intOE_map
import Theorems.hex_cf.hex_ec.Thm_PI_SelfDualLoc_W_sigR_tmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Dual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.St.G.Dual
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] (S : Subring R) (c : E ⊗[F] R)
    (hc : c ∈ tensInt (F := F) R (intOE E) S) : sigR σ R c ∈ tensInt (F := F) R (intOE E) S := by
  change c ∈ Subring.closure _ at hc
  induction hc using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨⟨e, he⟩, rfl⟩ | ⟨⟨b, hb⟩, rfl⟩
    · exact Subring.subset_closure (Or.inl ⟨⟨σ e, PI.SelfDualLoc.W.intOE_map σ he⟩,
        (PI.SelfDualLoc.W.sigR_tmul σ R e 1).symm⟩)
    · refine Subring.subset_closure (Or.inr ⟨⟨b, hb⟩, ?_⟩)
      have := PI.SelfDualLoc.W.sigR_tmul σ R 1 b
      rw [map_one] at this
      exact this.symm
  | zero => rw [map_zero]; exact zero_mem _
  | one => rw [map_one]; exact one_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
end GlobalTheory.St.G.Dual
