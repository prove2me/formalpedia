-- Prove2me | solution 1 for Formalism.L2.Ker.frame_det_unit_almost_all_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:38:14.073302+00:00
-- url     : https://prove2.me/submissions/82fd9a91-242e-4f4c-96e6-2a761f3bd869

import Mathlib
import Definitions.hex_c1.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_MatrixKernelDiamondCommutation
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_28.hex_2d.Def_Formalism_LocalToGlobal_Columns_DecoOwed
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Theorems.hex_73.hex_53.Thm_Formalism_L2_Ker_ordE_eq_zero
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_e5.hex_e4.Thm_Formalism_L2_Ker_exists_smul_le
import Theorems.hex_d2.hex_fd.Thm_Formalism_L2_Ker_intAt_det
import Theorems.hex_32.hex_b7.Thm_Formalism_L2_Ker_intAt_det_inv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]
namespace Formalism.L2.Ker
theorem _root_.solution (n : ℕ) : OrdDetFin E n := by
  intro N hN
  obtain ⟨a, ha0, ha⟩ := exists_smul_le N (stdLat E n) hN.1.fg (stdLat_lattice (E := E) (n := n)).span_eq_top
  obtain ⟨a', ha0', ha'⟩ := exists_smul_le (stdLat E n) N (stdLat_lattice (E := E) (n := n)).fg hN.1.span_eq_top
  have hI : Ideal.span {a * a'} ≠ (0 : Ideal (𝓞 E)) := by
    intro h0
    rw [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at h0
    exact (mul_ne_zero ha0 ha0') h0
  refine (Ideal.finite_factors hI).subset ?_
  intro Q hQ
  by_contra hc
  apply hQ
  have hm : a * a' ∉ Q.asIdeal := fun hmem => hc (Ideal.dvd_span_singleton.2 hmem)
  have haQ : a ∉ Q.asIdeal := fun hmem => hm (Ideal.mul_mem_right _ _ hmem)
  have haQ' : a' ∉ Q.asIdeal := fun hmem => hm (Ideal.mul_mem_left _ _ hmem)
  have hloc : localization₂ Q.asIdeal N = stdAt E n Q := SameAt.localization_eq ⟨a, haQ, a', haQ', ha, ha'⟩
  have hspec : ∀ x, frameAt Q N x ∈ localization₂ Q.asIdeal N ↔ x ∈ stdAt E n Q :=
    Classical.epsilon_spec (p := fun f : Sp E n ≃ₗ[E] Sp E n => ∀ x, f x ∈ localization₂ Q.asIdeal N ↔ x ∈ stdAt E n Q)
      ⟨1, fun x => by rw [hloc]; rfl⟩
  have hG : frameAt Q N ∈ GLint E n Q := fun x => by
    have := hspec x
    rw [hloc] at this
    exact this
  exact ordE_eq_zero (Units.ne_zero _) (intAt_det _ hG) (intAt_det_inv _ hG)
end Formalism.L2.Ker
