-- Prove2me | solution 1 for GlobalTheory.DualSwap.exists_dualG_of_GQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:38:44.647171+00:00
-- url     : https://prove2.me/submissions/a4c3004b-cf4b-4b80-925e-70c493074ec8

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_DualSwap_invT_invT
import Theorems.hex_8a.hex_f9.Thm_GlobalTheory_DualSwap_bc_invT
import Theorems.hex_b5.hex_7a.Thm_GlobalTheory_DualSwap_gram_mul_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DualSwap
variable {D : D7}
variable (S : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (hΛ : IsSelfDualC S Λ)
namespace GlobalTheory.DualSwap
theorem _root_.solution {γ : GA D S} (hγ : γ ∈ GQ S) : ∃ γ' ∈ GQ (dualSp S Λ hΛ), dualG S Λ hΛ γ' = γ := by
  have hγ' : matHom S γ ∈ HFin (AF D.host.F) D.sp.cm.sig S.gram := hγ
  obtain ⟨g, hg, hgγ⟩ := hγ'
  have h1 : invT (matHom S γ) ∈ HR (AF D.host.F) D.sp.cm.sig (dualSp S Λ hΛ).gram :=
    invT_mem _ (J' := JR (AF D.host.F) S.gram) (by
      rw [JR, JR, ← Matrix.transpose_map, ← Matrix.map_mul, gram_mul_dual,
        Matrix.map_one _ (map_zero _) (map_one _)]) γ.2
  have h2 : invT (matHom S γ) ∈ HFin (AF D.host.F) D.sp.cm.sig (dualSp S Λ hΛ).gram :=
    ⟨invT g, invT_mem _ (gram_mul_dual S Λ hΛ) hg, by rw [bc_invT, hgγ]⟩
  refine ⟨⟨invT (matHom S γ), h1⟩, h2, Subtype.ext ?_⟩
  exact invT_invT (matHom S γ)
end GlobalTheory.DualSwap
