-- Prove2me | solution 1 for GroundTheory.Global.stabilizer_eq_zpowers_arithFrobAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:59:12.750151+00:00
-- url     : https://prove2.me/submissions/481f9122-9bce-4532-9b05-de88fcd11ef4

import Mathlib
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_38.hex_fa.Def_GroundTheory_LocalFields_UnramifiedGalois
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
import Theorems.hex_04.hex_8e.Thm_GroundTheory_Global_eq_decompositionToLocal_arithFrobAt
import Theorems.hex_53.hex_af.Thm_GroundTheory_Global_ramificationIdx_integer
import Theorems.hex_a6.hex_f4.Thm_GroundTheory_LocalField_frobenius_sub_pow_mem_maximalIdeal
import Theorems.hex_ed.hex_58.Thm_GroundTheory_LocalField_zpowers_frobenius


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField Filter Module AdeleBaseChange SemiLocal IntermediateField
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
open AdicLiesOver
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    MulAction.stabilizer Gal(L/K) w.asIdeal =
      Subgroup.zpowers (arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal) := by
  have h : GroundTheory.LocalField.ramificationIndex (v.adicCompletion K) (w.adicCompletion L) = 1 := by
    rw [GroundTheory.LocalField.ramificationIndex, ramificationIdx_integer v w, he]
  have hfr : decompositionToLocal v w (arithFrobAtDecomposition w) =
      GroundTheory.LocalField.frobenius _ _ h :=
    (eq_decompositionToLocal_arithFrobAt v w he _
      (GroundTheory.LocalField.frobenius_sub_pow_mem_maximalIdeal _ _ h)).symm
  have htop : Subgroup.zpowers (arithFrobAtDecomposition (K := K) w) = ⊤ := by
    refine eq_top_iff.2 fun σ _ ↦ ?_
    have hmem : decompositionToLocal v w σ ∈
        (Subgroup.zpowers (arithFrobAtDecomposition (K := K) w)).map (decompositionToLocal v w) := by
      rw [MonoidHom.map_zpowers, hfr, GroundTheory.LocalField.zpowers_frobenius]
      exact Subgroup.mem_top _
    obtain ⟨τ, hτ, hτσ⟩ := hmem
    rwa [← decompositionToLocal_injective v w hτσ]
  refine le_antisymm (fun σ hσ ↦ ?_) ((Subgroup.zpowers_le).2
    (IsArithFrobAt.arithFrobAt_mem_stabilizer (𝓞 K) Gal(L/K) w.asIdeal))
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    (htop ▸ Subgroup.mem_top (⟨σ, hσ⟩ : MulAction.stabilizer Gal(L/K) w.asIdeal))
  have hk' := congrArg Subtype.val hk
  rw [Subgroup.coe_zpow] at hk'
  exact Subgroup.mem_zpowers_iff.2 ⟨k, hk'⟩
end GroundTheory.Global
