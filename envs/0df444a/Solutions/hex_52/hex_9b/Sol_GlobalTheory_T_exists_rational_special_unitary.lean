-- Prove2me | solution 1 for GlobalTheory.T.exists_rational_special_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:24:12.281729+00:00
-- url     : https://prove2.me/submissions/1b3f4174-b6a0-4714-a0a0-20d470e773e1

import Mathlib
import Definitions.hex_23.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSpecialUnitary
import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSpecialUnitaryStatement
import Theorems.hex_55.hex_19.Thm_GlobalTheory_TamUnf_RatEx_exists_SURat_of_isSA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E)
    (Ψ : Finset (E →+* ℂ)) (θ : Ψ → (Ainf (maximalRealSubfield E) ⊗[maximalRealSubfield E] E →+* ℂ)),
    (∀ ρ : Ψ, IsInfEmb ρ.1 (θ ρ)) →
    ∀ δ : Matrix (Fin r) (Fin r) E, IsSA G (GlobalTheory.UCls.ratM (maximalRealSubfield E) δ) →
      ∃ γ : SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ,
        γ ∈ (SURat (IsCMField.complexConj E).toAlgHom Gᵀ).subgroupOf (SUAdelic (IsCMField.complexConj E).toAlgHom Gᵀ) ∧
        (∀ ρ : Ψ, infMat (IsCMField.complexConj E).toAlgHom Gᵀ (θ ρ) γ.1 = δ.map ρ.1) ∧
        finMat (IsCMField.complexConj E).toAlgHom Gᵀ γ.1 = GlobalTheory.UCls.ratM (maximalRealSubfield E) δ := by
  first | exact @GlobalTheory.TamUnf.RatEx.exists_SURat_of_isSA | exact GlobalTheory.TamUnf.RatEx.exists_SURat_of_isSA | (intros; apply GlobalTheory.TamUnf.RatEx.exists_SURat_of_isSA <;> assumption)
end _root_.GlobalTheory.T
