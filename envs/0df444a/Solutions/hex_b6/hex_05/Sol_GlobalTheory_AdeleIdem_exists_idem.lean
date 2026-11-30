-- Prove2me | solution 1 for GlobalTheory.AdeleIdem.exists_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:50:33.139105+00:00
-- url     : https://prove2.me/submissions/c5507246-8713-4b2a-a867-a941bca9825a

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_a4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OToSAlgebraMap
import Theorems.hex_d1.hex_3e.Thm_GlobalTheory_AdeleIdem_resS_eq_zero
import Theorems.hex_9a.hex_dd.Thm_GlobalTheory_AdeleIdem_ind_apply
import Theorems.hex_77.hex_93.Thm_GlobalTheory_AdeleIdem_ind_mem
import Theorems.hex_9b.hex_b4.Thm_GlobalTheory_AdeleIdem_ind_mul_self
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
open GlobalTheory GlobalTheory.AdeleIdem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdeleIdem
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ ε : Formalism.L2.Herm.intAf F E, ε * ε = ε ∧ ∀ (w : Pl E) (v : HeightOneSpectrum (𝓞 F)),
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal →
        (v ∈ S → resS F w ε = 1) ∧ (v ∉ S → resS F w ε = 0) := by
  refine ⟨⟨_, one_tmul_mem (ind_mem S)⟩, ?_, fun w v hw => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · apply Subtype.ext
    show ((1 : E) ⊗ₜ[F] ind S) * ((1 : E) ⊗ₜ[F] ind S) = (1 : E) ⊗ₜ[F] ind S
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ind_mul_self]
  · have hb : 1 - ind S ∈ intAd F := sub_mem (one_mem _) (ind_mem S)
    have h0 := resS_eq_zero w v hw hb (by
      show 1 - ind S v = 0
      rw [ind_apply, if_pos hv, sub_self])
    have e : (⟨_, one_tmul_mem hb⟩ : Formalism.L2.Herm.intAf F E) = 1 - ⟨_, one_tmul_mem (ind_mem S)⟩ := by
      apply Subtype.ext
      show (1 : E) ⊗ₜ[F] (1 - ind S) = 1 - (1 : E) ⊗ₜ[F] ind S
      rw [TensorProduct.tmul_sub]; rfl
    rw [e, map_sub, map_one, sub_eq_zero] at h0
    exact h0.symm
  · exact resS_eq_zero w v hw (ind_mem S) (by rw [ind_apply, if_neg hv])
end GlobalTheory.AdeleIdem
