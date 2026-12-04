-- Prove2me | solution 1 for GlobalTheory.InertSph.Invert.natCast_mem_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T19:07:06.308596+00:00
-- url     : https://prove2.me/submissions/0bcdf9e8-3135-457e-af23-635e1e7e4242

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalFieldDataExists
import Definitions.hex_ff.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInversePreservingAdelicLatticeAtPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.InertSph GlobalTheory.InertSph.Invert
open GlobalTheory.InertLocField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.InertSph.Invert
theorem _root_.solution (v : Pl F) {p : ℕ} (hp : (p : 𝓞 F) ∈ v.asIdeal) :
    (p : v.adicCompletionIntegers F) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have hval : Valued.v (algebraMap F (Fv F v) ((p : 𝓞 F) : F)) = v.valuation F ((p : 𝓞 F) : F) :=
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
  have hlt : v.valuation F ((p : 𝓞 F) : F) < 1 := (v.valuation_lt_one_iff_mem _).2 hp
  have hpF : algebraMap F (Fv F v) ((p : 𝓞 F) : F) = ((p : v.adicCompletionIntegers F) : Fv F v) := by
    push_cast
    rfl
  rw [hpF] at hval
  have h1 : ((p : v.adicCompletionIntegers F) : Fv F v) * (w : Fv F v) = 1 := by
    rw [← Subring.coe_mul, hw]
    rfl
  have h2 : Valued.v (w : Fv F v) ≤ 1 := w.2
  have h3 := congrArg Valued.v h1
  rw [map_mul, map_one, hval] at h3
  have h4 : v.valuation F ((p : 𝓞 F) : F) * Valued.v (w : Fv F v) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  exact absurd h3 h4.ne
end GlobalTheory.InertSph.Invert
