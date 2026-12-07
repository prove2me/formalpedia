-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.mem_fixingSubgroup_restrict_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:42.429982+00:00
-- url     : https://prove2.me/submissions/c856a9fd-df2f-4b17-849b-8abc29b3b2d4

import Mathlib
import Definitions.hex_50.hex_1a.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldModels
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Theorems.hex_6a.hex_68.Thm_GroundTheory_Global_Elliptic_galRestrict_apply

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
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {H L : IntermediateField K Ω}
  (h : H ≤ L)
namespace GroundTheory.Global.Elliptic
theorem _root_.solution [Normal K H] (σ : L ≃ₐ[K] L) :
    σ ∈ (restrict h).fixingSubgroup ↔ galRestrict h σ = 1 := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hσ
    ext z
    rw [galRestrict_apply, hσ _ ((mem_restrict h _).2 z.2)]
    rfl
  · intro hσ a ha
    have e := galRestrict_apply h σ ⟨a.1, (mem_restrict h a).1 ha⟩
    rw [hσ] at e
    exact Subtype.ext e.symm
end GroundTheory.Global.Elliptic
