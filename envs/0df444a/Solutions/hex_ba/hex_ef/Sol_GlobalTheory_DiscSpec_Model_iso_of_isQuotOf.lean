-- Prove2me | solution 1 for GlobalTheory.DiscSpec.Model.iso_of_isQuotOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:28.272271+00:00
-- url     : https://prove2.me/submissions/fa925886-23af-4de7-8386-bb7b0bb2f498

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfInfOfVal
import Definitions.hex_aa.hex_fb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsDiscreteOfIsNormalised_4239c47e35479b35
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host MeasureTheory Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.IdeleCovolume
open GlobalTheory GlobalTheory.DiscSpec GlobalTheory.DiscSpec.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.DiscSpec.Model
theorem _root_.solution {a : ℕ} {π π' : CuspSub E a} (h : IsQuotOf π'.V π.V) : π.Iso π' := by
  obtain ⟨f, hf, hc⟩ := h
  have hm : ∀ φ ∈ π.V, f φ ∈ π'.V := fun φ hφ => hf ▸ Submodule.mem_map_of_mem hφ
  have hk : π.V ⊓ LinearMap.ker f = ⊥ := by
    refine (π.irred _ inf_le_left fun o φ hφ => ⟨π.stable o φ hφ.1, ?_⟩).resolve_right fun e => π'.ne_bot ?_
    · have h0 : f φ = 0 := hφ.2
      change f _ = 0
      rw [hc o φ hφ.1, h0, map_zero]
    · rw [← hf, eq_bot_iff]
      rintro _ ⟨φ, hφ, rfl⟩
      exact (e.ge hφ).2
  refine ⟨LinearEquiv.ofBijective (f.restrict hm) ⟨?_, ?_⟩, fun o φ => Subtype.ext (hc o φ.1 φ.2)⟩
  · refine (injective_iff_map_eq_zero _).2 fun φ h0 => Subtype.ext ?_
    have : φ.1 ∈ π.V ⊓ LinearMap.ker f := ⟨φ.2, congrArg Subtype.val h0⟩
    rwa [hk] at this
  · rintro ⟨ψ, hψ⟩
    obtain ⟨φ, hφ, rfl⟩ := hf.ge hψ
    exact ⟨⟨φ, hφ⟩, rfl⟩
end GlobalTheory.DiscSpec.Model
