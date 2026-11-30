-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.i_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:15:55.933133+00:00
-- url     : https://prove2.me/submissions/71ce1cb5-b87f-4560-9953-b2edfb2516df

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_ff.hex_ff.Thm_Formalism_MainNotions_LatticeGluingRadicals_projection_dual_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable (Λ : Submodule (𝓞 E) S.V) (hΛ : Submodule.IsLattice E Λ)
  (hu : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) {U U' : Submodule E S.V} (hc : IsCompl U U')
  (ho : ∀ x ∈ U, ∀ y ∈ U', S.hT x y = 0)
include hΛ hu hc ho
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution : Nonempty
    ((Λ ⧸ ((Λ ⊓ toO S U) ⊔ (Λ ⊓ toO S U')).comap Λ.subtype) ≃ₗ[𝓞 E]
      (dualIn S (Λ ⊓ toO S U) ⧸ (Λ ⊓ toO S U).comap (dualIn S (Λ ⊓ toO S U)).subtype)) := by
  set f : Λ →ₗ[𝓞 E] (dualIn S (Λ ⊓ toO S U) ⧸ (Λ ⊓ toO S U).comap (dualIn S (Λ ⊓ toO S U)).subtype) :=
    ((Λ ⊓ toO S U).comap (dualIn S (Λ ⊓ toO S U)).subtype).mkQ ∘ₗ projectionToDualIntersection Λ hΛ hu hc ho with hf
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ c
    have hm : (m : S.V) ∈ i_P Λ U U' := by rw [i_proj_eq Λ hΛ hu hc ho]; exact m.2
    obtain ⟨hmU, l, hl, hw⟩ := (i_mem_P Λ).1 hm
    refine ⟨⟨l, hl⟩, ?_⟩
    have : projectionToDualIntersection Λ hΛ hu hc ho ⟨l, hl⟩ = m := by
      apply Subtype.ext
      rw [projection_dual_coe]
      have e : l = (m : S.V) + (l - m) := by abel
      show U.projection U' hc l = m
      rw [e, map_add, Submodule.projection_apply_of_mem_left hc hmU,
        (Submodule.projection_apply_eq_zero_iff hc).2 hw, add_zero]
    rw [hf, LinearMap.comp_apply, this]
  have hker : LinearMap.ker f = ((Λ ⊓ toO S U) ⊔ (Λ ⊓ toO S U')).comap Λ.subtype := by
    ext l
    rw [LinearMap.mem_ker, hf, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.mem_comap]
    show U.projection U' hc (l : S.V) ∈ Λ ⊓ toO S U ↔ (l : S.V) ∈ _
    constructor
    · intro h
      have e : (l : S.V) = U.projection U' hc (l : S.V) + ((l : S.V) - U.projection U' hc (l : S.V)) := by
        abel
      rw [e]
      exact Submodule.add_mem_sup h ⟨sub_mem l.2 h.1, i_sub_proj hc _⟩
    · intro h
      obtain ⟨m, hm, n, hn, e⟩ := Submodule.mem_sup.1 h
      rw [← e, map_add, Submodule.projection_apply_of_mem_left hc hm.2,
        (Submodule.projection_apply_eq_zero_iff hc).2 hn.2, add_zero]
      exact hm
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)⟩
end Formalism.MainNotions.LatticeGluingRadicals
