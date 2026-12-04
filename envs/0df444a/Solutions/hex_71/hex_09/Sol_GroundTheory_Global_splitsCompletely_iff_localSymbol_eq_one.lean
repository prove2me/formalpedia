-- Prove2me | solution 1 for GroundTheory.Global.splitsCompletely_iff_localSymbol_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:22:26.621478+00:00
-- url     : https://prove2.me/submissions/4d807e96-0844-4248-b687-eb3bc0e7a9aa

import Mathlib
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Theorems.hex_54.hex_63.Thm_GroundTheory_Global_localSymbol_eq_one_iff_normResidueSymbol
import Theorems.hex_93.hex_cb.Thm_GroundTheory_Global_finrank_eq_of_isGalois
import Theorems.hex_4b.hex_6c.Thm_GroundTheory_Global_nonempty_placesOver
import Theorems.hex_f4.hex_d4.Thm_GroundTheory_Global_normResidueSymbol_surjective
import Theorems.hex_bc.hex_00.Thm_GroundTheory_Global_splitsCompletely_iff_forall_finrank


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
open IsDedekindDomain NumberField ValuativeRel GroundTheory.LocalField SemiLocal WithZero
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global
theorem _root_.solution :
    SplitsCompletely L v ↔ ∀ x : (v.adicCompletion K)ˣ, localSymbol L v x = 1 := by
  obtain ⟨w⟩ := nonempty_placesOver L v
  have := isMulCommutative_gal_adicCompletion L v w
  rw [splitsCompletely_iff_forall_finrank]
  constructor
  · intro h x
    rw [localSymbol_eq_one_iff_normResidueSymbol v w]
    have hc : Nat.card (w.1.adicCompletion L ≃ₐ[v.adicCompletion K] w.1.adicCompletion L) = 1 := by
      rw [IsGalois.card_aut_eq_finrank, h w]
    exact (Nat.card_eq_one_iff_unique.1 hc).1.elim _ _
  · intro h w'
    rw [← finrank_eq_of_isGalois v w w', ← IsGalois.card_aut_eq_finrank,
      Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun σ τ ↦ ?_⟩, inferInstance⟩
    obtain ⟨x, rfl⟩ := normResidueSymbol_surjective σ
    obtain ⟨y, rfl⟩ := normResidueSymbol_surjective τ
    rw [(localSymbol_eq_one_iff_normResidueSymbol v w x).1 (h x), (localSymbol_eq_one_iff_normResidueSymbol v w y).1 (h y)]
end GroundTheory.Global
