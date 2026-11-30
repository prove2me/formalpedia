-- Prove2me | solution 1 for GlobalTheory.HubLoc.kw_le_Kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:43:51.419532+00:00
-- url     : https://prove2.me/submissions/ac8a3c14-db90-4826-a513-c239f73ea644

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Theorems.hex_c1.hex_4f.Thm_GlobalTheory_HubLoc_image_mem_Kur

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HubLoc
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions.Loc
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {R : Ranks} (H : Host R) (J : H.E →+* Om l)
namespace GlobalTheory.HubLoc
theorem _root_.solution (hlN : ¬ l ∣ H.condN) (Kw : FinExt l) (hE : ∀ x : H.E, J x ∈ Kw.1)
    (hdense : (Kw.1 : Set (Om l)) ⊆ closure (Set.range J)) : Kw.1 ≤ MaximalUnramifiedExtension l := by
  have : FiniteDimensional ℚ_[l] ↥Kw.1 := Kw.2
  have hle : K0 Kw ≤ Kw.1 := inf_le_left
  have hfd : FiniteDimensional ℚ_[l] ↥(K0 Kw) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  have hcl : IsClosed ((K0 Kw : IntermediateField ℚ_[l] (Om l)) : Set (Om l)) :=
    Submodule.closed_of_finiteDimensional (K0 Kw).toSubalgebra.toSubmodule
  intro x hx
  have hx0 : x ∈ K0 Kw := by
    refine closure_minimal ?_ hcl (hdense hx)
    rintro _ ⟨y, rfl⟩
    exact ⟨hE y, image_mem_Kur H J hlN y⟩
  exact (inf_le_right : K0 Kw ≤ MaximalUnramifiedExtension l) hx0
end GlobalTheory.HubLoc
